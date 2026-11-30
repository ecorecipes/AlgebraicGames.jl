module AlgebraicGamesWildlifeEpidemiologyExt

using AlgebraicGames
using AlgebraicGames: CostGameNet, DynamicGameNet, MFGProblem, Institution,
                      add_player!, add_transition!, add_game_decision!,
                      add_control_link!, add_cost!
import WildlifeEpidemiology as WE

_handles_game_net(model) = model isa WE.MultiHostEnvModel

function _to_game_net_impl(m::WE.MultiHostEnvModel;
                           strategic_species::AbstractVector{Int}=collect(1:length(m.species_names)))
    ns = length(m.species_names)
    comp_prefix = m.compartment_type == :SEIR ? (:S, :E, :I, :R) : (:S, :I, :R)
    states = Symbol[]
    for sp in m.species_names, c in comp_prefix
        push!(states, Symbol(sp, :_, c))
    end
    m.has_environment && push!(states, :EnvPathogen)

    dg = DynamicGameNet(states)
    for idx in strategic_species
        sp = m.species_names[idx]
        p = Symbol(sp, :_manager)
        add_player!(dg, p)
        add_game_decision!(dg, Symbol(sp, :_vaccinate), p;
                           observes=[Symbol(sp, :_S), Symbol(sp, :_I)],
                           actions=[:low, :high])
    end

    for i in 1:ns
        sp_i = m.species_names[i]
        S_i = Symbol(sp_i, :_S)
        I_i = Symbol(sp_i, :_I)
        R_i = Symbol(sp_i, :_R)
        inf_target = m.compartment_type == :SEIR ? Symbol(sp_i, :_E) : I_i

        for j in 1:ns
            if m.beta[i, j] > 0.0
                sp_j = m.species_names[j]
                I_j = Symbol(sp_j, :_I)
                tname = Symbol(:inf_, sp_i, :_from_, sp_j)
                add_transition!(dg, tname, m.beta[i, j] * (1.0 - m.biosecurity_reduction),
                                [S_i, I_j], [inf_target, I_j])
            end
        end
        if m.compartment_type == :SEIR && m.sigma[i] > 0.0
            add_transition!(dg, Symbol(:prog_, sp_i), m.sigma[i],
                            [Symbol(sp_i, :_E)], [I_i])
        end
        if m.gamma[i] > 0.0
            add_transition!(dg, Symbol(:rec_, sp_i), m.gamma[i], [I_i], [R_i])
        end
        if m.compartment_type == :SIRS && m.omega[i] > 0.0
            add_transition!(dg, Symbol(:wane_, sp_i), m.omega[i], [R_i], [S_i])
        end
        vname = Symbol(:vacc_, sp_i)
        add_transition!(dg, vname, max(m.vaccination_rate[i], 0.0), [S_i], [R_i])
        if i in strategic_species
            add_control_link!(dg, Symbol(sp_i, :_vaccinate), vname; modifier=:additive)
        end
        if m.has_environment
            if m.shedding[i] > 0.0
                add_transition!(dg, Symbol(:shed_, sp_i), m.shedding[i],
                                [I_i], [I_i, :EnvPathogen])
            end
            if m.env_transmission[i] > 0.0
                add_transition!(dg, Symbol(:env_inf_, sp_i),
                                m.env_transmission[i] * (1.0 - m.biosecurity_reduction),
                                [S_i, :EnvPathogen], [inf_target, :EnvPathogen])
            end
        end
    end
    if m.has_environment && m.env_decay > 0.0
        add_transition!(dg, :env_decay, m.env_decay, [:EnvPathogen], Symbol[])
    end

    stride = length(comp_prefix)
    for i in 1:ns, (k, c) in enumerate(comp_prefix)
        dg.initial[Symbol(m.species_names[i], :_, c)] = m.initial_state[(i - 1) * stride + k]
    end
    if m.has_environment
        dg.initial[:EnvPathogen] = m.initial_state[end]
    end

    cg = CostGameNet(dg)
    for idx in strategic_species
        sp = m.species_names[idx]
        p = Symbol(sp, :_manager)
        add_cost!(cg, Symbol(sp, :_inf_cost), p, :linear_state, Symbol(sp, :_I), 1.0)
        add_cost!(cg, Symbol(sp, :_vacc_cost), p, :quadratic_control,
                  Symbol(sp, :_vaccinate), 1.0)
    end
    return cg
end

function _wildlife_vaccination_mfg_impl(m::WE.MultiHostEnvModel;
                                        focal_species::Int=1,
                                        c_vacc::Float64=1.0,
                                        c_inf::Float64=10.0,
                                        v_max::Float64=0.1,
                                        T::Float64=40.0,
                                        Δt::Float64=0.5)
    1 <= focal_species <= length(m.species_names) ||
        throw(ArgumentError("focal_species out of range"))
    n_steps = max(1, round(Int, T / Δt))
    ns = length(m.species_names)
    is_seir = m.compartment_type == :SEIR
    is_sirs = m.compartment_type == :SIRS
    stride = is_seir ? 4 : 3
    e_offset = 2
    i_offset = is_seir ? 3 : 2
    s_idx = (focal_species - 1) * stride + 1
    e_idx = is_seir ? (focal_species - 1) * stride + e_offset : 0
    i_idx = (focal_species - 1) * stride + i_offset
    r_idx = (focal_species - 1) * stride + stride
    inf_idx = is_seir ? e_idx : i_idx

    m0 = copy(m.initial_state)
    J_terminal = zeros(Float64, length(m0))

    forward_dyn = (state, u, t) -> begin
        v = clamp(u[1], 0.0, v_max)
        du = WE.multihost_rhs(m, state, t)
        du[s_idx] -= v * max(state[s_idx], 0.0)
        du[r_idx] += v * max(state[s_idx], 0.0)
        return du
    end
    backward_dyn = (state, J_next, u, t) -> begin
        v = clamp(u[1], 0.0, v_max)
        J_cur = copy(J_next)
        # Force of infection respecting frequency vs density transmission & environment
        foi = 0.0
        for j in 1:ns
            Ij = max(state[(j - 1) * stride + i_offset], 0.0)
            denom = if m.transmission_mode == :frequency
                Nj = sum(max(state[(j - 1) * stride + k], 0.0) for k in 1:stride)
                max(Nj, 1e-12)
            else
                1.0
            end
            foi += m.beta[focal_species, j] * (Ij / denom)
        end
        if m.has_environment
            foi += m.env_transmission[focal_species] * max(state[end], 0.0)
        end
        foi *= (1.0 - m.biosecurity_reduction)

        mu_f = m.mu[focal_species]
        cull_f = m.culling_rate[focal_species]
        v_tot = m.vaccination_rate[focal_species] + v
        J_cur[s_idx] = J_next[s_idx] +
                       Δt * (0.5 * c_vacc * v^2 +
                             foi * (J_next[inf_idx] - J_next[s_idx]) +
                             v_tot * (J_next[r_idx] - J_next[s_idx]) -
                             (mu_f + cull_f) * J_next[s_idx])
        if is_seir
            J_cur[e_idx] = J_next[e_idx] +
                           Δt * (m.sigma[focal_species] * (J_next[i_idx] - J_next[e_idx]) -
                                 (mu_f + cull_f) * J_next[e_idx])
        end
        J_cur[i_idx] = J_next[i_idx] +
                       Δt * (c_inf +
                             (m.gamma[focal_species] + m.treatment_rate[focal_species]) *
                             (J_next[r_idx] - J_next[i_idx]) -
                             (mu_f + m.alpha[focal_species] + cull_f +
                              m.selective_culling_rate[focal_species]) * J_next[i_idx])
        if is_sirs
            J_cur[r_idx] = J_next[r_idx] +
                           Δt * (m.omega[focal_species] * (J_next[s_idx] - J_next[r_idx]) -
                                 (mu_f + cull_f) * J_next[r_idx])
        elseif mu_f + cull_f > 0.0
            J_cur[r_idx] = J_next[r_idx] - Δt * (mu_f + cull_f) * J_next[r_idx]
        end
        return J_cur
    end
    opt_ctrl = (state, J_next, t) -> begin
        v_raw = (J_next[s_idx] - J_next[r_idx]) / max(c_vacc, 1e-12)
        return [clamp(v_raw, 0.0, v_max)]
    end
    run_cost = (state, u, t) -> begin
        v = clamp(u[1], 0.0, v_max)
        return c_inf * max(state[i_idx], 0.0) + 0.5 * c_vacc * v^2 * max(state[s_idx], 0.0)
    end
    return MFGProblem(n_steps, Δt, m0, J_terminal,
                      forward_dyn, backward_dyn, opt_ctrl, run_cost, (0.0, v_max))
end

function _biosecurity_institution_impl(; biosecurity_boost::Float64=0.0,
                                       vaccination_boost::Float64=0.0,
                                       culling_boost::Float64=0.0)
    return Institution(m -> begin
                           m isa WE.MultiHostEnvModel ||
                               throw(ArgumentError("biosecurity_institution applies to WildlifeEpidemiology.MultiHostEnvModel"))
                           new_bio = clamp(m.biosecurity_reduction + biosecurity_boost, 0.0,
                                           1.0)
                           new_vacc = max.(0.0, m.vaccination_rate .+ vaccination_boost)
                           new_cull = max.(0.0, m.culling_rate .+ culling_boost)
                           WE.MultiHostEnvModel(copy(m.species_names), m.compartment_type,
                                                m.transmission_mode,
                                                copy(m.beta), copy(m.sigma), copy(m.gamma),
                                                copy(m.omega),
                                                copy(m.recruitment), copy(m.mu),
                                                copy(m.alpha),
                                                new_vacc, new_cull,
                                                copy(m.selective_culling_rate),
                                                copy(m.treatment_rate), m.has_environment,
                                                copy(m.shedding), copy(m.env_transmission),
                                                m.env_decay,
                                                new_bio, copy(m.initial_state))
                       end)
end

end # module AlgebraicGamesWildlifeEpidemiologyExt
