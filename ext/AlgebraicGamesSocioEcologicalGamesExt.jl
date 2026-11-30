module AlgebraicGamesSocioEcologicalGamesExt

using AlgebraicGames
using AlgebraicGames: OpenGame, Lens, Context, DiagnosticInfo, Institution,
                      CostGameNet, DynamicGameNet, GameBoundary, OpenGameMorphism,
                      MFGProblem, simultaneous_game, sequential_game,
                      open_morphism, add_player!, add_transition!, add_decision!,
                      add_control_link!, add_cost!
import AlgebraicGames: to_open_game
import SocioEcologicalGames as SEG

"""
    to_open_game(g::SocioEcologicalGames.BimatrixGame) -> OpenGame

Lift a 2-player `BimatrixGame` into an executable simultaneous `OpenGame`.
"""
function to_open_game(g::SEG.BimatrixGame)
    p1 = string(g.players[1])
    p2 = string(g.players[2])
    r_idx = Dict(a => i for (i, a) in enumerate(g.row_actions))
    c_idx = Dict(a => j for (j, a) in enumerate(g.col_actions))
    A = copy(g.A)
    B = copy(g.B)
    return simultaneous_game([p1, p2],
                             [copy(g.row_actions), copy(g.col_actions)],
                             (a1, a2) -> (A[r_idx[a1], c_idx[a2]], B[r_idx[a1], c_idx[a2]]))
end

"""
    to_open_game(g::SocioEcologicalGames.NormalFormGame) -> OpenGame

Lift an `N`-player `NormalFormGame` into an executable simultaneous `OpenGame`.
"""
function to_open_game(g::SEG.NormalFormGame)
    n = length(g.players)
    pnames = [string(p) for p in g.players]
    action_maps = [Dict(a => i for (i, a) in enumerate(g.actions[k])) for k in 1:n]
    payoffs = [copy(P) for P in g.payoffs]
    return simultaneous_game(pnames,
                             [copy(as) for as in g.actions],
                             (acts...) -> ntuple(k -> payoffs[k][(action_maps[j][acts[j]] for j in
                                                                                              1:n)...],
                                                 n))
end

"""
    to_open_game(g::SocioEcologicalGames.StackelbergGame) -> OpenGame

Lift a 2-player `StackelbergGame` into a sequential leader–follower `OpenGame`.
"""
function to_open_game(g::SEG.StackelbergGame)
    l_idx = Dict(a => i for (i, a) in enumerate(g.leader_actions))
    f_idx = Dict(a => j for (j, a) in enumerate(g.follower_actions))
    L = copy(g.leader_payoff)
    F = copy(g.follower_payoff)
    return sequential_game(; players=["leader", "follower"],
                           action_spaces=[copy(g.leader_actions), copy(g.follower_actions)],
                           payoffs=(al, af) -> (L[l_idx[al], f_idx[af]],
                                                F[l_idx[al], f_idx[af]]))
end

"""
    to_open_game(ceg::SocioEcologicalGames.ConservationEnforcementGame) -> OpenGame

Lift a `ConservationEnforcementGame` into a sequential leader–follower `OpenGame`.
"""
function to_open_game(ceg::SEG.ConservationEnforcementGame)
    return to_open_game(SEG.to_stackelberg_game(ceg))
end

function _to_open_game_morphism_impl(g::SEG.DiscreteMarkovGame;
                                     policy_1::Union{Nothing,AbstractMatrix{<:Real}}=nothing,
                                     policy_2::Union{Nothing,AbstractMatrix{<:Real}}=nothing)
    ns = length(g.states)
    na1 = length(g.actions_1)
    na2 = length(g.actions_2)
    pi1 = policy_1 === nothing ? fill(1.0 / na1, ns, na1) : Matrix{Float64}(policy_1)
    pi2 = policy_2 === nothing ? fill(1.0 / na2, ns, na2) : Matrix{Float64}(policy_2)
    size(pi1) == (ns, na1) || throw(ArgumentError("policy_1 must have size ($ns, $na1)"))
    size(pi2) == (ns, na2) || throw(ArgumentError("policy_2 must have size ($ns, $na2)"))

    # Policy-induced Markov transition matrix P[s_next, s] and immediate rewards r1[s], r2[s]
    P = zeros(Float64, ns, ns)
    r1 = zeros(Float64, ns)
    r2 = zeros(Float64, ns)
    for s in 1:ns, a1 in 1:na1, a2 in 1:na2
        w = pi1[s, a1] * pi2[s, a2]
        r1[s] += w * g.rewards_1[s, a1, a2]
        r2[s] += w * g.rewards_2[s, a1, a2]
        for s_next in 1:ns
            P[s_next, s] += w * g.transitions[s_next, s, a1, a2]
        end
    end

    dg = DynamicGameNet(copy(g.states))
    add_player!(dg, g.players[1])
    add_player!(dg, g.players[2])
    add_decision!(dg, Symbol(g.players[1], :_action), g.players[1];
                  observes=copy(g.states), actions=copy(g.actions_1))
    add_decision!(dg, Symbol(g.players[2], :_action), g.players[2];
                  observes=copy(g.states), actions=copy(g.actions_2))
    for s in 1:ns, s_next in 1:ns
        if P[s_next, s] > 0.0
            add_transition!(dg, Symbol(:tr_, g.states[s], :_to_, g.states[s_next]),
                            P[s_next, s], [g.states[s]], [g.states[s_next]])
        end
    end
    net = CostGameNet(dg)
    γ = g.discount
    # Forward lens: state distribution d -> P * d; backward lens: (V1, V2) -> (r1 + γ P' V1, r2 + γ P' V2)
    lens = Lens(d -> begin
                    d_vec = Float64.(collect(d))
                    d_next = P * d_vec
                    (d_next,
                     vals -> (r1 .+ γ .* (P' * Float64.(vals[1])),
                              r2 .+ γ .* (P' * Float64.(vals[2]))))
                end)
    b = GameBoundary(; forward=copy(g.states),
                     backward=[Symbol(g.players[1], :_value),
                               Symbol(g.players[2], :_value)])
    return open_morphism(net; dom=b, cod=b, lens=lens)
end

_handles_game_net(model) = model isa SEG.OstromCPRModel

function _to_game_net_impl(m::SEG.OstromCPRModel; name::Symbol=:ostrom_cpr)
    dg = DynamicGameNet([:resource, :cooperators])
    add_player!(dg, :harvester)
    add_decision!(dg, :cooperate_effort, :harvester;
                  observes=[:resource, :cooperators], actions=[:cooperate, :defect])
    add_transition!(dg, :logistic_growth, m.r, [:resource], [:resource, :resource])
    add_transition!(dg, :harvest_extraction, m.q * m.n_users * m.e_c, [:resource], Symbol[])
    add_transition!(dg, :norm_adoption, m.adaptation_rate, [:resource], [:cooperators])
    add_control_link!(dg, :cooperate_effort, :harvest_extraction; modifier=:linear)
    dg.initial[:resource] = m.initial_state[1]
    dg.initial[:cooperators] = m.initial_state[2]
    cg = CostGameNet(dg)
    add_cost!(cg, :resource_depletion, :harvester, :linear_state, :resource, -m.price)
    add_cost!(cg, :harvest_effort_cost, :harvester, :quadratic_control, :cooperate_effort,
              m.wage)
    return cg
end

function _ostrom_institution_impl(; sanction_scale::Float64=1.0,
                                  wage_scale::Float64=1.0,
                                  effort_cap::Float64=1.0)
    sanction_scale >= 0.0 || throw(ArgumentError("sanction_scale must be non-negative"))
    wage_scale >= 0.0 || throw(ArgumentError("wage_scale must be non-negative"))
    effort_cap > 0.0 || throw(ArgumentError("effort_cap must be positive"))
    return Institution(m -> begin
                           m isa SEG.OstromCPRModel ||
                               throw(ArgumentError("ostrom_institution applies to SocioEcologicalGames.OstromCPRModel"))
                           SEG.OstromCPRModel(;
                                              r=m.r, K=m.K, n_users=m.n_users,
                                              e_c=m.e_c, e_d=min(m.e_d, m.e_d * effort_cap),
                                              alpha=m.alpha, q=m.q, price=m.price,
                                              wage=m.wage * wage_scale,
                                              ostracism_max=m.ostracism_max *
                                                            sanction_scale,
                                              ostracism_steepness=m.ostracism_steepness,
                                              ostracism_threshold=m.ostracism_threshold,
                                              adaptation_rate=m.adaptation_rate,
                                              initial_state=copy(m.initial_state),)
                       end)
end

function _fishery_mfg_impl(model::SEG.GreatFishWarModel;
                           n_steps::Int=20, x0::Float64=0.5)
    n_steps >= 1 || throw(ArgumentError("n_steps must be at least 1"))
    x0 > 0.0 || throw(ArgumentError("x0 must be positive"))
    α = model.alpha
    N = model.n_players
    β = sum(model.beta) / N
    eq = SEG.solve_fish_war(model)
    c_star = eq.nash_harvest_rates[1]

    # Forward dynamics in log-biomass space: y = log(x), so m = [x]
    forward_dyn = (m, u, t) -> begin
        x = max(m[1], 1e-12)
        h = clamp(u[1], 1e-6, 0.99 / N)
        escapement = max(1.0 - N * h, 1e-9)
        x_next = (escapement * x)^α
        return [x_next - x]
    end
    backward_dyn = (m, J_next, u, t) -> begin
        x = max(m[1], 1e-12)
        h = clamp(u[1], 1e-6, 0.99 / N)
        return [-log(h * x) + β * J_next[1]]
    end
    opt_ctrl = (m, J_next, t) -> [c_star]
    run_cost = (m, u, t) -> begin
        x = max(m[1], 1e-12)
        h = clamp(u[1], 1e-6, 0.99 / N)
        return -log(h * x)
    end
    return MFGProblem(n_steps, 1.0, [x0], [0.0],
                      forward_dyn, backward_dyn, opt_ctrl, run_cost,
                      (1e-6, 0.99 / N))
end

end # module AlgebraicGamesSocioEcologicalGamesExt
