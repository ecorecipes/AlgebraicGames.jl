#=
Observation: partially-observed / Bayesian epidemic & ecological MFGs.
=#

"""
    reporting_channel(; ascertainment=0.5, compartment=2) -> Lens

A surveillance/reporting channel as a [`Lens`](@ref): forward scales compartment index
`compartment` (default `2`, infected prevalence in SIR) by `ascertainment ∈ [0, 1]`,
leaving other compartments untouched; backward is the adjoint scaling on the same
compartment. Channels compose sequentially via `⋅`, multiplying ascertainments.
"""
function reporting_channel(; ascertainment::Real=0.5, compartment::Int=2)
    a = Float64(ascertainment)
    (0.0 <= a <= 1.0) ||
        throw(ArgumentError("ascertainment must lie in [0, 1], got $ascertainment"))
    compartment >= 1 ||
        throw(ArgumentError("compartment index must be >= 1, got $compartment"))
    function _scale_comp(m)
        r = collect(float.(m))
        compartment <= length(r) ||
            throw(BoundsError(r, compartment))
        r[compartment] *= a
        return r
    end
    return pure_lens(_scale_comp, identity)
end

"""
    report_observation(channel::Lens, m) -> Vector

Run a reporting channel forward: returns the reported state for true distribution `m`.
"""
report_observation(channel::Lens, m) = channel.run(m)[1]

# Unexported compatibility alias (avoids export clash with BayesianNetworks/CID `report`)
const report = report_observation

"""
    update_game_belief(prior, obs; gain=0.5) -> typeof(prior)

A precision-weighted convex belief update: `post = (1 - gain) * prior + gain * obs`,
with `gain ∈ [0, 1]`. The posterior lies elementwise between `prior` and `obs`.
"""
function update_game_belief(prior, obs; gain::Real=0.5)
    g = Float64(gain)
    (0.0 <= g <= 1.0) || throw(ArgumentError("gain must lie in [0, 1], got $gain"))
    return (1.0 - g) .* prior .+ g .* obs
end

# Unexported compatibility alias (avoids export clash with AdaptiveManagement.belief_update)
const belief_update = update_game_belief

"""
    observed_mfg(prob::MFGProblem, channel::Lens) -> MFGProblem

Wrap an [`MFGProblem`](@ref) so agents best-respond to the reported state produced by
`channel` while true forward/backward dynamics evolve on the underlying state.
With perfect ascertainment (`ascertainment=1.0`), coincides identically with `prob`.
"""
function observed_mfg(prob::MFGProblem, channel::Lens)
    rep(m) = report_observation(channel, m)
    return MFGProblem(prob.n_steps, prob.Δt, prob.m0, prob.J_terminal,
                      prob.forward_dynamics, prob.backward_dynamics,
                      (m, J_next, t) -> prob.optimal_control(rep(m), J_next, t),
                      prob.running_cost, prob.control_bounds)
end
