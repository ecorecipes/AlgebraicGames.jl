#=
Observation: partially-observed / Bayesian epidemic MFGs (Bridge 6). Epidemic
agents and regulators do not see the true state — they act on REPORTED prevalence
(noisy, under-ascertained, delayed) and on BELIEFS formed from it. This module
makes the true-state → reported-state → belief pipeline first-class as composable
lenses, so that "policy changes transmission" vs "policy changes information" are
distinct, wireable interventions.
=#

"""
    reporting_channel(; ascertainment=0.5) -> Lens

A surveillance/reporting channel as a `Lens`: forward it under-ascertains the
infected compartment (reported prevalence `= ascertainment · I`), leaving `S, R`
untouched; backward is the trivial adjoint. Channels compose with `⋅`
(`compose_seq`), multiplying ascertainments.
"""
function reporting_channel(; ascertainment::Float64=0.5)
    report(m) = (r = collect(float.(m)); r[2] *= ascertainment; r)
    pure_lens(report, identity)
end

"""
    report(channel::Lens, m) -> Vector

Run a reporting channel forward: the reported state for the true distribution `m`.
"""
report(channel::Lens, m) = channel.run(m)[1]

"""
    belief_update(prior, obs; gain=0.5) -> typeof(prior)

A precision-weighted (Kalman-style) belief update: `post = (1 − gain)·prior +
gain·obs`, with `gain ∈ [0,1]` the weight placed on the new observation. The
posterior lies between the prior and the observation.
"""
belief_update(prior, obs; gain::Float64=0.5) = (1 - gain) .* prior .+ gain .* obs

"""
    observed_mfg(prob::MFGProblem, channel::Lens) -> MFGProblem

Wrap an `MFGProblem` so the representative agent best-responds to the REPORTED
prevalence: the optimal-control map is precomposed with the reporting channel,
while the true forward/backward dynamics are unchanged. Solvable with
`solve_nash_mfg`. With perfect ascertainment the wrapped problem coincides with
the original.
"""
function observed_mfg(prob::MFGProblem, channel::Lens)
    rep(m) = report(channel, m)
    MFGProblem(prob.n_steps, prob.Δt, prob.m0, prob.J_terminal,
               prob.forward_dynamics, prob.backward_dynamics,
               (m, J_next, t) -> prob.optimal_control(rep(m), J_next, t),
               prob.running_cost, prob.control_bounds)
end
