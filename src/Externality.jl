#=
Externality: lens-style decomposition of the uninternalised infection externality
between Nash equilibrium and social optimum.
=#

"""
    externality_decomposition(; β=0.5, γ=0.25, c_I=1.0, c_u=2.0, T=50.0, Δt=0.5,
                              S0=0.99, I0=0.01, maxiter=300, tol=1e-6) -> NamedTuple

Solve the SIR-NPI game as a Nash MFG and as a social optimum on the same parameters
and decompose the infection externality `λ_I(t) - J_I(t)`. Returns:
`ts`, `JI_nash`, `λI_so`, `externality`, `control_gap`, `poa`, `mean_externality`,
`peak_externality`, `welfare_gap`, `nash`, and `so`.
"""
function externality_decomposition(; β=0.5, γ=0.25, c_I=1.0, c_u=2.0,
                                   T=50.0, Δt=0.5, S0=0.99, I0=0.01,
                                   maxiter=300, tol=1e-6)
    nash = solve_nash_mfg(sir_npi_nash(; β, γ, c_I, c_u, T, Δt, S0, I0);
                          maxiter=maxiter, tol=tol)
    so = solve_social_optimum(sir_npi_social_optimum(; β, γ, c_I, c_u, T, Δt, S0, I0);
                              maxiter=maxiter, tol=tol)

    n = length(nash.u_traj)
    ts = collect(range(0.0, T; length=n + 1))
    JI_nash = [nash.J_traj[t][2] for t in 1:(n + 1)]
    λI_so = [so.J_traj[t][2] for t in 1:(n + 1)]
    externality = λI_so .- JI_nash
    control_gap = [so.u_traj[t][1] - nash.u_traj[t][1] for t in 1:n]

    poa = so.cost > 0.0 ? nash.cost / so.cost : (nash.cost == 0.0 ? 1.0 : Inf)
    return (ts=ts, JI_nash=JI_nash, λI_so=λI_so, externality=externality,
            control_gap=control_gap, poa=poa,
            mean_externality=sum(externality) / length(externality),
            peak_externality=maximum(externality),
            welfare_gap=nash.cost - so.cost,
            nash=nash, so=so)
end
