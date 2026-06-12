#=
Externality: a teleological / lens-style decomposition of the epidemic
externality (Bridge 9). The open-game view makes the backward continuation value
explicit; epidemic vaccination/distancing games are exactly anticipatory — a
private action today reshapes future prevalence and hence future value.

The infection externality is the gap between what an infection costs the
INDIVIDUAL (the Nash value `J_I`, computed with the mean field frozen, so the
agent ignores the cost they impose on others) and what it costs SOCIETY (the
planner costate `λ_I`, which internalises onward transmission). The difference
`λ_I − J_I` is the uninternalised externality; its observable consequences are
that the planner distances more and that the Nash welfare is worse (PoA ≥ 1).
=#

"""
    externality_decomposition(; β=0.5, γ=0.25, c_I=1.0, c_u=2.0, T=50.0, Δt=0.5,
                              S0=0.99, I0=0.01, maxiter=300, tol=1e-6) -> NamedTuple

Solve the SIR-NPI game as a Nash MFG and as a social optimum on the same
parameters and decompose the infection externality. Returns:

- `ts` — time grid;
- `JI_nash` — individual marginal cost of an infection `J_I(t)` (frozen mean field);
- `λI_so` — planner marginal social cost of an infection `λ_I(t)`;
- `externality` — `λ_I(t) − J_I(t)`, the uninternalised externality;
- `control_gap` — `u_SO(t) − u_Nash(t)`, the extra distancing the planner mandates;
- `poa` — Price of Anarchy `cost_Nash / cost_SO ≥ 1`;
- `mean_externality`, `peak_externality`, `welfare_gap` (`cost_Nash − cost_SO`),
  and the underlying `nash`/`so` `MFGSolution`s.
"""
function externality_decomposition(; β=0.5, γ=0.25, c_I=1.0, c_u=2.0,
                                     T=50.0, Δt=0.5, S0=0.99, I0=0.01,
                                     maxiter=300, tol=1e-6)
    nash = solve_nash_mfg(sir_npi_nash(; β, γ, c_I, c_u, T, Δt, S0, I0);
                          maxiter=maxiter, tol=tol)
    so = solve_social_optimum(sir_npi_social_optimum(; β, γ, c_I, c_u, T, Δt, S0, I0);
                              maxiter=maxiter, tol=tol)

    n = length(nash.u_traj)
    ts = collect(range(0.0, T, length=n + 1))
    JI_nash = [nash.J_traj[t][2] for t in 1:n+1]      # individual value of being infected
    λI_so = [so.J_traj[t][2] for t in 1:n+1]          # planner marginal social cost
    externality = λI_so .- JI_nash
    control_gap = [so.u_traj[t][1] - nash.u_traj[t][1] for t in 1:n]

    poa = nash.cost / so.cost
    (ts=ts, JI_nash=JI_nash, λI_so=λI_so, externality=externality,
     control_gap=control_gap, poa=poa,
     mean_externality=sum(externality) / length(externality),
     peak_externality=maximum(externality),
     welfare_gap=nash.cost - so.cost,
     nash=nash, so=so)
end
