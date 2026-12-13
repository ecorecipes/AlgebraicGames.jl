# Vaccination Games: Nash, Social Optimum, and Finite-N
Simon Frost

## Introduction

Vaccination is a classic example of a public good with strategic
externalities. When an individual is vaccinated, they protect not only
themselves but also others by reducing transmission — a positive
externality that purely self-interested agents ignore. This
*free-riding* tension is central to the economics of vaccine uptake.

This vignette explores vaccination through three complementary lenses:

1.  **Nash equilibrium (mean field)** — each agent independently
    optimises their vaccination rate, taking the population trajectory
    as given.
2.  **Social optimum (mean field)** — a central planner internalises the
    positive externality and chooses the population-wide vaccination
    rate.
3.  **Finite-N game** — the same problem with a discrete number of
    agents, allowing us to study how the mean-field approximation
    improves as $N \to \infty$.

The gap between the Nash and Social Optimum costs quantifies the *Price
of Anarchy*: the welfare loss due to decentralised decision-making.

``` julia
using Pkg; Pkg.activate(@__DIR__)
if !isfile(joinpath(@__DIR__, "Manifest.toml"))
    Pkg.develop(path=joinpath(@__DIR__, "../..")); Pkg.add(["Catlab", "Plots"])
end
Pkg.instantiate()
```

``` julia
using AlgebraicGames
using Plots
```

## The SIR vaccination model

We consider an SIR model where susceptible individuals can choose a
vaccination rate $v(t) \in [0, v_{\max}]$. Vaccination moves
susceptibles directly to the recovered/immune compartment at rate
$v(t)$:

$$
\begin{aligned}
\dot{S} &= -\beta S I - v S \\
\dot{I} &= \beta S I - \gamma I \\
\dot{R} &= \gamma I + v S
\end{aligned}
$$

The individual cost trades off infection risk against vaccination cost:

$$
J = \int_0^T \big[ c_I \cdot I(t) + c_v \cdot v(t) \big] \, dt
$$

Because the cost is *linear* in $v$, the optimal policy is
**bang-bang**: vaccinate at the maximum rate whenever the marginal
benefit of vaccination exceeds its cost, and do not vaccinate otherwise.

### Calibration

We use the rate parameters from [Laguzet & Turinici
(2015)](https://doi.org/10.1007/s00285-015-0880-2) and [Doncel, Gast &
Gaujal (2022)](https://doi.org/10.1016/j.ejor.2021.08.046), scaled to a
unit time horizon (1 year), starting from an ongoing epidemic
($S_0 = 0.6$, $I_0 = 0.2$, $R_0^{\text{init}} = 0.2$) where both the
Nash and Social Optimum admit pure-strategy bang-bang threshold
equilibria:

``` julia
β = 73.0     # transmission rate
γ = 36.5     # recovery rate (R₀ = β/γ = 2)
c_I = 36.5   # cost of being infected (per unit time)
c_v = 0.5    # cost of vaccination (per unit time)
v_max = 10.0 # maximum vaccination rate
T = 1.0      # time horizon
S0 = 0.6     # initial fraction susceptible
I0 = 0.2     # initial fraction infected
println("R₀ = $(β/γ)")
```

    R₀ = 2.0

## Nash MFG equilibrium

In the Nash setting, each agent independently decides whether to
vaccinate, taking the population-level infection trajectory $I(t)$ as
given. The value function $J_S(t)$ for a susceptible satisfies a
backward ODE; the optimal policy is:

$$
v^*(t) = \begin{cases} v_{\max} & \text{if } J_S(t) > c_v \\ 0 & \text{otherwise} \end{cases}
$$

Intuitively, an agent vaccinates when the future cost of remaining
susceptible exceeds the vaccination cost.

``` julia
nash_prob = sir_vaccination_nash(; β, γ, c_I, c_v, v_max, T, S0=S0, I0=I0)
nash_sol = solve_nash_mfg(nash_prob; damping=1.0, maxiter=50, tol=1e-8)
println("Nash: converged=$(nash_sol.converged), cost=$(round(nash_sol.cost, digits=6)), " *
        "iterations=$(nash_sol.iterations)")
```

    Nash: converged=true, cost=0.580867, iterations=8

The Nash policy switches from vaccinating ($v = v_{\max}$) to not
vaccinating ($v = 0$) at a specific **switch time** $t^*$:

``` julia
n_steps = round(Int, T / 1e-4)
nash_switch = findfirst(v -> v[1] < v_max / 2, nash_sol.u_traj)
if nash_switch !== nothing
    println("Nash switch time: t* ≈ $(round((nash_switch - 1) * 1e-4, digits=4))")
end
```

    Nash switch time: t* ≈ 0.0246

## Social optimum

A social planner who internalises the externality solves a different
backward equation. The key difference is that the planner accounts for
the fact that vaccinating one susceptible individual benefits *all*
remaining susceptibles (by reducing transmission). This leads to a later
switch time — the planner continues vaccinating longer to capture the
herd-immunity benefit.

``` julia
so_prob = sir_vaccination_social_optimum(; β, γ, c_I, c_v, v_max, T, S0=S0, I0=I0)
so_sol = solve_social_optimum(so_prob; damping=1.0, maxiter=50, tol=1e-8)
println("Social Optimum: converged=$(so_sol.converged), cost=$(round(so_sol.cost, digits=6)), " *
        "iterations=$(so_sol.iterations)")
```

    Social Optimum: converged=true, cost=0.575056, iterations=7

``` julia
so_switch = findfirst(v -> v[1] < v_max / 2, so_sol.u_traj)
if so_switch !== nothing
    println("Social Optimum switch time: t* ≈ $(round((so_switch - 1) * 1e-4, digits=4))")
end
```

    Social Optimum switch time: t* ≈ 0.0415

## Welfare comparison

The social optimum vaccinates for longer because the planner values the
indirect protection that vaccination provides. This gap between Nash and
Social Optimum costs is the **Price of Anarchy** (PoA):

``` julia
PoA = nash_sol.cost / so_sol.cost
println("Price of Anarchy: $(round(PoA, digits=4))")
println("  Nash cost:           $(round(nash_sol.cost, digits=6))")
println("  Social Optimum cost: $(round(so_sol.cost, digits=6))")
println("  Welfare gap:         $(round(nash_sol.cost - so_sol.cost, digits=6))")
```

    Price of Anarchy: 1.0101
      Nash cost:           0.580867
      Social Optimum cost: 0.575056
      Welfare gap:         0.005812

### Trajectory comparison

``` julia
ts = range(0, T, length=n_steps + 1)
p1 = plot(ts, [m[2] for m in nash_sol.m_traj], label="Nash", lw=2,
          xlabel="Time", ylabel="Infected (I)", title="Infection trajectories",
          xlims=(0, 0.25))
plot!(p1, ts, [m[2] for m in so_sol.m_traj], label="Social Optimum", lw=2, ls=:dash)

# Find uncontrolled trajectory for reference
uncontrolled = sir_vaccination_nash(; β, γ, c_I, c_v=1e10, v_max, T, S0=S0, I0=I0)
unc_sol = solve_nash_mfg(uncontrolled; maxiter=1)
plot!(p1, ts, [m[2] for m in unc_sol.m_traj], label="Uncontrolled", lw=1, ls=:dot, color=:gray)
p1
```

![](07_vaccination_games_files/figure-commonmark/cell-10-output-1.svg)

``` julia
# Thin the control trajectory for a cleaner plot
stride = max(1, n_steps ÷ 1000)
ts_ctrl = ts[1:stride:end-1]
p2 = plot(ts_ctrl, [nash_sol.u_traj[i][1] for i in 1:stride:n_steps],
          label="Nash", lw=2, xlabel="Time", ylabel="Vaccination rate v(t)",
          title="Vaccination policies", xlims=(0, 0.08), ylim=(-0.5, v_max + 0.5))
plot!(p2, ts_ctrl, [so_sol.u_traj[i][1] for i in 1:stride:n_steps],
      label="Social Optimum", lw=2, ls=:dash)
p2
```

![](07_vaccination_games_files/figure-commonmark/cell-11-output-1.svg)

The social planner vaccinates for longer (later switch time), leading to
lower peak infection and lower overall cost.

### Cost decomposition

We can decompose the total cost into vaccination cost and infection
cost:

``` julia
Δt = 1e-4

nash_vax_cost = sum(c_v * nash_sol.m_traj[t][1] * nash_sol.u_traj[t][1] * Δt for t in 1:n_steps)
nash_inf_cost = sum(c_I * nash_sol.m_traj[t][2] * Δt for t in 1:n_steps)
println("Nash:           vaccination=$(round(nash_vax_cost, digits=4)), " *
        "infection=$(round(nash_inf_cost, digits=4)), total=$(round(nash_vax_cost + nash_inf_cost, digits=4))")

so_vax_cost = sum(c_v * so_sol.m_traj[t][1] * so_sol.u_traj[t][1] * Δt for t in 1:n_steps)
so_inf_cost = sum(c_I * so_sol.m_traj[t][2] * Δt for t in 1:n_steps)
println("Social Optimum: vaccination=$(round(so_vax_cost, digits=4)), " *
        "infection=$(round(so_inf_cost, digits=4)), total=$(round(so_vax_cost + so_inf_cost, digits=4))")
```

    Nash:           vaccination=0.0553, infection=0.5256, total=0.5809
    Social Optimum: vaccination=0.0784, infection=0.4967, total=0.5751

The social planner spends *more* on vaccination but saves *much more* on
infection, resulting in a net gain.

## Finite-N game

The mean-field model assumes a continuum of agents. For a finite
population of $N$ agents, each susceptible is a discrete entity that can
be in one of the SIR states. The vaccination decision of each
susceptible depends on the discrete population state $(m_S, m_I)$.

The finite-$N$ game is solved by backward dynamic programming on the
discrete state space
$(t, m_S, m_I) \in \{0, \ldots, C\} \times \{0, \ldots, N\} \times \{0, \ldots, N\}$,
where $C$ is the number of time steps. The solution gives the optimal
vaccination policy for a single susceptible, taking the mass policy (the
strategy of all other susceptibles) as given.

### Nash equilibrium (finite-N)

``` julia
N = 10
eq_result = sir_vaccination_finite_n_equilibrium(N; β, γ, c_I, c_v, v_max, T)
println("Finite-N Nash (N=$N): converged=$(eq_result.converged), " *
        "iterations=$(eq_result.iterations)")
```

    Finite-N Nash (N=10): converged=true, iterations=28

The initial state matching $(S_0, I_0) = (0.6, 0.2)$ at $N = 10$ is
$(m_S, m_I) = (6, 2)$ (within the valid simplex $m_S + m_I \le N$).
Combining the susceptible and infected per-agent values gives the
population-average Nash cost:

``` julia
mS0 = round(Int, S0 * N)
mI0 = round(Int, I0 * N)
Js_init = eq_result.susceptible_values[1, mS0 + 1, mI0 + 1]
Ji_init = eq_result.infected_values[1, mS0 + 1, mI0 + 1]
nash_pop_init = (mS0 * Js_init + mI0 * Ji_init) / N
println("Susceptible value Js (mS=$mS0, mI=$mI0):        $(round(Js_init, digits=6))")
println("Population-average Nash cost (mS=$mS0, mI=$mI0): $(round(nash_pop_init, digits=6))")
```

    Susceptible value Js (mS=6, mI=2):        0.502696
    Population-average Nash cost (mS=6, mI=2): 0.501618

### Social optimum (finite-N)

``` julia
so_result = sir_vaccination_finite_n_social_optimum(N; β, γ, c_I, c_v, v_max, T)
V_so = so_result.values[1, mS0 + 1, mI0 + 1]
println("Social optimum value (mS=$mS0, mI=$mI0):         $(round(V_so, digits=6))")
```

    Social optimum value (mS=6, mI=2):         0.480025

### Convergence to the mean field

As $N$ grows, the finite-$N$ population-average Nash and Social Optimum
costs converge toward their mean-field limits. Using multiples of 5 so
$(m_S, m_I) = (0.6N, 0.2N)$ is exact at every $N$:

``` julia
Ns = [5, 10, 15, 20]
finite_costs = Float64[]
finite_so_costs = Float64[]

for n in Ns
    eq_n = sir_vaccination_finite_n_equilibrium(n; β, γ, c_I, c_v, v_max, T)
    mS = round(Int, S0 * n)
    mI = round(Int, I0 * n)
    js_n = eq_n.susceptible_values[1, mS + 1, mI + 1]
    ji_n = eq_n.infected_values[1, mS + 1, mI + 1]
    push!(finite_costs, (mS * js_n + mI * ji_n) / n)

    so_n = sir_vaccination_finite_n_social_optimum(n; β, γ, c_I, c_v, v_max, T)
    push!(finite_so_costs, so_n.values[1, mS + 1, mI + 1])
    println("N=$n (mS=$mS, mI=$mI): converged=$(eq_n.converged), " *
            "Nash=$(round(finite_costs[end], digits=5)), " *
            "SO=$(round(finite_so_costs[end], digits=5)), " *
            "PoA=$(round(finite_costs[end] / finite_so_costs[end], digits=4))")
end
```

    N=5 (mS=3, mI=1): converged=true, Nash=0.45468, SO=0.42666, PoA=1.0657
    N=10 (mS=6, mI=2): converged=true, Nash=0.50162, SO=0.48002, PoA=1.045
    N=15 (mS=9, mI=3): converged=true, Nash=0.52579, SO=0.50666, PoA=1.0378
    N=20 (mS=12, mI=4): converged=true, Nash=0.53982, SO=0.52227, PoA=1.0336

``` julia
p3 = plot(Ns, finite_costs, marker=:circle, lw=2, label="Finite-N Nash",
          xlabel="N (population size)", ylabel="Population-average cost",
          title="Convergence to mean-field limit")
plot!(p3, Ns, finite_so_costs, marker=:square, lw=2, ls=:dash, label="Finite-N Social Optimum")
hline!(p3, [nash_sol.cost], ls=:dot, lw=1.5, color=:steelblue, label="MFG Nash")
hline!(p3, [so_sol.cost], ls=:dot, lw=1.5, color=:darkorange, label="MFG Social Optimum")
p3
```

![](07_vaccination_games_files/figure-commonmark/cell-17-output-1.svg)

``` julia
p4 = plot(Ns, finite_costs ./ finite_so_costs, marker=:circle, lw=2,
          label="Finite-N PoA", xlabel="N", ylabel="Price of Anarchy",
          title="Price of Anarchy vs. population size")
hline!(p4, [PoA], ls=:dash, label="Mean-field PoA", color=:gray)
p4
```

![](07_vaccination_games_files/figure-commonmark/cell-18-output-1.svg)

## Policy visualisation (finite-N)

The finite-$N$ Nash equilibrium policy is a function of the discrete
state $(t, m_S, m_I)$. We can visualise it as a heatmap showing the
vaccination decision for each population state at a few time points.

``` julia
C = eq_result.C
time_slices = [1, div(C, 4), div(C, 2), div(3C, 4)]

plots_vec = []
for t_idx in time_slices
    t_frac = round(t_idx / C, digits=2)
    mat = eq_result.policy[t_idx, :, :]'
    p = heatmap(0:N, 0:N, mat, xlabel="mS", ylabel="mI",
                title="t/T = $t_frac", clim=(0, v_max),
                colorbar_title="v", aspect_ratio=:equal)
    push!(plots_vec, p)
end
plot(plots_vec..., layout=(2, 2), size=(700, 600))
```

![](07_vaccination_games_files/figure-commonmark/cell-19-output-1.svg)

## Summary

| Concept | Description | Key property |
|----|----|----|
| **Nash MFG** | Each agent optimises selfishly | Under-vaccinates (free-riding) |
| **Social Optimum** | Planner internalises externality | Vaccinates more aggressively |
| **Finite-N Nash** | Discrete agents, DP solution | Converges to MFG as $N \to \infty$ |
| **Price of Anarchy** | Nash cost / SO cost | Quantifies free-riding loss |

The vaccination game illustrates a fundamental tension in public health:
voluntary vaccination is a public good, and rational agents free-ride on
others’ immunity. The Price of Anarchy quantifies this welfare loss and
motivates policy interventions such as subsidies, mandates, or
Stackelberg regulation (explored in vignette 04).
