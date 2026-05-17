# SIR Dynamics and Ethical Interventions
Simon Frost

## Introduction

In [Vignette
09](../09_ethical_interventions/09_ethical_interventions.qmd) we used
branching process theory to quantify the ethical impact of quarantine,
isolation, and vaccination. That framework captures epidemic
probability, superspreading, and final outcomes — but says nothing about
*dynamics*: how fast does the epidemic grow, when does it peak, and how
high?

Here we complement that analysis using the deterministic **SIR model**,
which provides:

- **Epidemic trajectories** — the time course of susceptible, infected,
  and recovered fractions.
- **Peak prevalence** — the maximum fraction simultaneously infected,
  which determines healthcare capacity requirements.
- **Curve flattening** — how interventions reshape the epidemic, not
  just its final size.

We show that the SIR final size agrees with the branching process attack
rate, validating the connection between the two approaches. But the ODE
reveals additional structure: isolation can dramatically reduce peak
prevalence even when the final size reduction is modest, and a
capacity-aware planner would mandate compliance that a standard planner
would deem too costly.

``` julia
using Pkg; Pkg.activate(@__DIR__)
if !isfile(joinpath(@__DIR__, "Manifest.toml"))
    Pkg.develop(path=joinpath(@__DIR__, "../..")); Pkg.add("Plots")
end
Pkg.instantiate()
```

``` julia
using AlgebraicGames
using Plots
```

## The SIR Model

The classic SIR model divides a population into Susceptible ($S$),
Infected ($I$), and Recovered ($R$) compartments:

$$\frac{dS}{dt} = -\beta S I, \qquad \frac{dI}{dt} = \beta S I - \gamma I, \qquad \frac{dR}{dt} = \gamma I$$

where $\beta$ is the transmission rate and $\gamma$ is the recovery
rate. The basic reproduction number is $R_0 = \beta / \gamma$.

We solve using a fourth-order Runge–Kutta method for trajectory plots:

``` julia
function sir_rk4(β, γ, S0, I0, R0; T=300.0, dt=0.01)
    n = Int(ceil(T / dt)) + 1
    S, I, R = zeros(n), zeros(n), zeros(n)
    t = range(0, step=dt, length=n)
    S[1], I[1], R[1] = S0, I0, R0

    function deriv(s, i, r)
        ds = -β * s * i
        di = β * s * i - γ * i
        dr = γ * i
        return ds, di, dr
    end

    for k in 1:n-1
        s, i, r = S[k], I[k], R[k]
        k1s, k1i, k1r = deriv(s, i, r)
        k2s, k2i, k2r = deriv(s + dt/2*k1s, i + dt/2*k1i, r + dt/2*k1r)
        k3s, k3i, k3r = deriv(s + dt/2*k2s, i + dt/2*k2i, r + dt/2*k2r)
        k4s, k4i, k4r = deriv(s + dt*k3s, i + dt*k3i, r + dt*k3r)
        S[k+1] = s + dt/6 * (k1s + 2k2s + 2k3s + k4s)
        I[k+1] = i + dt/6 * (k1i + 2k2i + 2k3i + k4i)
        R[k+1] = r + dt/6 * (k1r + 2k2r + 2k3r + k4r)
    end
    return collect(t), S, I, R
end
```

For quantitative analysis (welfare calculations, benefit decomposition),
we use **exact analytic formulas** that avoid numerical convergence
issues near the epidemic threshold:

``` julia
"""Peak prevalence for SIR with initial susceptible fraction S₀ and reproduction number R₀."""
function sir_peak(R₀, S₀=1.0)
    R₀ * S₀ <= 1 && return 0.0
    return max(0.0, S₀ - 1/R₀ * (1 + log(R₀ * S₀)))
end

"""Total new infections for SIR with initial susceptible fraction S₀."""
function sir_total_infected(R₀, S₀=1.0)
    R₀ * S₀ <= 1 && return 0.0
    return S₀ * attack_rate(R₀ * S₀)
end
```

``` julia
R₀ = 2.5; γ = 0.1; β = R₀ * γ
I0 = 1e-5

t, S, I, R = sir_rk4(β, γ, 1.0 - I0, I0, 0.0)

plot(t, S, label="S", lw=2, xlabel="Time", ylabel="Fraction",
     title="SIR epidemic (R₀ = $R₀)", legend=:right, xlim=(0, 150))
plot!(t, I, label="I", lw=2)
plot!(t, R, label="R", lw=2)
```

![](10_sir_ethical_files/figure-commonmark/cell-6-output-1.svg)

### Validation

``` julia
conservation_error = maximum(abs.(S .+ I .+ R .- 1.0))
println("Mass conservation error:  ", round(conservation_error, sigdigits=3))
println("Non-negative:             ", all(S .>= 0) && all(I .>= 0) && all(R .>= 0))
println()
println("ODE peak prevalence:      ", round(maximum(I), digits=6))
println("Analytic peak prevalence: ", round(sir_peak(R₀), digits=6))
println()
println("ODE final size:           ", round(R[end], digits=6))
println("Analytic final size:      ", round(sir_total_infected(R₀), digits=6))
println("Branching process A(R₀):  ", round(attack_rate(R₀), digits=6))
```

    Mass conservation error:  3.44e-15
    Non-negative:             true

    ODE peak prevalence:      0.233488
    Analytic peak prevalence: 0.233484

    ODE final size:           0.892646
    Analytic final size:      0.892645
    Branching process A(R₀):  0.892645

The analytic and ODE results agree closely, and the SIR final size
matches the branching process attack rate. Small differences arise from
the finite initial seed $I_0$.

## Final Size: Connecting SIR and Branching Process

The SIR model predicts a final attack rate $A$ satisfying the
transcendental equation $A = 1 - e^{-R_0 A}$. This is *identical* to the
result from branching process theory (`attack_rate()` in the
`EthicalEpidemics` module):

``` julia
Rc_range = 0.5:0.1:4.0

plot(collect(Rc_range), [attack_rate(Rc) for Rc in Rc_range], lw=2,
     label="Analytic A(R₀) = 1 - exp(-R₀·A)",
     xlabel="R₀", ylabel="Attack rate",
     title="SIR final size = branching process attack rate", legend=:bottomright)
scatter!(collect(Rc_range),
         [let _, _, _, R = sir_rk4(Rc*γ, γ, 1.0-I0, I0, 0.0; T=500.0); R[end] end for Rc in Rc_range],
         label="SIR ODE (T=500)", ms=3, alpha=0.7)
```

![](10_sir_ethical_files/figure-commonmark/cell-8-output-1.svg)

The agreement is exact in theory. The numerical SIR slightly
underestimates near $R_0 = 1$ because the epidemic develops slowly there
and may not fully resolve within the simulation horizon.

## Isolation: Reducing Transmission

**Isolation** means that a fraction $c$ of infected individuals reduce
their infectiousness to zero. In the SIR framework, this is modelled as
a constant proportional reduction in the transmission rate:

$$\beta_{\text{eff}} = \beta(1-c), \qquad R_{\text{eff}} = R_0(1-c)$$

This is a steady-state approximation — equivalent to the isolation model
in the branching process framework. (A more realistic model with delayed
isolation after symptom onset would require additional compartments.)

``` julia
c_vals = [0.0, 0.2, 0.4, 0.6]
colors = [:red, :orange, :green, :blue]

p1 = plot(title="Epidemic curves under isolation (R₀=$R₀)",
          xlabel="Time", ylabel="Infected fraction I(t)",
          legend=:topright, xlim=(0, 200))

p2 = plot(title="Cumulative infections",
          xlabel="Time", ylabel="Recovered fraction R(t)",
          legend=:bottomright, xlim=(0, 200))

for (j, c) in enumerate(c_vals)
    β_eff = β * (1 - c)
    t_c, S_c, I_c, R_c = sir_rk4(β_eff, γ, 1.0 - I0, I0, 0.0)
    Reff = round(R₀*(1-c), digits=1)
    plot!(p1, t_c, I_c, lw=2, color=colors[j], label="c=$c (R_eff=$Reff)")
    plot!(p2, t_c, R_c, lw=2, color=colors[j], label="c=$c")
end

plot(p1, p2, layout=(1, 2), size=(900, 400))
```

![](10_sir_ethical_files/figure-commonmark/cell-9-output-1.svg)

At $c = 0.6$, the effective $R_0 = 1.0$ and the epidemic is at the
critical threshold — any additional isolation eliminates it entirely.

## Vaccination: Reducing Susceptibility

**Vaccination** provides pre-epidemic immunity. We model vaccination as
occurring *before* the pathogen is introduced and being perfectly
protective: a fraction $v$ of the population is moved from $S$ to $R$ at
$t = 0$:

$$S(0) = 1 - v, \qquad R(0) = v$$

The effective reproduction number at epidemic onset is
$R_0 \cdot S(0) = R_0(1-v)$, so the **herd immunity threshold** is
$v^* = 1 - 1/R_0$.

``` julia
v_vals = [0.0, 0.2, 0.4, 0.6]

p1 = plot(title="Epidemic curves under vaccination (R₀=$R₀)",
          xlabel="Time", ylabel="Infected fraction I(t)",
          legend=:topright, xlim=(0, 200))

p2 = plot(title="Cumulative new infections",
          xlabel="Time", ylabel="New infections R(t) - v",
          legend=:topright, xlim=(0, 200))

for (j, v) in enumerate(v_vals)
    t_v, S_v, I_v, R_v = sir_rk4(β, γ, 1.0 - v - I0, I0, v)
    plot!(p1, t_v, I_v, lw=2, color=colors[j], label="v=$v")
    plot!(p2, t_v, R_v .- v, lw=2, color=colors[j], label="v=$v")
end

v_herd = 1 - 1/R₀
println("Herd immunity threshold: v* = $(round(v_herd, digits=3))")

plot(p1, p2, layout=(1, 2), size=(900, 400))
```

    Herd immunity threshold: v* = 0.6

![](10_sir_ethical_files/figure-commonmark/cell-10-output-2.svg)

At $v = 0.6 = v^*$, the effective reproduction number at introduction
equals 1 and only a negligible fraction is infected.

## Peak Prevalence: Beyond Final Size

The branching process framework tells us the total number of infections,
but not **when** or **how many are sick simultaneously**. Peak
prevalence determines whether hospitals are overwhelmed — a central
concern in pandemic planning.

For the SIR model, peak prevalence has a closed-form expression:

$$I_{\text{peak}} = S_0 - \frac{1}{R_0}\left(1 + \ln(R_0 \cdot S_0)\right)$$

We use this exact formula to compare how isolation and vaccination
affect peak vs final size:

``` julia
compliance = 0.0:0.01:0.59

# Isolation: R₀_eff = R₀(1-c), S₀ = 1
peaks_iso = [sir_peak(R₀ * (1 - c)) for c in compliance]
finals_iso = [sir_total_infected(R₀ * (1 - c)) for c in compliance]

# Vaccination: R₀ unchanged, S₀ = 1-v
peaks_vax = [sir_peak(R₀, 1.0 - v) for v in compliance]
finals_vax = [sir_total_infected(R₀, 1.0 - v) for v in compliance]

p1 = plot(collect(compliance), finals_iso, lw=2, label="Final size", color=:blue,
          xlabel="Isolation fraction (c)", ylabel="Fraction",
          title="Isolation: final size vs peak", legend=:topright)
plot!(collect(compliance), peaks_iso, lw=2, label="Peak prevalence", color=:red)

p2 = plot(collect(compliance), finals_vax, lw=2, label="Final size", color=:blue,
          xlabel="Vaccination fraction (v)", ylabel="Fraction",
          title="Vaccination: final size vs peak", legend=:topright)
plot!(collect(compliance), peaks_vax, lw=2, label="Peak prevalence", color=:red)

plot(p1, p2, layout=(1, 2), size=(900, 400))
```

![](10_sir_ethical_files/figure-commonmark/cell-11-output-1.svg)

Both interventions reduce peak prevalence, but isolation has a
**disproportionate effect on the peak** relative to final size reduction
— the “flatten the curve” phenomenon:

``` julia
peak_base = sir_peak(R₀)
final_base = sir_total_infected(R₀)

c_plot = Float64[]
ratios = Float64[]

for c in 0.02:0.02:0.55
    peak_red = (peak_base - sir_peak(R₀ * (1 - c))) / peak_base
    final_red = (final_base - sir_total_infected(R₀ * (1 - c))) / final_base
    if final_red > 0.01
        push!(c_plot, c)
        push!(ratios, peak_red / final_red)
    end
end

plot(c_plot, ratios, lw=2, label="Peak reduction / Final size reduction",
     xlabel="Isolation fraction (c)", ylabel="Ratio",
     title="Isolation flattens curves more than it shrinks them (R₀=$R₀)",
     legend=:topleft, color=:purple)
hline!([1.0], ls=:dash, color=:gray, label="Equal effect")
```

![](10_sir_ethical_files/figure-commonmark/cell-12-output-1.svg)

The ratio exceeds 1 across the range: isolation is consistently more
effective at reducing peak strain on healthcare than at reducing total
infections. This insight is invisible to the branching process
framework.

## Benefit Decomposition: SIR vs Branching Process

Using the analytic final size, we can precisely compare isolation and
vaccination benefits between the SIR and branching process frameworks:

``` julia
println("=== Isolation benefit comparison (R₀ = $R₀) ===")
println(rpad("c", 6), rpad("R_eff", 8), rpad("SIR final", 14), rpad("BP final", 14), rpad("Match?", 8))
println("-"^50)

for c in [0.0, 0.1, 0.2, 0.3, 0.4]
    R_eff = R₀ * (1 - c)
    sir_final = sir_total_infected(R_eff)
    bp_final = attack_rate(R_eff)

    println(rpad(c, 6), rpad(round(R_eff, digits=2), 8),
            rpad(round(sir_final, digits=8), 14),
            rpad(round(bp_final, digits=8), 14),
            rpad(sir_final ≈ bp_final ? "✓" : "✗", 8))
end
```

    === Isolation benefit comparison (R₀ = 2.5) ===
    c     R_eff   SIR final     BP final      Match?  
    --------------------------------------------------
    0.0   2.5     0.89264475    0.89264475    ✓       
    0.1   2.25    0.85342242    0.85342242    ✓       
    0.2   2.0     0.79681213    0.79681213    ✓       
    0.3   1.75    0.71269809    0.71269809    ✓       
    0.4   1.5     0.58281164    0.58281164    ✓       

``` julia
println("=== Vaccination benefit comparison (R₀ = $R₀) ===")
println(rpad("v", 6), rpad("R_eff", 8), rpad("SIR unvax", 14), rpad("BP unvax", 14), rpad("Match?", 8))
println("-"^50)

for v in [0.0, 0.1, 0.2, 0.3, 0.4]
    R_eff = R₀ * (1 - v)
    sir_unvax = attack_rate(R_eff)  # same formula!
    vb = vaccination_benefit(R₀, v)
    bp_unvax = vb.unvax_attack_rate

    println(rpad(v, 6), rpad(round(R_eff, digits=2), 8),
            rpad(round(sir_unvax, digits=8), 14),
            rpad(round(bp_unvax, digits=8), 14),
            rpad(sir_unvax ≈ bp_unvax ? "✓" : "✗", 8))
end
```

    === Vaccination benefit comparison (R₀ = 2.5) ===
    v     R_eff   SIR unvax     BP unvax      Match?  
    --------------------------------------------------
    0.0   2.5     0.89264475    0.89264475    ✓       
    0.1   2.25    0.85342242    0.85342242    ✓       
    0.2   2.0     0.79681213    0.79681213    ✓       
    0.3   1.75    0.71269809    0.71269809    ✓       
    0.4   1.5     0.58281164    0.58281164    ✓       

The agreement is exact: both frameworks use the same transcendental
equation for final size. The SIR model adds peak prevalence and timing
information on top.

## Compliance Games

The `ComplianceGame` framework from `EthicalEpidemics.jl` computes Nash
equilibria and social optima based on the final size. We can visualise
how the Nash equilibrium arises: it is the vaccination level where the
private benefit (probability of being infected) equals the compliance
cost.

``` julia
cost = 0.3

v_range_fine = 0.0:0.005:0.7
private_benefit = [attack_rate(R₀ * (1 - v)) for v in v_range_fine]

game = ComplianceGame(Vaccination(), R₀; compliance_cost=cost)
v_nash = nash_compliance(game)
v_social = social_compliance(game)

p = plot(collect(v_range_fine), private_benefit, lw=2, label="Private benefit A(R₀(1-v))",
         xlabel="Vaccination fraction (v)", ylabel="Benefit / Cost",
         title="Vaccination compliance (R₀=$R₀, cost=$cost)", legend=:topright)
hline!([cost], ls=:dash, color=:gray, label="Compliance cost = $cost")
vline!([v_nash], ls=:dot, color=:red, lw=2, label="Nash v* = $(round(v_nash, digits=3))")
vline!([v_social], ls=:dot, color=:blue, lw=2, label="Social opt = $(round(v_social, digits=3))")

plot(p, size=(700, 400))
```

![](10_sir_ethical_files/figure-commonmark/cell-15-output-1.svg)

The Nash equilibrium consistently under-vaccinates relative to the
social optimum because self-interested agents ignore the positive
externality of vaccination (herd immunity).

For isolation, the Nash equilibrium is always zero — an already-infected
person gains nothing from isolating:

``` julia
game_iso = ComplianceGame(Isolation(), R₀; compliance_cost=0.1)
println("Isolation Nash compliance:  ", nash_compliance(game_iso))
println("Isolation Social compliance: ", round(social_compliance(game_iso), digits=3))
```

    Isolation Nash compliance:  0.0
    Isolation Social compliance: 0.6

## Capacity-Aware Social Planning

A planner concerned about healthcare capacity would penalise scenarios
where peak prevalence exceeds hospital capacity $K$. We define an
*alternative* social objective that extends the standard welfare
function:

$$W(c) = \underbrace{A(R_0(1-c))}_{\text{total infections}} + \underbrace{c \cdot c_{\text{policy}}}_{\text{policy cost}} + \underbrace{\lambda \cdot \max(0,\, I_{\text{peak}}(c) - K)}_{\text{capacity penalty}}$$

This is distinct from the `ComplianceGame` framework (which only
considers total infections). When interventions are expensive
($c_{\text{policy}}$ large), the standard planner may forgo compliance
entirely. The capacity-aware planner disagrees: the social cost of
overwhelmed hospitals justifies the investment.

### Isolation

We first examine isolation, where the tension is starkest. Since
isolation has zero private benefit, the Nash equilibrium is always
$c = 0$ regardless of cost. The question is whether a social planner
would mandate it.

``` julia
K = 0.10          # hospital capacity: 10% of population simultaneously
λ_cap = 8.0       # capacity penalty weight
policy_cost = 3.0  # per-unit cost of policy implementation

c_grid = 0.0:0.005:0.6

welfare_standard = [sir_total_infected(R₀ * (1 - c)) + c * policy_cost for c in c_grid]
welfare_capacity = [sir_total_infected(R₀ * (1 - c)) + c * policy_cost +
                    λ_cap * max(0.0, sir_peak(R₀ * (1 - c)) - K) for c in c_grid]

c_opt_std = collect(c_grid)[argmin(welfare_standard)]
c_opt_cap = collect(c_grid)[argmin(welfare_capacity)]

p = plot(collect(c_grid), welfare_standard, lw=2, label="Standard welfare",
         xlabel="Isolation fraction (c)", ylabel="Social cost",
         title="Isolation: standard vs capacity-aware (R₀=$R₀)",
         legend=:topright)
plot!(collect(c_grid), welfare_capacity, lw=2, label="Capacity-aware (K=$K, λ=$λ_cap)", color=:red)
vline!([c_opt_std], ls=:dot, color=:blue, lw=2, label="Standard opt = $(round(c_opt_std, digits=3))")
vline!([c_opt_cap], ls=:dot, color=:red, lw=2, label="Cap-aware opt = $(round(c_opt_cap, digits=3))")

plot(p, size=(700, 400))
```

![](10_sir_ethical_files/figure-commonmark/cell-17-output-1.svg)

``` julia
println("Standard planner optimal isolation:   c = $(round(c_opt_std, digits=3))")
println("  → Total infections: $(round(sir_total_infected(R₀ * (1 - c_opt_std)), digits=3))")
println("  → Peak prevalence:  $(round(sir_peak(R₀ * (1 - c_opt_std)), digits=3))")
println()
println("Capacity-aware optimal isolation:     c = $(round(c_opt_cap, digits=3))")
println("  → Total infections: $(round(sir_total_infected(R₀ * (1 - c_opt_cap)), digits=3))")
println("  → Peak prevalence:  $(round(sir_peak(R₀ * (1 - c_opt_cap)), digits=3))")
```

    Standard planner optimal isolation:   c = 0.0
      → Total infections: 0.893
      → Peak prevalence:  0.233

    Capacity-aware optimal isolation:     c = 0.32
      → Total infections: 0.691
      → Peak prevalence:  0.1

When interventions are expensive ($c_{\text{policy}} = 3$), the standard
planner finds it cheapest to forgo isolation entirely ($c = 0$). The
capacity-aware planner disagrees: it mandates enough isolation to bring
the peak below hospital capacity $K$.

``` julia
# Compare epidemic curves at the two optima
t1, _, I1, _ = sir_rk4(β * (1 - c_opt_std), γ, 1.0 - I0, I0, 0.0)
t2, _, I2, _ = sir_rk4(β * (1 - c_opt_cap), γ, 1.0 - I0, I0, 0.0)

plot(t1, I1, lw=2, label="Standard opt (c=$(round(c_opt_std, digits=3)))",
     xlabel="Time", ylabel="Infected fraction I(t)",
     title="Isolation: epidemic curves at optima", legend=:topright, xlim=(0, 200))
plot!(t2, I2, lw=2, label="Cap-aware opt (c=$(round(c_opt_cap, digits=3)))", color=:red)
hline!([K], ls=:dash, color=:gray, lw=1, label="Hospital capacity K=$K")
```

![](10_sir_ethical_files/figure-commonmark/cell-19-output-1.svg)

### Vaccination

The same analysis applies to vaccination. With moderate policy costs,
the standard planner already drives vaccination to near herd immunity,
where the peak is negligible. But with expensive programmes, the gap
between standard and capacity-aware planning opens up:

``` julia
v_grid = 0.0:0.005:0.65

welfare_vax_std = [(1-v) * attack_rate(R₀ * (1-v)) + v * policy_cost for v in v_grid]
welfare_vax_cap = [(1-v) * attack_rate(R₀ * (1-v)) + v * policy_cost +
                   λ_cap * max(0.0, sir_peak(R₀, 1.0-v) - K) for v in v_grid]

v_opt_std = collect(v_grid)[argmin(welfare_vax_std)]
v_opt_cap = collect(v_grid)[argmin(welfare_vax_cap)]

p = plot(collect(v_grid), welfare_vax_std, lw=2, label="Standard welfare",
         xlabel="Vaccination fraction (v)", ylabel="Social cost",
         title="Vaccination: standard vs capacity-aware (R₀=$R₀)",
         legend=:topright)
plot!(collect(v_grid), welfare_vax_cap, lw=2, label="Capacity-aware (K=$K, λ=$λ_cap)", color=:red)
vline!([v_opt_std], ls=:dot, color=:blue, lw=2, label="Standard opt = $(round(v_opt_std, digits=3))")
vline!([v_opt_cap], ls=:dot, color=:red, lw=2, label="Cap-aware opt = $(round(v_opt_cap, digits=3))")

plot(p, size=(700, 400))
```

![](10_sir_ethical_files/figure-commonmark/cell-20-output-1.svg)

``` julia
# Compare epidemic curves
t1, _, I1, _ = sir_rk4(β, γ, 1.0 - v_opt_std - I0, I0, v_opt_std)
t2, _, I2, _ = sir_rk4(β, γ, 1.0 - v_opt_cap - I0, I0, v_opt_cap)

plot(t1, I1, lw=2, label="Standard opt (v=$(round(v_opt_std, digits=3)))",
     xlabel="Time", ylabel="Infected fraction I(t)",
     title="Vaccination: epidemic curves at optima", legend=:topright, xlim=(0, 250))
plot!(t2, I2, lw=2, label="Cap-aware opt (v=$(round(v_opt_cap, digits=3)))", color=:red)
hline!([K], ls=:dash, color=:gray, lw=1, label="Hospital capacity K=$K")
```

![](10_sir_ethical_files/figure-commonmark/cell-21-output-1.svg)

### Sensitivity to Hospital Capacity

The capacity threshold $K$ determines how aggressively the planner
invests in compliance. Lower capacity (smaller $K$) amplifies the
incentive:

``` julia
K_vals = [0.05, 0.10, 0.15, 0.20]

p = plot(xlabel="Isolation fraction (c)", ylabel="Capacity-aware social cost",
         title="Sensitivity to hospital capacity K", legend=:topright)

for K_val in K_vals
    w = [sir_total_infected(R₀ * (1-c)) + c * policy_cost +
         λ_cap * max(0.0, sir_peak(R₀ * (1-c)) - K_val) for c in c_grid]
    c_opt = collect(c_grid)[argmin(w)]
    plot!(collect(c_grid), w, lw=2, label="K=$K_val (opt c=$(round(c_opt, digits=2)))")
end

plot(p, size=(700, 400))
```

![](10_sir_ethical_files/figure-commonmark/cell-22-output-1.svg)

With very limited hospital capacity ($K = 0.05$), even expensive
isolation is justified because the capacity penalty dominates.

## Summary: SIR vs Branching Process

| Quantity                 | Branching Process | SIR ODE |
|--------------------------|:-----------------:|:-------:|
| Final size / attack rate |         ✓         |    ✓    |
| Epidemic probability     |         ✓         |    —    |
| Superspreading effects   |         ✓         |    —    |
| Peak prevalence          |         —         |    ✓    |
| Epidemic timing          |         —         |    ✓    |
| Curve flattening         |         —         |    ✓    |
| Capacity planning        |         —         |    ✓    |

The two frameworks are complementary:

- **Branching process** (Vignette 09): Best for early-epidemic questions
  — will an introduction cause an outbreak? How does superspreading
  affect risk? What is the final toll?
- **SIR ODE** (this vignette): Best for planning questions — when will
  the peak hit? Can hospitals cope? How much does isolation flatten the
  curve?

For **total infections**, they agree exactly. For **policy design**, the
SIR model reveals that interventions (especially isolation) have
benefits beyond final size reduction: they reshape the epidemic curve in
ways that matter for healthcare systems.

### Key findings

1.  **Final size agreement**: SIR and branching process attack rates are
    identical — both solve the same transcendental equation.
2.  **Peak vs final size**: Isolation reduces peak prevalence
    proportionally more than final size — the “flatten the curve”
    effect.
3.  **Capacity-aware planning**: A planner who accounts for hospital
    capacity mandates higher compliance than one who only minimises
    total infections. When interventions are expensive, the standard
    planner may forgo them entirely, while the capacity-aware planner
    mandates them to keep the peak below capacity.
4.  **Isolation remains a pure public good**: Even in the SIR framework,
    an already-infected person gains nothing from isolating, so Nash
    compliance is zero. The case for mandated isolation rests entirely
    on collective benefit — amplified when healthcare capacity is
    scarce.

### References

Roberts, D., Jamrozik, E., Heriot, G. S., Selgelid, M. J., & Miller, J.
C. (2023). Quantifying the impact of individual and collective
compliance with infection control measures for ethical public health
policy. *Science Advances*, 9(18), eabn7153.
[Link](https://www.science.org/doi/10.1126/sciadv.abn7153)
