# Ethical Interventions: Quantifying Compliance Benefits
Simon Frost

## Introduction

Public health interventions such as quarantine, isolation, and
vaccination impose costs on compliant individuals. A central question in
epidemic ethics is whether these costs are justified: does compliance
protect only the individual, or does it generate substantial positive
externalities?

This vignette implements the mathematical framework of [Roberts,
Jamrozik, Heriot, Selgelid & Miller
(2023)](https://www.science.org/doi/10.1126/sciadv.abn7153), which uses
branching process theory to quantify the direct and indirect benefits of
three interventions:

- **Quarantine**: Preventing an exposed individual from entering the
  population.
- **Isolation**: An infected individual reduces their transmission to
  zero.
- **Vaccination**: An individual becomes immune before the epidemic.

We show that self-interested agents systematically under-invest in
compliance (the Nash equilibrium) relative to the social optimum, and
quantify this gap — the *Price of Anarchy* — using the `ComplianceGame`
framework from `AlgebraicGames.jl`.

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

## Offspring Distributions and Epidemic Probability

The framework models disease spread as a branching process. Each
infected individual generates a random number of secondary cases drawn
from an *offspring distribution*. The two standard choices are:

- **Poisson** (no superspreading): mean $R_c$, PGF
  $\mu(x) = e^{R_c(x-1)}$.
- **Negative Binomial** (superspreading): mean $R_c$, dispersion
  $\kappa$, PGF
  $\mu(x) = \left(\frac{\kappa}{\kappa + R_c - R_c x}\right)^\kappa$.

The probability that a single introduction causes a large epidemic is
the largest root $q$ of $\mu(q) = q$. With superspreading ($\kappa$
small), most introductions die out even at high $R_c$.

``` julia
Rc_range = 1.01:0.01:4.0

ep_poisson = [epidemic_probability(PoissonOffspring(Rc)) for Rc in Rc_range]
ep_nb = [epidemic_probability(NegBinomialOffspring(Rc, 0.16)) for Rc in Rc_range]

plot(Rc_range, ep_poisson, label="Poisson", lw=2,
     xlabel="Reproduction number Rc", ylabel="Epidemic probability",
     title="Probability of epidemic from one introduction",
     legend=:bottomright, ylim=(0, 1))
plot!(Rc_range, ep_nb, label="Negative Binomial (κ=0.16)", lw=2, ls=:dash)
```

![](09_ethical_interventions_files/figure-commonmark/cell-4-output-1.svg)

With SARS-like superspreading ($\kappa = 0.16$), even at $R_c = 3$, the
epidemic probability per introduction is only ~24%, compared to ~94% for
the Poisson case. This has profound implications for quarantine
effectiveness.

## Attack Rate and Final Reproduction Number

The **attack rate** $A(R_c)$ is the fraction of the population
ultimately infected, obtained as $A = 1 - \beta$ where $\beta$ solves
$\beta = e^{-R_c(1-\beta)}$. The **final reproduction number**
$R_\infty = R_c(1 - A) = R_c\beta$ measures residual transmissibility
after herd immunity takes effect — it is always $\leq 1$ for $R_c > 1$.

``` julia
Rc_full = 0.1:0.01:4.0

ar = [attack_rate(Rc) for Rc in Rc_full]
Rinf = [final_reproduction_number(Rc) for Rc in Rc_full]

p1 = plot(Rc_full, ar, lw=2, label="Attack rate A(Rc)",
          xlabel="Rc", ylabel="Fraction", legend=:topleft)
p2 = plot(Rc_full, Rinf, lw=2, label="R∞ = Rc(1-A)",
          xlabel="Rc", ylabel="Final R∞", color=:red)
hline!(p2, [1.0], ls=:dash, color=:gray, label="R∞ = 1")
plot(p1, p2, layout=(1,2), size=(800, 350), title=["Attack Rate" "Final Reproduction Number"])
```

![](09_ethical_interventions_files/figure-commonmark/cell-5-output-1.svg)

## Averted Infections by Isolation: F(Rc)

A key quantity is $F(R_c)$: the expected number of downstream infections
averted when a single infected person isolates. Using the branching
process:

$$F(R_c) = \frac{R_\infty}{1 - R_\infty} \quad (R_c > 1), \qquad F(R_c) = \frac{R_c}{1 - R_c} \quad (R_c < 1)$$

This diverges at $R_c = 1$ (critical point), where one isolation can
avert an arbitrarily long chain.

``` julia
Rc_low = 0.1:0.01:0.99
Rc_high = 1.01:0.01:4.0

F_low = [averted_by_isolation(Rc) for Rc in Rc_low]
F_high = [averted_by_isolation(Rc) for Rc in Rc_high]

plot(Rc_low, F_low, lw=2, label="Rc < 1", color=:blue,
     xlabel="Reproduction number Rc",
     ylabel="Expected infections averted F(Rc)",
     title="Averted infections by one person isolating",
     yscale=:log10, ylim=(0.05, 200), legend=:topright)
plot!(Rc_high, F_high, lw=2, label="Rc > 1", color=:red)
hline!([1.0], ls=:dash, color=:gray, label="F = 1")
```

![](09_ethical_interventions_files/figure-commonmark/cell-6-output-1.svg)

For $R_c > 1$, $F(R_c)$ *decreases* as $R_c$ increases — at very high
transmissibility, herd immunity saturates and any single isolation has a
smaller marginal effect.

## Averted Infections by Vaccination

Vaccination differs from isolation because the vaccinated individual
also avoids their own infection. The expected averted infections per
vaccinee is:

$$E_{\text{vax}}(R_c) = A(R_c) \cdot [1 + F(R_c)]$$

A remarkable result from the paper: as $R_c \to 1^+$,
$E_{\text{vax}} \to 2$ — each vaccination averts exactly 2 infections
(the individual’s own, plus one downstream). For large $R_c$, the
benefit approaches $1$ (just one’s own infection).

``` julia
Rc_vax = 1.01:0.01:4.0

averted_vax = [averted_by_vaccination(Rc).total for Rc in Rc_vax]
ar_vax = [attack_rate(Rc) for Rc in Rc_vax]

plot(Rc_vax, averted_vax, lw=2, label="Total averted (direct + indirect)",
     xlabel="Reproduction number Rc", ylabel="Expected infections averted",
     title="Benefit of vaccination", legend=:right, ylim=(0, 2.5))
plot!(Rc_vax, ar_vax, lw=2, ls=:dash, label="Direct benefit (own infection probability)")
hline!([2.0], ls=:dot, color=:gray, label="Limit at Rc → 1⁺")
hline!([1.0], ls=:dot, color=:lightgray, label="")
```

![](09_ethical_interventions_files/figure-commonmark/cell-7-output-1.svg)

The gap between the total and direct curves (shaded yellow in the paper)
represents the *indirect benefit* — the positive externality that
self-interested agents ignore.

## Distribution of Averted Infections

The number of infections averted by a single vaccination is not fixed —
it follows a distribution derived from the total progeny of the
branching process. Using probability generating function (PGF) recursion
with Fourier inversion, we can compute this distribution exactly.

``` julia
# Poisson, Rc = 2.0
dist_p = averted_distribution(PoissonOffspring(2.0); maxsize=30, M=512)

# Negative Binomial, Rc = 2.0, κ = 0.16
dist_nb = averted_distribution(NegBinomialOffspring(2.0, 0.16); maxsize=30, M=512)

bar(0:29, dist_p, alpha=0.6, label="Poisson (Rc=2.0)",
    xlabel="Number of infections averted", ylabel="Probability",
    title="Distribution of infections averted by vaccination")
bar!(0:29, dist_nb, alpha=0.6, label="NB (Rc=2.0, κ=0.16)")
```

![](09_ethical_interventions_files/figure-commonmark/cell-8-output-1.svg)

With superspreading, most vaccinations avert 0 infections (the person
wouldn’t have caused an epidemic anyway), but the tail is heavier — rare
events where vaccination prevents a large outbreak.

## Quarantine Benefit with Multiple Introductions

Quarantine prevents an individual from entering the population. Its
benefit depends on how many other introductions ($M$) occur and how many
are quarantined ($L$). The benefit comes through reducing the
probability of a community epidemic:

$$P(\text{epidemic} \mid M, L) = 1 - (1 - p_{\text{ep}})^{M - L}$$

``` julia
M_vals = [1, 5, 10, 50]
L_range = 0:1:49

p1 = plot(title="Quarantine reduces epidemic probability (Poisson, Rc=2.0)",
          xlabel="Number quarantined (L)", ylabel="Epidemic probability",
          legend=:topright, ylim=(0, 1.05))

for M in M_vals
    d = PoissonOffspring(2.0)
    probs = [quarantine_benefit(d, M, L).with_quarantine for L in 0:min(M-1, 49)]
    plot!(p1, 0:length(probs)-1, probs, lw=2, label="M=$M introductions", marker=:circle, ms=2)
end

p2 = plot(title="Quarantine synergy: per-quarantine benefit",
          xlabel="Number quarantined (L)", ylabel="Marginal epidemic prob reduction",
          legend=:topright)

for M in [5, 10, 20]
    d = PoissonOffspring(2.0)
    probs = [quarantine_benefit(d, M, L).with_quarantine for L in 0:M-1]
    marginals = [-diff(probs); NaN]
    plot!(p2, 0:M-1, marginals[1:M], lw=2, label="M=$M", marker=:circle, ms=2)
end

plot(p1, p2, layout=(1,2), size=(900, 400))
```

![](09_ethical_interventions_files/figure-commonmark/cell-9-output-1.svg)

A key insight: quarantine exhibits *increasing* marginal returns when
the number of introductions is small relative to $M$, because each
quarantined case multiplicatively reduces epidemic risk.

## Communal Isolation: Heatmap Analysis

When a fraction $c$ of infected individuals isolate, the effective
reproduction number drops to $R_c(1-c)$. We can decompose the benefit
per isolator and the marginal benefit of one additional isolator.

``` julia
R0_range = 1.05:0.05:4.0
c_range = 0.05:0.05:0.95

# Per-isolator benefit
per_isolator_grid = zeros(length(c_range), length(R0_range))
marginal_grid = zeros(length(c_range), length(R0_range))

for (j, R0) in enumerate(R0_range)
    for (i, c) in enumerate(c_range)
        ib = isolation_benefit(R0, c)
        per_isolator_grid[i, j] = ib.per_isolator
        marginal_grid[i, j] = ib.marginal
    end
end

p1 = heatmap(collect(R0_range), collect(c_range), log10.(clamp.(per_isolator_grid, 0.001, 1000)),
             xlabel="Starting Rc", ylabel="Fraction isolating (c)",
             title="Infections averted per isolator (log₁₀)",
             colorbar_title="log₁₀", clims=(-3, 3), color=:viridis)

p2 = heatmap(collect(R0_range), collect(c_range), log10.(clamp.(marginal_grid, 0.1, 1000)),
             xlabel="Starting Rc", ylabel="Fraction isolating (c)",
             title="Marginal benefit of one more isolating (log₁₀)",
             colorbar_title="log₁₀", clims=(-1, 3), color=:viridis)

plot(p1, p2, layout=(1,2), size=(1000, 400))
```

![](09_ethical_interventions_files/figure-commonmark/cell-10-output-1.svg)

The marginal benefit is highest near the critical threshold
($R_c(1-c) \approx 1$) — the diagonal band in the right panel. Below
this threshold, isolation brings the epidemic under control and each
additional isolator has enormous impact.

## Communal Vaccination: Direct vs Indirect Benefit

Vaccination provides both a **direct benefit** (the vaccinee avoids
infection) and an **indirect benefit** (reduced transmission protects
others). We can decompose these:

``` julia
v_range = 0.05:0.05:0.8

# At Rc = 2.5
Rc_val = 2.5
vb_data = [vaccination_benefit(Rc_val, v) for v in v_range]

direct = [vb.unvax_attack_rate for vb in vb_data]  # prob vaccinee would have been infected
indirect = [vb.per_vaccinee - vb.unvax_attack_rate for vb in vb_data]
total = [vb.per_vaccinee for vb in vb_data]
marginal = [vb.marginal_total for vb in vb_data]

p1 = plot(collect(v_range), total, lw=2, label="Total per vaccinee",
          xlabel="Fraction vaccinated (v)", ylabel="Infections averted",
          title="Vaccination benefit decomposition (Rc=$Rc_val)", legend=:topright)
plot!(collect(v_range), direct, lw=2, ls=:dash, label="Direct (own protection)")
plot!(collect(v_range), indirect, lw=2, ls=:dot, label="Indirect (externality)")

p2 = plot(collect(v_range), marginal, lw=2, label="Marginal total benefit",
          xlabel="Fraction vaccinated (v)", ylabel="Marginal benefit",
          title="Marginal vaccination benefit (Rc=$Rc_val)", legend=:topright, color=:red)
marginal_direct = [vb.marginal_direct for vb in vb_data]
marginal_indirect = [vb.marginal_indirect for vb in vb_data]
plot!(collect(v_range), marginal_direct, lw=2, ls=:dash, label="Marginal direct", color=:blue)
plot!(collect(v_range), marginal_indirect, lw=2, ls=:dot, label="Marginal indirect", color=:green)

plot(p1, p2, layout=(1,2), size=(1000, 400))
```

![](09_ethical_interventions_files/figure-commonmark/cell-11-output-1.svg)

The indirect benefit peaks at intermediate vaccination levels — this is
where the positive externality is strongest, and where the gap between
Nash and Social Optimum compliance is largest.

## Compliance Games: Nash vs Social Optimum

We now frame compliance decisions as a game. Each agent decides whether
to comply (at personal cost $c_{\text{cost}}$), trading off private cost
against infection risk reduction.

### Vaccination Game

``` julia
Rc_game = 1.5:0.1:4.0
cost = 0.3  # compliance cost relative to infection

nash_v = Float64[]
social_v = Float64[]
poa_v = Float64[]

for Rc in Rc_game
    game = ComplianceGame(Vaccination(), Rc; compliance_cost=cost)
    nv = nash_compliance(game)
    sv = social_compliance(game)
    push!(nash_v, nv)
    push!(social_v, sv)
    w = compliance_welfare(game)
    push!(poa_v, w.price_of_anarchy)
end

p1 = plot(collect(Rc_game), nash_v, lw=2, label="Nash (self-interested)",
          xlabel="Reproduction number Rc", ylabel="Compliance fraction",
          title="Vaccination compliance game (cost=$cost)", legend=:bottomright)
plot!(collect(Rc_game), social_v, lw=2, ls=:dash, label="Social optimum")

p2 = plot(collect(Rc_game), poa_v, lw=2, label="Price of Anarchy",
          xlabel="Reproduction number Rc", ylabel="PoA (Nash cost / SO cost)",
          title="Welfare loss from self-interest", color=:red, legend=:topright)

plot(p1, p2, layout=(1,2), size=(900, 400))
```

![](09_ethical_interventions_files/figure-commonmark/cell-12-output-1.svg)

The Nash equilibrium consistently under-vaccinates relative to the
social optimum. The Price of Anarchy measures the welfare cost of this
free-riding and is largest at moderate $R_c$ values.

### Isolation Game

For isolation, there is a striking result: the individual (private)
benefit of isolation is zero — an already-infected person gains nothing
from isolating (their own infection is already determined). Therefore:

``` julia
game_iso = ComplianceGame(Isolation(), 2.5; compliance_cost=0.1)
println("Nash isolation compliance: ", nash_compliance(game_iso))
println("Social isolation compliance: ", social_compliance(game_iso))
```

    Nash isolation compliance: 0.0
    Social isolation compliance: 0.6

The Nash equilibrium is zero compliance (no rational agent would
isolate), while the social optimum may be positive. This perfectly
illustrates the *tragedy of the commons*: isolation is a pure public
good with no private return, so voluntary compliance fails completely.

### Comparing Interventions

``` julia
Rc_comp = 2.5
costs = 0.01:0.05:0.96

# Vaccination
vax_nash = [nash_compliance(ComplianceGame(Vaccination(), Rc_comp; compliance_cost=c)) for c in costs]
vax_social = [social_compliance(ComplianceGame(Vaccination(), Rc_comp; compliance_cost=c)) for c in costs]

# Isolation
iso_social = [social_compliance(ComplianceGame(Isolation(), Rc_comp; compliance_cost=c)) for c in costs]

plot(collect(costs), vax_nash, lw=2, label="Vaccination (Nash)", color=:blue,
     xlabel="Compliance cost", ylabel="Optimal compliance fraction",
     title="Compliance vs cost (Rc=$Rc_comp)", legend=:topright)
plot!(collect(costs), vax_social, lw=2, ls=:dash, label="Vaccination (Social)", color=:blue)
plot!(collect(costs), iso_social, lw=2, ls=:dash, label="Isolation (Social)", color=:red)
hline!([0.0], ls=:dot, color=:gray, label="Isolation (Nash) = 0 always")
```

![](09_ethical_interventions_files/figure-commonmark/cell-14-output-1.svg)

## Summary

This vignette demonstrated the `EthicalEpidemics` framework in
`AlgebraicGames.jl`, which:

1.  **Quantifies individual and collective benefits** of quarantine,
    isolation, and vaccination using branching process theory.
2.  **Decomposes benefits** into direct (private) and indirect
    (externality) components.
3.  **Frames compliance as a game**, computing Nash equilibria and
    social optima.
4.  **Measures the Price of Anarchy** — the welfare cost of
    decentralised, self-interested decisions.

Key findings (following Roberts et al. 2023):

- Vaccination always averts $\geq 1$ infection for $R_c > 1$
  (approaching 2 as $R_c \to 1^+$).
- Isolation is a *pure public good* — the private benefit is zero, so
  voluntary compliance is zero at Nash equilibrium.
- The indirect benefit of vaccination peaks at intermediate coverage
  levels, making the free-riding problem most severe there.
- Quarantine exhibits increasing marginal returns when introductions are
  few.

### References

Roberts, D., Jamrozik, E., Heriot, G. S., Selgelid, M. J., & Miller, J.
C. (2023). Quantifying the impact of individual and collective
compliance with infection control measures for ethical public health
policy. *Science Advances*, 9(18), eabn7153.
[Link](https://www.science.org/doi/10.1126/sciadv.abn7153)
