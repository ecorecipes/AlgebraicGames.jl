# A Compositional Pipeline for Strategic Epidemic Modelling
Simon Frost

## Introduction

This capstone vignette walks one model through the package’s full
compositional machinery, end to end. The point is that a strategic
epidemic mean field game is not a monolithic block of equations but an
assembly of interoperable parts that can each be built, swapped, and
reasoned about separately:

1.  **Coupling as a coend** — the contact structure is a profunctor; the
    infection pressure is a weighted colimit.
2.  **Coarse-graining** — an explicit network is coarse-grained to a
    graphon by a measure-weighted Kan extension.
3.  **Stratification** — population heterogeneity is *derived* as a
    typed pullback, not hand-coded.
4.  **Institutions** — public-health policy levers are composable
    wrappers around the inner equilibrium.
5.  **Partial observation** — agents act on reported, not true,
    prevalence.
6.  **Convergence & welfare** — a Banach certificate for the mean-field
    fixed point, and the externality that drives the Price of Anarchy.

Every step below has a Lean-verified law behind it (`proofs/`).

``` julia
using Pkg; Pkg.activate(@__DIR__)
if !isfile(joinpath(@__DIR__, "Manifest.toml"))
    Pkg.develop(path=joinpath(@__DIR__, "../.."))
    Pkg.add(["Plots"])
end
Pkg.instantiate()
```

``` julia
using AlgebraicGames
using Plots
default(linewidth=2, legend=:topright, framestyle=:box)
```

## The base model

We use the six-group, survey-calibrated model of Liu, Yang, Larsen,
Martinez & Dayanıklı (arXiv:2512.23188). The groups are three income
levels crossed with two authority-perception types
(`[LF, MF, HF, LI, MI, HI]`), coupled by a 6×6 contact matrix.

``` julia
model = strategic_vaccination_incorp()
(K = model.K, contact = round.(model.w, digits=2), masses = round.(model.m, digits=3))
```

    (K = 6, contact = [1.0 0.95 … 0.9 0.9; 0.95 1.0 … 0.95 0.9; … ; 0.9 0.95 … 1.0 0.95; 0.9 0.9 … 0.95 1.0], masses = [0.147, 0.151, 0.186, 0.175, 0.166, 0.175])

## 1. Coupling as a profunctor coend

The infection pressure
$Z^k = \sum_l w(k,l)\,\bar\alpha^l(I)\,p^l(I)\,m^l$ is the **coend** of
the contact profunctor against the per-group infected mass. We solve the
equilibrium and confirm the coend reproduces the graphon pressure
exactly.

``` julia
sol = solve_strategic_vaccination(model; T = 60.0, Δt = 0.05, damping = 0.5)
gg = strategic_vaccination_graphon(model)
P = sol.p[600]                                   # density at t ≈ 30
maximum(abs.(mean_field_coend(gg, P) .- graphon_pressure(gg, P)))   # == 0
```

    1.3877787807814457e-17

``` julia
ts = sol.ts
lbl = ["LF" "MF" "HF" "LI" "MI" "HI"]
plot([ [sol.p[t][k, 2] for t in eachindex(sol.p)] for k in 1:6 ],
     label = lbl, xlabel = "time step", ylabel = "infected fraction pᵏ(I)",
     title = "Equilibrium prevalence by group")
```

![](11_compositional_pipeline_files/figure-commonmark/cell-6-output-1.svg)

The authority-*indifferent* groups (LI, MI, HI) socialise more and reach
higher peaks — the free-rider signature of the model.

## 2. Coarse-graining the network to a graphon

The 6×6 contact matrix is a fine coupling. We **coarse-grain** it to the
three income blocks (each pooling its follower and indifferent groups)
by a measure-weighted block average — a left-Kan-extension–style
quotient. For a block-constant feature the total weighted pressure is
preserved exactly.

``` julia
income_blocks = [[1, 4], [2, 5], [3, 6]]          # low, middle, high
fine = ProfunctorCoupling(model.K, model.w, model.m)
coarse = coarse_grain(fine, income_blocks)
(coarse_contact = round.(coarse.w, digits=3), coarse_masses = round.(coarse.m, digits=3))
```

    (coarse_contact = [0.975 0.925 0.925; 0.925 0.975 0.925; 0.925 0.925 0.975], coarse_masses = [0.322, 0.316, 0.361])

``` julia
# Consistency: a block-constant feature's block-summed fine pressure equals the
# coarse pressure exactly.
feat = [2.0, 1.0, 0.5, 2.0, 1.0, 0.5]             # constant within each income block
Zf = coend(fine, feat)
Zc = coend(coarse, block_feature(feat, income_blocks, model.m))
[ sum(model.m[k] * Zf[k] for k in B) - coarse.m[b] * Zc[b]
  for (b, B) in enumerate(income_blocks) ]        # ≈ zeros
```

    3-element Vector{Float64}:
     0.0
     0.0
     0.0

## 3. Stratification as a typed pullback

The six-group dynamics are *derived* by stratifying a single
SIR-with-vaccination base over the demographic groups — a typed
pullback, not a hand-written 18-state model. It reproduces the graphon
machinery’s product net exactly.

``` julia
strat = strategic_vaccination_stratified(model)
prod = strategic_vaccination_graphon(model).product
(stratified_states = AlgebraicGames.nstates(strat),
 matches_product_net =
   sort(strat.dynamics.states) == sort(prod.dynamics.states))
```

    (stratified_states = 18, matches_product_net = true)

## 4. Policy institutions

A public-health lever is a composable institution wrapping the model. We
apply a vaccination subsidy and a stricter distancing guideline, compose
them, and read off the welfare effect by re-solving.

``` julia
policy = compose_institutions(vaccination_subsidy(rate = 0.5), distancing_guideline(level = 0.8))
governed = apply_institution(policy, model)
gsol = solve_strategic_vaccination(governed; T = 60.0, Δt = 0.05, damping = 0.5)

peak(s) = [maximum(s.p[t][k, 2] for t in eachindex(s.p)) for k in 1:6]
(base_peaks = round.(peak(sol), digits=4),
 governed_peaks = round.(peak(gsol), digits=4))
```

    (base_peaks = [0.1182, 0.0998, 0.082, 0.1283, 0.1185, 0.1084], governed_peaks = [0.0996, 0.0914, 0.0829, 0.1181, 0.1089, 0.0993])

``` julia
plot(ts, [sol.p[t][1, 2] for t in eachindex(sol.p)],
     label = "LF — no policy", xlabel = "time step", ylabel = "pᵏ(I)",
     title = "Effect of a vaccination subsidy + distancing guideline")
plot!(ts, [gsol.p[t][1, 2] for t in eachindex(gsol.p)], label = "LF — governed",
      linestyle = :dash)
```

![](11_compositional_pipeline_files/figure-commonmark/cell-11-output-1.svg)

## 5. Partial observation

Agents act on *reported* prevalence, not the true state. We wrap an
SIR-NPI Nash problem with a reporting channel that under-ascertains
infections; agents then see less disease and distance less, raising the
epidemic peak.

``` julia
prob = sir_npi_nash(T = 50.0, Δt = 0.5)
truth = solve_nash_mfg(prob; maxiter = 200, tol = 1e-6)
under = solve_nash_mfg(observed_mfg(prob, reporting_channel(ascertainment = 0.3));
                       maxiter = 200, tol = 1e-6)
peakI(s) = maximum(m[2] for m in s.m_traj)
(perfect_obs_peak = round(peakI(truth), digits=4),
 underreported_peak = round(peakI(under), digits=4))
```

    (perfect_obs_peak = 0.1503, underreported_peak = 0.1594)

## 6. Convergence and welfare

The mean-field equilibrium is a fixed point of a best-response map. A
**Banach certificate** (contraction modulus \< 1) guarantees uniqueness
and geometric convergence.

``` julia
# A scalar best-response surrogate: damped infection-pressure response.
br = m -> 0.6 * m + 0.2
cert = contraction_certificate(br, 0.0)
(modulus = round(cert.modulus, digits=3), is_contraction = cert.is_contraction)
```

    (modulus = 0.6, is_contraction = true)

Finally, the infection **externality** — the gap between the
individual’s value of avoiding infection and the planner’s marginal
social cost — drives the Price of Anarchy.

``` julia
d = externality_decomposition(β = 0.5, γ = 0.25, c_I = 1.0, c_u = 2.0,
                              T = 50.0, Δt = 0.5)
(price_of_anarchy = round(d.poa, digits=4),
 peak_externality = round(d.peak_externality, digits=3),
 externality_nonnegative = all(d.externality .>= -1e-9))
```

    (price_of_anarchy = 1.0038, peak_externality = 5.145, externality_nonnegative = true)

``` julia
plot(d.ts, d.JI_nash, label = "individual value Jᵢ (Nash)",
     xlabel = "time", ylabel = "value of an infection",
     title = "The infection externality")
plot!(d.ts, d.λI_so, label = "planner cost λᵢ (social optimum)", linestyle = :dash)
plot!(d.ts, d.externality, label = "externality λᵢ − Jᵢ", fillrange = 0, fillalpha = 0.15)
```

![](11_compositional_pipeline_files/figure-commonmark/cell-15-output-1.svg)

## Summary

A single model passed through six interoperable categorical
constructions — coupling (coend), coarse-graining (Kan extension),
stratification (pullback), institutions (endofunctors), observation
(lenses), and a fixed-point certificate — each with a machine-checked
law. Changing any one part is a local edit; the rest of the pipeline is
unchanged. That compositionality is the point.
