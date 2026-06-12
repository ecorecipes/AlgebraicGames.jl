# AlgebraicGames.jl

A compositional game theory framework for Julia, combining category theory (lenses, open games) with epidemiological mean field games.

## Features

- **Lenses**: Bidirectional transformations with sequential and parallel composition
- **Open Games**: Strategy-parameterized lenses with Nash equilibrium checking
- **Game Nets (ACSets)**: Transparent, inspectable game schemas using [Catlab.jl](https://github.com/AlgebraicJulia/Catlab.jl), following the [AlgebraicPetri.jl](https://github.com/AlgebraicJulia/AlgebraicPetri.jl) pattern
- **Mean Field Games**: Forward-backward ODE solvers for Nash, Social Optimum, and Stackelberg equilibria
- **Formal Proofs**: Lean 4 verification of categorical and game-theoretic properties

## Quick Start

```julia
using AlgebraicGames

# Build an SIR game from the schema
game = NashNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0)

# Inspect
show(stdout, MIME"text/plain"(), game)

# Solve Nash equilibrium
prob = acset_to_mfg_problem(game, Dict(:S=>0.99, :I=>0.01, :R=>0.0);
                            T=100.0, Δt=0.1, type=:nash, player=:individual)
sol = solve_nash_mfg(prob)

# Compose: add a leader → Stackelberg
stack = StackelbergNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0, c_inf=5.0, c_lam=0.5)
```

## Category-Theoretic Interface

The executable layers expose standard categorical operators:

```julia
l1 ⋅ l2            # left-to-right sequential composition
l2 ∘ l1            # Base Julia right-to-left composition
l1 ⊗ l2            # monoidal / parallel composition
𝟙(Lens)            # identity lens
𝟙(OpenGame)        # identity open game
braid(Lens)        # tensor symmetry (braiding)
assoc_lens()       # associator  α : (A⊗B)⊗C → A⊗(B⊗C)
left_unitor_lens() # λ : I⊗A → A      right_unitor_lens(): ρ : A⊗I → A
```

**Symmetric monoidal structure (verified).** The lens layer is a symmetric
monoidal category: the associator and both unitors are exhibited as isomorphisms,
and the triangle, pentagon, hexagon and braiding-naturality laws hold. These are
proved in Lean (`proofs/.../MonoidalLens.lean`) *and* checked at runtime on the
executable lenses (`test/category_laws_tests.jl`).

**Mean-field feedback.** `mean_field_trace(br, m0)` is the population fixed-point
combinator `BR(m*) = m*`. It is a damped Picard/Banach fixed point and is
deliberately **not** labelled a categorical trace — it does not satisfy the trace
axioms (yanking, superposing, dinaturality) and is kept distinct from the genuine
monoidal structure above.

**Schema → executable functor.** `to_open_game(cg::CostGameNet)` maps a schema
game-form to an executable `OpenGame` (one decision node per schema decision). It
is a faithful functor on the *decision skeleton* (preserves identities and
decision arity); it is **not** yet a strong monoidal functor into `MFGProblem`
(see the note below).

For schema-level game nets, `⋅` and `⊗` are still thin aliases for
`compose_games_sequential` and `compose_games_parallel`. These preserve the
name-merging semantics, so the schema→executable square commutes only *up to that
renaming*; they are not yet a substitute for a pushout-based Catlab composition
over a fully open game boundary.

### Note: tooling needed for a mixed ACSet/open-game category

`OpenACSetTypes(GameNetUntyped, :S)` supports AlgebraicPetri-style stratification
by gluing shared state variables. A category that genuinely combines ACSets with
open games needs more structure:

1. A boundary schema exposing not only states, but also observations, decisions,
   actions, control links, payoff/costate ports, and continuation wires.
2. A double-category or decorated-cospan/equipment formulation where horizontal
   morphisms are open game ACSets, vertical morphisms are boundary maps, and
   2-cells are ACSet homomorphisms preserving game data.
3. Pushout-based composition over the chosen boundary schema, replacing ad hoc
   name-mangling with law-tested associativity and unit isomorphisms.
4. Lax/strong monoidal functors from schema morphisms to executable `OpenGame`,
   `Lens`, and `MFGProblem` targets, with functoriality tests.
5. A separate fixed-point algebra for mean-field feedback; this should not be
   advertised as a categorical trace unless the trace axioms are satisfied.

### Categorical constructions (composition · stratification · coupling)

All five items of the note above are now load-bearing rather than aspirational
(item 5 — mean-field feedback as a Banach fixed point, *not* a categorical trace —
is `mean_field_trace` / `FixedPoint.jl`). Each construction has a Julia
implementation **and** a Lean formalization of the universal property / algebra it
relies on (`proofs/.../OpenGameCospan.lean`, `Stratification.lean`, `Coend.lean`,
`MixedGames.lean`; `test/categorical_constructions_tests.jl`, `mixed_games_tests.jl`).

```julia
# 1. Composition by PUSHOUT — open game nets as a category of structured cospans.
g = open_game_net(region(:a, …); left=[:a_S], right=[:a_S])
h = open_game_net(region(:b, …); left=[:b_S], right=[:b_S])
g ⋄ h            # glue b_S to a_S by pushout (not name-mangling)
g ⊠ h            # monoidal product
#   Lean: pushout universal property (existence + uniqueness), unit iso,
#   conservation composes.  Julia: associativity & unitality up to iso.

# 2. STRATIFICATION by typed pullback — derive heterogeneity, don't hardcode it.
strat = strategic_vaccination_stratified(model)   # 6-group model AS SIR ×_type demographics
pullback_states(typed_G, typed_A)                 # fibered product {(c,a) : τ(c)=τ(a)}
#   Lean: pullback universal property, identity-leg iso, stratified conservation.

# 3. COUPLING as a profunctor COEND — the graphon as a weighted colimit.
mean_field_coend(gg, P)                            # Zᵏ = ∫ˡ w(k,l)·F(l)·m(l) == graphon_pressure
graphon_coend(kernel, feature, x)                  # the continuum (K→∞) graphon limit
#   Lean: coend bilinearity / additivity / positivity / monotonicity,
#   and the midpoint quadrature is exact for affine integrands (graphon-limit consistency).

# 4. MIXED ACSet/open-game category — boundary with forward AND backward ports.
B_in  = GameBoundary(forward=Symbol[],   backward=[:reg_cost])      # note item 1
B_mid = GameBoundary(forward=[:λ],       backward=[:social_value])  # forward state + payoff/costate wire
leader, follower = stackelberg_morphisms()                          # leader ⊚ follower wires λ forward, value backward
stack = hcompose(leader, follower)                                  # note items 2,3
semantics(stack)                                                    # the executable Lens — note item 4
#   Lean: the semantics functor preserves identity & composition (functorial),
#   horizontal composition is associative/unital, and the double-category
#   interchange law holds (all from the lens category + interchange laws).
```

These realize the note's five items: pushout composition (3), typed-pullback
stratification (2, à la AlgebraicPetri), the mean-field coupling as a coend (the
finite and continuum graphon couplings being the same construction), a **boundary
schema with forward *and* backward/payoff ports** (1) carried by `OpenGameMorphism`,
a **double category** of lens-decorated cospans with the interchange law (2), and a
**functor to the executable layer** (`semantics`, functorial) (4); item 5 (the
fixed-point feedback) is `mean_field_trace`/`FixedPoint.jl`, honestly *not* a trace.

### Compositional-game-theory × MFG bridges

Six further bridges from the open-games / MFG-epidemics literature, each with a
Julia implementation and a Lean proof of the law it relies on (`proofs/.../{FixedPoint,
Externality,CoarseGrain,Institutions,Rewiring,Observation}.lean`):

| Construct | What it adds | Lean |
|-----------|--------------|------|
| `contraction_certificate` / `picard` | Banach convergence theory for the mean-field fixed point | contraction ⇒ unique FP, geometric Picard steps |
| `externality_decomposition` | individual value `J_I` vs planner costate `λ_I` ⇒ the infection externality | decomposition identity, nonnegativity, PoA ≥ 1 |
| `coarse_grain` / `network_to_graphon` | network → graphon by measure-weighted block average (Kan extension) | block average of a constant is the constant |
| `vaccination_subsidy ⊕ …` (`Institution`) | composable public-health policy levers around an inner MFG | composition associative/unital; subsidy reduces cost |
| `sir_to_seir` / `retarget_control` / `relabel` | local rewiring of epidemic game-nets (no re-derivation) | rewiring preserves per-transition mass balance |
| `reporting_channel` / `observed_mfg` | partially-observed MFG: true → reported → belief, as lenses | channels compose; belief update is convex |

## Vignettes

| # | Title | Topics |
|---|-------|--------|
| 01 | Lenses | Bidirectional computation, composition laws |
| 02 | Classic Games | Open-game primitives, PD, coordination, trust game, simultaneous/sequential composition |
| 03 | Game Nets | ACSet schema, inspection, shared controls, modifiers, composition, code generation |
| 04 | Epidemic Games | Nash, SO, Stackelberg from one schema, calibrated welfare comparison |
| 05 | Optimal Control | JuMP/Ipopt lockdown, vaccination, flattening (EpiPolicies) |
| 06 | Validation | FB sweep vs JuMP for Nash/SO, plus Stackelberg MPEC benchmark |
| 07 | Vaccination Games | Nash, Social Optimum, finite-N DP, mean-field convergence, Price of Anarchy |
| 08 | FBSDE Stackelberg | Stochastic particle solver (Lux.jl + Enzyme), SIR and SEIRD, comparison with deterministic |
| 09 | Ethical Interventions | Quarantine, isolation, vaccination benefit quantification, compliance games, Price of Anarchy |
| 10 | SIR Ethical Interventions | ODE dynamics, peak prevalence, curve flattening, capacity-aware planning, SIR–branching process equivalence |

## Package Structure

```
src/
  AlgebraicGames.jl    # Main module
  Lenses.jl            # Bidirectional transformations
  OpenGames.jl         # Open games, composition, decision nodes
  Equilibria.jl        # Nash equilibrium checking
  MeanFieldGames.jl    # Forward-backward ODE solvers
  GameNets.jl          # Schema-based game representation (plain structs)
  CategoricalGames.jl  # General categorical game framework
  ACSetGames.jl        # Catlab ACSet game schema
  Examples.jl          # PD, coordination, trust game
proofs/
  AlgebraicGamesProofs/ # Lean 4 formal proofs
vignettes/
  01-06                 # Quarto vignettes (Julia engine)
```

## Strategic vaccination & socialization MFG (Liu, Dayanıklı et al.)

A single FBODE solver covers **two matched papers** — agents jointly choose a
socialization level and a vaccination rate:

- [arXiv:2604.22946](https://arxiv.org/abs/2604.22946) (theory): **linear**
  vaccination cost ⇒ at-most-one-jump **bang-bang** vaccination, absorbing R.
- [arXiv:2512.23188](https://arxiv.org/abs/2512.23188) (application): **quadratic**
  vaccination cost ⇒ smooth **interior** vaccination, **waning immunity** R→S, and
  authority *follower* vs *indifferent* behavioral types (six survey-calibrated groups).

```julia
# Lowered (executable) FBODE solver — bang-bang model
model = strategic_vaccination_datainformed()          # Table 2/3 three-income-group case
sol   = solve_strategic_vaccination(model; T=80.0, Δt=0.016)
sv_count_jumps(sol, 1)                                  # == 1  (Thm 2.5 one-jump bang-bang)
sv_jump_time(sol, 1)                                   # vaccination stop time

# Companion model — quadratic cost (smooth ν) + waning + follower/indifferent types
incorp = strategic_vaccination_incorp()                # six groups [LF,MF,HF,LI,MI,HI]
isol   = solve_strategic_vaccination(incorp; T=100.0, Δt=100/9999)

# Higher-level categorical representation + lowering (works for both)
game = strategic_vaccination_game(model; group=1)      # CostGameNet schema
to_open_game(game.net)                                 # executable open game (2 decisions)
strategic_vaccination_forward(game)                    # == solver forward dynamics

# Graphon composition: the whole multi-population model as K-fold ⊗ + wiring
gg   = strategic_vaccination_graphon(incorp)           # 6 per-group games ⊗-composed
gg.product                                             # CostGameNet over 18 states
graphon_pressure(gg, P)                                # Zᵏ = Σₗ w(k,l)·ᾱˡ(I)·pˡ(I)·mˡ
graphon_forward(gg)                                    # coupled vector field == solver
```

The multi-population model factors as the **K-fold tensor product (`⊗`) of
per-group games plus a graphon coupling**: `tensor_game_nets` builds the product
`CostGameNet` over the disjoint per-group states (its `generate_vectorfield` gives
the local within-group dynamics), and the K×K contact matrix supplies the
cross-group infection pressure `Zᵏ` — the resource-sharing wiring that plain `⊗`
does not. `graphon_forward` lowers `product + wiring` to the full coupled vector
field, which matches the monolithic solver to machine precision (both models).

Validated against the paper's analytical results (closed-form `u(I)=(c_I/γ)(1−e^{−γ(T−t)})`,
`u(R)=0`, the at-most-one-jump bang-bang structure with jump at `κ·u(S)=c_ν`,
conservation) **and quantitatively against the authors' reference solver**
([huaningliu/BangBangEpidemicMFG](https://github.com/huaningliu/BangBangEpidemicMFG)):
on the single-population experiment our solver gives jump time `t*≈63.5`, peak
`u(S)≈4.83`, peak prevalence `≈0.141` and min socialization `≈0.809`, matching the
reference (which itself reproduces the paper figures) to 3–4 significant figures —
the small residual is explicit-Euler vs. the reference's scipy RK45. The
multi-population Table 2 per-group jump times and infection peaks match likewise.
The companion model is validated the same way against
[huaningliu/incorpMFGNumerical](https://github.com/huaningliu/incorpMFGNumerical):
all six groups' infection peaks and interior vaccination rates match to 4 sig figs.
See `test/strategic_vaccination_tests.jl`.

## References

- Ghani, Hedges, Winschel & Zahn (2018), "Compositional Game Theory"
- Aurell, Carmona, Dayanıklı & Laurière (2022), "Optimal incentives to mitigate epidemics"
- Liu & Dayanıklı (2026), "Modeling Epidemic Spread with Strategic Vaccination and Socialization" ([arXiv:2604.22946](https://arxiv.org/abs/2604.22946))
- Libkind et al. (2022), "An Algebraic Framework for Structured Epidemic Modeling"

## License

MIT
