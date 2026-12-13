# AlgebraicGames.jl

Compositional game theory, open game nets, policy institutions, and epidemiological mean-field game solvers for the [`ecorecipes`](https://ecorecipes.github.io) Julia 1.13 ecosystem.

## Features

- **Parametric Lenses (`Lens{F}`)**: Bidirectional transformations with symmetric monoidal structure (`⋅`, `⊗`, `𝟙`, `braid`, associator, unitors)
- **Open Games (`OpenGame{P,E}`)**: Strategy-parameterised lenses with simultaneous/sequential composition, Nash and subgame-perfect equilibrium verification (`is_game_equilibrium`, `check_equilibrium`)
- **Open Game Nets & Double Category (`GameCospan`, `OpenGameMorphism`)**: Pushout composition (`⋄`), monoidal product (`⊠`), horizontal composition (`⊚`), typed-pullback stratification (`stratify_game_net`), local rewiring (`relabel`, `retarget_control`, `sir_to_seir`), and Catlab ACSet schemas (`GameNetACSet`)
- **Profunctor Coends & Coarse-Graining**: Multi-group / graphon coupling (`ProfunctorCoupling`, `coend`, `graphon_coend`) with measure-weighted coarsening and quantitative L1 defect bounds (`coarse_grain`, `coarsening_defect`)
- **Policy Institutions (`Institution{F} <: EcologicalInterfaces.AbstractEcologicalAction`)**: Composable interventions (`vaccination_subsidy`, `distancing_guideline`, `information_campaign`) composed with `⋅` and compatible with `EcologicalInterfaces.apply_action`
- **Mean-Field Game Solvers**: Forward-backward ODE solvers for Nash, Social Optimum, and Stackelberg equilibria, strategic vaccination/socialisation MFG (Liu & Dayanıklı 2026), ethical compliance games, and optional Lux/Enzyme FBSDE particle solvers
- **Ecosystem Bridges (`ext/`)**: Zero-export-clash integration with `SocioEcologicalGames.jl`, `WildlifeEpidemiology.jl`, `EcologicalMonitoring.jl`, `CategoricalInfluenceDiagrams.jl`, `CategoricalDecisionAnalysis.jl`, `ResilienceCore.jl`, and `CategoricalEcology.jl`
- **Formal Lean 4.30 Proofs & SA-PASS Semantic Alignment (`proofs/`)**: Machine-checked theorems with 100% axiom auditing and ShadowBench SA-PASS bidirectional semantic-alignment suites

## Quick Start

```julia
using AlgebraicGames

# Build an SIR game from the ACSet schema
game = NashNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0)

# Solve the Nash mean-field equilibrium
prob = acset_to_mfg_problem(game, Dict(:S => 0.99, :I => 0.01, :R => 0.0);
                            T=100.0, Δt=0.1, type=:nash, player=:individual)
sol = solve_nash_mfg(prob)

# Compose a leader-follower Stackelberg game net
stack = StackelbergNPIGameNet(β=0.5, γ=0.25, c_I=1.0, c_u=2.0, c_inf=5.0, c_lam=0.5)
```

## Category-Theoretic Interface

```julia
l1 ⋅ l2            # left-to-right sequential composition (Catlab.⋅)
l2 ∘ l1            # Base Julia right-to-left composition
l1 ⊗ l2            # monoidal / parallel composition (Catlab.⊗)
𝟙(Lens)            # identity lens
𝟙(OpenGame)        # identity open game
braid(Lens)        # tensor symmetry (braiding)
assoc_lens()       # associator  α : (A⊗B)⊗C → A⊗(B⊗C)
left_unitor_lens() # λ : I⊗A → A;  right_unitor_lens(): ρ : A⊗I → A
g ⋄ h              # pushout composition of GameCospans
g ⊠ h              # monoidal product of GameCospans
m1 ⊚ m2            # horizontal composition of OpenGameMorphisms
i1 ⋅ i2            # sequential composition of Institutions
```

### Categorical Constructions & MFG Bridges

| Construct | What it provides | Lean 4 module |
|-----------|------------------|---------------|
| `Lens`, `OpenGame` | Symmetric monoidal lenses, Nash & SPE checking | `Lens.lean`, `MonoidalLens.lean`, `OpenGame.lean`, `SequentialGame.lean` |
| `GameCospan` (`⋄`, `⊠`) | Disjoint-union pushout cospan composition & conservation | `OpenGameCospan.lean` |
| `OpenGameMorphism` (`⊚`) | Double category of lens-decorated open game morphisms | `MixedGames.lean` |
| `stratify_game_net` | Typed-pullback stratification of game nets | `Stratification.lean` |
| `ProfunctorCoupling`, `coarse_grain`, `coarsening_defect` | Finite & graphon coend coupling + L1 coarsening error bound | `Coend.lean`, `CoarseGrain.lean` |
| `contraction_certificate`, `picard`, `mean_field_trace` | Banach fixed-point existence, uniqueness, a-posteriori error | `FixedPoint.lean` |
| `externality_decomposition` | Individual costate vs planner costate externality gap & PoA | `Externality.lean`, `WelfareOrdering.lean`, `SIRDynamics.lean` |
| `Institution` (`vaccination_subsidy`, `⋅`, `apply_action`) | Composable policy endomorphisms & threshold monotonicity | `Institutions.lean` |
| `sir_to_seir`, `retarget_control`, `relabel` | Local rewiring preserving stoichiometric mass balance | `Rewiring.lean` |
| `reporting_channel`, `report_observation`, `update_game_belief` | Composable observation lenses & convex belief updates | `Observation.lean` |
| Cooperative, Mechanism & Social Choice theory | Convex games, Shapley core, VCG DSIC, Schulze ultrametric | `CooperativeGames.lean`, `MechanismDesign.lean`, `SocialChoice.lean` |

### Ecosystem Weak-Dependency Extensions (`ext/`)

| Extension | Companion package(s) | Capabilities |
|-----------|----------------------|--------------|
| `AlgebraicGamesSocioEcologicalGamesExt` | `SocioEcologicalGames.jl` | `to_open_game`, unified `is_nash_equilibrium(::OpenGame, ...)`, `ostrom_cpr_game_net`, `fishery_mfg` |
| `AlgebraicGamesWildlifeEpidemiologyExt` | `WildlifeEpidemiology.jl` | `wildlife_disease_game_net` (`:SIR`/`:SEIR`/`:SIRS`), `wildlife_vaccination_mfg` |
| `AlgebraicGamesEcologicalMonitoringExt` | `EcologicalMonitoring.jl` | `observation_lens`, `monitoring_game` |
| `AlgebraicGamesCIDExt` | `CategoricalInfluenceDiagrams.jl` | `to_open_influence_diagram`, `solve_via_cid` |
| `AlgebraicGamesCDAExt` | `CategoricalDecisionAnalysis.jl` | `equilibrium_payoff_table`, `game_decision_pipeline` |
| `AlgebraicGamesResilienceCoreExt` | `ResilienceCore.jl` | `game_coarsening_bound` / `coarsening_bound(::ProfunctorCoupling, blocks)`, `game_derivation_ledger` |
| `AlgebraicGamesCategoricalEcologyExt` | `CategoricalEcology.jl` | `to_open_ecological_system(::GameCospan / ::CostGameNet)` → `OpenStockFlowCospan` |
| `AlgebraicGamesFBSDEExt` | `Lux.jl`, `Enzyme.jl`, `Optimisers.jl`, `Random.jl` | Stochastic particle FBSDE solver for SIR and SEIRD Stackelberg MFGs |

## Formal Verification & ShadowBench SA-PASS (`proofs/`)

All Lean 4 proofs target Lean `v4.30.0` with `set_option autoImplicit false`, targeted Mathlib imports, zero `sorry`/`admit`/`axiom`/`native_decide`, 100% theorem coverage in `Audit.lean` (verifying only `[propext, Classical.choice, Quot.sound]`), and a full ShadowBench SA-PASS semantic-alignment suite (`Shadows/*.lean`):

```bash
cd proofs
make build    # compile all Lean modules with --wfail
make audit    # check 100% theorem coverage & standard axiom allowlist
make shadows  # verify ShadowBench SA-PASS forward/backward/anchor equivalence
```

## Strategic Vaccination & Socialisation MFG (Liu, Dayanıklı et al.)

A single FBODE solver covers two matched models where agents jointly choose a socialisation level and a vaccination rate:

- [arXiv:2604.22946](https://arxiv.org/abs/2604.22946): linear vaccination cost ⇒ at-most-one-jump bang-bang vaccination, absorbing `R`.
- [arXiv:2512.23188](https://arxiv.org/abs/2512.23188): quadratic vaccination cost ⇒ smooth interior vaccination, waning immunity `R → S`, and authority follower vs indifferent behavioural types.

```julia
model = strategic_vaccination_datainformed()
sol   = solve_strategic_vaccination(model; T=80.0, Δt=0.016)
sv_count_jumps(sol, 1)   # == 1 (bang-bang stopping time)
sv_jump_time(sol, 1)

incorp = strategic_vaccination_incorp()
isol   = solve_strategic_vaccination(incorp; T=100.0, Δt=100/9999)
gg     = strategic_vaccination_graphon(incorp)
```

## Vignettes

Eleven executed Quarto tutorials live under `vignettes/` and are published under `Tutorials` in the documentation (`docs/src/tutorials/`):

| # | Vignette | Topics |
|---|----------|--------|
| 01 | [Lenses: Bidirectional Computation Primitives](vignettes/01_lenses/01_lenses.md) | Parametric lenses (`Lens`), sequential/parallel composition (`⋅`, `⊗`), and lens laws |
| 02 | [Classic Games and Composition](vignettes/02_classic_games/02_classic_games.md) | Open games, Nash & subgame-perfect equilibria, simultaneous and sequential composition |
| 03 | [Game Nets: Schema-Based Game Construction](vignettes/03_game_nets/03_game_nets.md) | Catlab ACSet game schemas (`GameNetACSet`), cospan composition, and automatic ODE/costate generation |
| 04 | [Epidemic Games: Nash, Social Optimum, and Stackelberg](vignettes/04_epidemic_games/04_epidemic_games.md) | SIR NPI mean-field games, Price of Anarchy, and leader–follower Stackelberg regulation |
| 05 | [Optimal Control with JuMP: Lockdown, Vaccination, Flattening](vignettes/05_optimal_control/05_optimal_control.md) | Direct NLP transcription with JuMP/Ipopt for epidemic lockdown and vaccination control |
| 06 | [Validation: Forward-Backward Sweep vs JuMP for Nash and Social Optimum](vignettes/06_validation/06_validation.md) | Cross-validation of schema-generated indirect FB-sweep solvers against direct JuMP/Ipopt benchmarks |
| 07 | [Vaccination Games: Nash, Social Optimum, and Finite-N](vignettes/07_vaccination_games/07_vaccination_games.md) | Bang-bang SIR vaccination MFGs, Price of Anarchy, and finite-$N$ dynamic-programming convergence |
| 08 | [Stochastic FBSDE Stackelberg Solver for Epidemic Games](vignettes/08_fbsde_stackelberg/08_fbsde_stackelberg.md) | Neural particle FBSDE solver (`Lux.jl`/`Enzyme.jl`) for stochastic SIR and SEIRD Stackelberg MFGs |
| 09 | [Ethical Interventions: Quantifying Compliance Benefits](vignettes/09_ethical_interventions/09_ethical_interventions.md) | Branching-process quarantine, isolation, and vaccination externalities (Roberts et al. 2023) |
| 10 | [SIR Dynamics and Ethical Interventions](vignettes/10_sir_ethical/10_sir_ethical.md) | Coupling SIR epidemic trajectories with compliance-game welfare and intervention timing |
| 11 | [A Compositional Pipeline for Strategic Epidemic Modelling](vignettes/11_compositional_pipeline/11_compositional_pipeline.md) | End-to-end pipeline: profunctor coends, coarse-graining, stratification, institutions, partial observation, and Banach certificates |

## References

- Ghani, Hedges, Winschel & Zahn (2018), *Compositional Game Theory*
- Aurell, Carmona, Dayanıklı & Laurière (2022), *Optimal incentives to mitigate epidemics*
- Liu & Dayanıklı (2026), *Modeling Epidemic Spread with Strategic Vaccination and Socialization* ([arXiv:2604.22946](https://arxiv.org/abs/2604.22946))
- Libkind et al. (2022), *An Algebraic Framework for Structured Epidemic Modeling*
- ShadowBench (2026), *SA-PASS: Semantic Alignment Verification for Formal Proofs* ([arXiv:2608.29270v1](https://arxiv.org/html/2608.29270v1))

## Licence

MIT
