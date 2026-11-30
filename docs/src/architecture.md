# Architecture & `ecorecipes` Integration

`AlgebraicGames.jl` serves as the shared Catlab-backed compositional game-theory layer in
[`ecorecipes`](https://ecorecipes.github.io/), keeping core dependencies minimal
(`Catlab`, `EcologicalInterfaces`, `LinearAlgebra`, `Printf`, `Random`) and connecting to
companion packages strictly through zero-overwrite Julia weak-dependency extensions:

| Extension | Weak Dependency | Provided Capabilities |
|---|---|---|
| `AlgebraicGamesSocioEcologicalGamesExt` | `SocioEcologicalGames.jl` | `to_open_game` (`BimatrixGame`, `NormalFormGame`, `StackelbergGame`, `ConservationEnforcementGame`), `to_open_game_morphism` (`DiscreteMarkovGame`), `to_game_net` (`OstromCPRModel`), `ostrom_institution`, `fishery_mfg` (Levhari–Mirman Bellman FOC), and unified `is_nash_equilibrium(::OpenGame, ...)` dispatch |
| `AlgebraicGamesWildlifeEpidemiologyExt` | `WildlifeEpidemiology.jl` | `to_game_net`, `wildlife_vaccination_mfg` (SIR/SEIR/SIRS + environmental pathogen costates), `biosecurity_institution` |
| `AlgebraicGamesEcologicalMonitoringExt` | `EcologicalMonitoring.jl` | Functorial `observation_lens`, `surveillance_observed_mfg` |
| `AlgebraicGamesCIDExt` | `CategoricalInfluenceDiagrams.jl` | `open_game_from_influence_diagram` |
| `AlgebraicGamesCDAExt` | `CategoricalDecisionAnalysis.jl` | `equilibrium_payoff_table`, `game_decision_pipeline` |
| `AlgebraicGamesResilienceCoreExt` | `ResilienceCore.jl` | `game_coarsening_bound` / `ResilienceCore.coarsening_bound(::ProfunctorCoupling, blocks)`, `game_derivation_ledger` |
| `AlgebraicGamesCategoricalEcologyExt` | `CategoricalEcology.jl` | `to_open_ecological_system` lifting `GameCospan` / `CostGameNet` into `OpenStockFlowCospan` |
| `AlgebraicGamesFBSDEExt` | `Enzyme`, `Lux`, `Optimisers` | Stochastic neural FBSDE Stackelberg solvers |

All exports are verified clash-free against `Catlab`, `CategoricalEcology`,
`SocioEcologicalGames`, `CategoricalInfluenceDiagrams`, `CategoricalDecisionAnalysis`,
`EcologicalInterfaces`, `ResilienceCore`, and `MarkovCategories`.
