"""
    AlgebraicGames

Compositional game theory, open game nets, policy institutions, and mean-field game
solvers for the `ecorecipes` Julia ecosystem.

Games are built from parametric **lenses** (`Lens{F}`) and composed via:
- Sequential composition (`⋅`, or `∘` in Base's right-to-left order) — Stackelberg / dynamic stages
- Parallel composition (`⊗`) — simultaneous moves / multi-group interaction
- Pushout composition (`compose_cospan` / `⋄`) & decorated morphisms (`hcompose` / `⊚`)
- Fixed-point coupling (`mean_field_trace`, `picard`) — mean-field equilibrium feedback

All exports are clash-free against `Catlab`, `CategoricalEcology`, `SocioEcologicalGames`,
`CategoricalInfluenceDiagrams`, `CategoricalDecisionAnalysis`, `MarkovCategories`,
`EcologicalInterfaces`, and `ResilienceCore`.
"""
module AlgebraicGames

using LinearAlgebra
using Printf
using Random
using Catlab
using Catlab.CategoricalAlgebra
import Catlab: ⊗, ⋅, braid
using EcologicalInterfaces: EcologicalInterfaces, AbstractEcologicalAction, apply_action

include("Errors.jl")
include("Lenses.jl")
include("OpenGames.jl")
include("Equilibria.jl")
include("MeanFieldGames.jl")
include("FixedPoint.jl")
include("Externality.jl")
include("Observation.jl")
include("StrategicVaccination.jl")
include("GameNets.jl")
include("CategoricalGames.jl")
include("Rewiring.jl")
include("OpenGameComposition.jl")
include("MixedGames.jl")
include("ACSetGames.jl")
include("StrategicVaccinationGames.jl")
include("Institutions.jl")
include("Stratification.jl")
include("ProfunctorCoupling.jl")
include("CoarseGrain.jl")
include("Examples.jl")
include("EthicalEpidemics.jl")
include("Bridges.jl")

# Structured exceptions
export AlgebraicGamesError, GameInterfaceMismatchError, InvalidGameNetError,
    EquilibriumCheckError, MissingBridgeExtensionError

# Lenses
export Lens, identity_lens, pure_lens, stateful_lens, payoff_lens
export compose_seq, compose_par, braid_lens
export assoc_lens, assoc_inv_lens, left_unitor_lens, right_unitor_lens
export ⊗, ⋅, 𝟙, braid

# Open Games
export OpenGame, Context, trivial_context
export decision, continuous_decision, structural, counit, identity_game, braid_game
export compose_sequential, compose_parallel
export simultaneous_game, sequential_game

# Equilibria
export DiagnosticInfo, PureEquilibrium, check_equilibrium, is_game_equilibrium,
    enumerate_pure_equilibria, bimatrix_open_game, to_bimatrix_payoffs, print_diagnostics

# Mean Field Games
export MFGProblem, MFGSolution, StackelbergMFG
export forward_sweep, backward_sweep, compute_control
export solve_nash_mfg, solve_social_optimum, solve_stackelberg_mfg
export mean_field_trace
export contraction_modulus, contraction_certificate, picard, geometric_rate
export externality_decomposition
export reporting_channel, report_observation, update_game_belief, observed_mfg

# Strategic Vaccination & Socialization MFG (Liu & Dayanıklı 2026)
export StrategicVaccinationMFG, StrategicVaccinationSolution
export solve_strategic_vaccination, sv_jump_time, sv_count_jumps
export strategic_vaccination_datainformed, strategic_vaccination_single,
    strategic_vaccination_incorp
export Institution, apply_institution, identity_institution, compose_institutions
export vaccination_subsidy, distancing_guideline, information_campaign
export StrategicVaccinationGame, strategic_vaccination_game, strategic_vaccination_game_net
export to_strategic_vaccination_mfg, strategic_vaccination_forward
export StrategicVaccinationGraphon, strategic_vaccination_graphon, tensor_game_nets
export graphon_forward, graphon_pressure

# Typed-pullback stratification
export TypedGameNet, typed_game_net, type_of, pullback_states
export stratify_game_net, strategic_vaccination_stratified

# Mean-field coupling as a profunctor/coend & coarse-graining
export ProfunctorCoupling, coend, mean_field_coend, graphon_coend, sample_graphon
export coarse_grain, block_feature, coarsening_defect, network_to_graphon
export sir_npi_nash, sir_npi_social_optimum, sir_npi_stackelberg
export sir_vaccination_nash, sir_vaccination_social_optimum
export sir_vaccination_finite_n_best_response
export sir_vaccination_finite_n_equilibrium, sir_vaccination_finite_n_social_optimum
export sir_contact_stackelberg, seird_contact_stackelberg
export welfare_metrics, mfg_as_lens

# FBSDE Stochastic Solvers
export FBSDEEquation, SIRContactEquation, SEIRDContactEquation, FBSDESolution
export solve_fbsde_stackelberg, sir_fbsde_stackelberg, seird_fbsde_stackelberg

# Game Nets (schema-based representation)
export AbstractRateLaw, MassActionRate, HollingTypeIIRate, CustomRateLaw
export EpiGameNet, Transition, Control, CostTerm
export add_transition!, add_holling_transition!, add_player!, add_control!, add_cost!, set_initial!
export ncompartments, ntransitions, nplayers, ncontrols, ncosts
export player_controls, player_costs, transition_controls, outgoing_transitions
export generate_forward, generate_cost, generate_social_cost
export to_mfg_problem, to_stackelberg, add_leader!

# Categorical Games (general framework)
export Arena, tensor, unit_arena
export GameForm, add_game_decision!, add_payoff!, arena, game_players,
    player_decisions, player_actions
export OpenGameNet, boundary
export DynamicGameNet, DynamicTransition, ControlLink
export add_control_link!, ngame_states, game_state_index
export CostGameNet, GameCostTerm
export compose_games_sequential, compose_games_parallel
export to_open_game
export relabel, retarget_control, sir_to_seir

# Open game nets as a category of cospans (pushout composition)
export GameCospan, open_game_net, identity_cospan
export compose_cospan, tensor_cospan, ⋄, ⊠
export cospan_states, cospan_vectorfield, cospan_signature, cospan_isomorphic

# Mixed ACSet/open-game category: boundary-decorated morphisms + semantics functor
export GameBoundary, OpenGameMorphism, open_morphism, identity_morphism
export semantics, hcompose, ⊚, tensor_morphism, stackelberg_morphisms
export generate_vectorfield, generate_running_cost
export sir_game, seird_game, nash_npi_game, stackelberg_npi_game

# Re-export key Catlab functions for ACSet queries
export nparts, parts, subpart, incident, add_part!, add_parts!

# ACSet Games (Catlab-based representation)
export SchGameNet, SchLabelledGameNet, GameNetACSet, GameNetUntyped
export AbstractGameNet, OpenGameNetObACSet, OpenGameNetACSet
export GameNet, SIRGameNet, NashNPIGameNet, StackelbergNPIGameNet
export ns, nt, np, nd, ncl, nk
export snames, tnames, pnames, dnames, sname, tname, pname, dname, trate
export tinputs, toutputs, pdecisions, tcontrols, dcontrols, pcosts
export player_idx, state_idx, decision_idx, transition_idx
export acset_vectorfield, acset_running_cost
export to_epi_game_net, acset_to_mfg_problem

# Examples
export prisoners_dilemma, coordination_game, trust_game

# Ethical Epidemics (Roberts et al. 2023)
export OffspringDistribution, PoissonOffspring, NegBinomialOffspring
export pgf, mean_Rc
export attack_rate, epidemic_probability, final_reproduction_number
export averted_by_isolation, averted_by_vaccination
export Intervention, Quarantine, Isolation, Vaccination
export quarantine_benefit, isolation_benefit, vaccination_benefit
export averted_distribution
export ComplianceGame, nash_compliance, social_compliance, compliance_welfare

# Ecosystem bridge stubs (weak-dependency extensions)
export to_open_game_morphism, to_bimatrix_game, to_game_net, ostrom_institution, fishery_mfg
export wildlife_vaccination_mfg, biosecurity_institution
export observation_lens, surveillance_observed_mfg
export open_game_from_influence_diagram
export game_decision_pipeline, equilibrium_payoff_table
export game_coarsening_bound, game_derivation_ledger
export to_open_ecological_system

end
