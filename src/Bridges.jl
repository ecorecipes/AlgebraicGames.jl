#=
Bridges: zero-overwrite weak-dependency extension dispatch stubs connecting
`AlgebraicGames.jl` to the `ecorecipes` ecosystem without adding heavy hard dependencies:

- `SocioEcologicalGames` (`AlgebraicGamesSocioEcologicalGamesExt`)
- `WildlifeEpidemiology` (`AlgebraicGamesWildlifeEpidemiologyExt`)
- `EcologicalMonitoring` (`AlgebraicGamesEcologicalMonitoringExt`)
- `CategoricalInfluenceDiagrams` (`AlgebraicGamesCIDExt`)
- `CategoricalDecisionAnalysis` (`AlgebraicGamesCDAExt`)
- `ResilienceCore` (`AlgebraicGamesResilienceCoreExt`)
- `CategoricalEcology` (`AlgebraicGamesCategoricalEcologyExt`)
=#

function _require_bridge_ext(ext_name::Symbol, method::Symbol, pkg::Symbol)
    ext = Base.get_extension(AlgebraicGames, ext_name)
    ext === nothing && throw(MissingBridgeExtensionError(method, pkg))
    return ext
end

# --- SocioEcologicalGames.jl bridge stubs ---

"""
    to_open_game_morphism(game; kwargs...) -> OpenGameMorphism

Lift a `SocioEcologicalGames.DiscreteMarkovGame` (or compatible dynamic game)
into a decorated cospan [`OpenGameMorphism`](@ref) with forward state transitions and
backward discounted Bellman continuation lens. Requires `using SocioEcologicalGames`.
"""
function to_open_game_morphism(game; kwargs...)
    ext = _require_bridge_ext(
        :AlgebraicGamesSocioEcologicalGamesExt,
        :to_open_game_morphism, :SocioEcologicalGames
    )
    return ext._to_open_game_morphism_impl(game; kwargs...)
end

"""
    to_game_net(model; kwargs...) -> CostGameNet

Compile a `SocioEcologicalGames.OstromCPRModel` or `WildlifeEpidemiology.MultiHostEnvModel`
into a composable [`CostGameNet`](@ref). Requires loading the corresponding domain package.
"""
function to_game_net(model; kwargs...)
    seg_ext = Base.get_extension(AlgebraicGames, :AlgebraicGamesSocioEcologicalGamesExt)
    we_ext = Base.get_extension(AlgebraicGames, :AlgebraicGamesWildlifeEpidemiologyExt)
    if seg_ext !== nothing && seg_ext._handles_game_net(model)
        return seg_ext._to_game_net_impl(model; kwargs...)
    end
    if we_ext !== nothing && we_ext._handles_game_net(model)
        return we_ext._to_game_net_impl(model; kwargs...)
    end
    if seg_ext === nothing && we_ext === nothing
        throw(MissingBridgeExtensionError(:to_game_net, :SocioEcologicalGames))
    elseif seg_ext === nothing
        throw(MissingBridgeExtensionError(:to_game_net, :SocioEcologicalGames))
    elseif we_ext === nothing
        throw(MissingBridgeExtensionError(:to_game_net, :WildlifeEpidemiology))
    else
        throw(InvalidGameNetError("No `to_game_net` compiler registered for model of type $(typeof(model))"))
    end
end

"""
    ostrom_institution(; sanction_scale=1.0, wage_scale=1.0, effort_cap=1.0) -> Institution

Construct a composable policy [`Institution`](@ref) acting as an endomorphism on
`SocioEcologicalGames.OstromCPRModel` (scaling ostracism sanctions, opportunity
wage, or defector harvest effort). Requires `using SocioEcologicalGames`.
"""
function ostrom_institution(;
        sanction_scale::Float64 = 1.0,
        wage_scale::Float64 = 1.0,
        effort_cap::Float64 = 1.0
    )
    ext = _require_bridge_ext(
        :AlgebraicGamesSocioEcologicalGamesExt,
        :ostrom_institution, :SocioEcologicalGames
    )
    return ext._ostrom_institution_impl(; sanction_scale, wage_scale, effort_cap)
end

"""
    fishery_mfg(model; n_steps=20, x0=0.5) -> MFGProblem

Lift a `SocioEcologicalGames.GreatFishWarModel` into an [`MFGProblem`](@ref) whose
forward–backward sweep computes the symmetric Levhari–Mirman harvesting equilibrium
via the exact Bellman first-order condition. Requires `using SocioEcologicalGames`.
"""
function fishery_mfg(model; kwargs...)
    ext = _require_bridge_ext(
        :AlgebraicGamesSocioEcologicalGamesExt,
        :fishery_mfg, :SocioEcologicalGames
    )
    return ext._fishery_mfg_impl(model; kwargs...)
end

"""
    to_bimatrix_game(game::OpenGame, row_actions, col_actions;
                     state = (nothing, nothing),
                     continuation = (_ -> nothing))

Losslessly convert a two-player [`OpenGame`](@ref) into a
`SocioEcologicalGames.BimatrixGame`, preserving payoff matrices `(A, B)`, action labels,
and player names. Inverse to `to_open_game(::SocioEcologicalGames.BimatrixGame)`.
Requires `using SocioEcologicalGames`.
"""
function to_bimatrix_game(
        game::OpenGame, row_actions, col_actions;
        state = (nothing, nothing), continuation = (_ -> nothing)
    )
    ext = _require_bridge_ext(
        :AlgebraicGamesSocioEcologicalGamesExt,
        :to_bimatrix_game, :SocioEcologicalGames
    )
    return ext._to_bimatrix_game_impl(game, row_actions, col_actions; state, continuation)
end

# --- WildlifeEpidemiology.jl bridge stubs ---

"""
    wildlife_vaccination_mfg(model; kwargs...) -> MFGProblem

Lift a `WildlifeEpidemiology.MultiHostEnvModel` into a behavioral vaccination
[`MFGProblem`](@ref) coupling multi-host SIR/SEIR/SIRS and environmental transmission
with strategic vaccination effort. Requires `using WildlifeEpidemiology`.
"""
function wildlife_vaccination_mfg(model; kwargs...)
    ext = _require_bridge_ext(
        :AlgebraicGamesWildlifeEpidemiologyExt,
        :wildlife_vaccination_mfg, :WildlifeEpidemiology
    )
    return ext._wildlife_vaccination_mfg_impl(model; kwargs...)
end

"""
    biosecurity_institution(; biosecurity_boost=0.0, vaccination_boost=0.0, culling_boost=0.0) -> Institution

Construct a composable [`Institution`](@ref) acting as an endomorphism on
`WildlifeEpidemiology.MultiHostEnvModel`. Requires `using WildlifeEpidemiology`.
"""
function biosecurity_institution(;
        biosecurity_boost::Float64 = 0.0,
        vaccination_boost::Float64 = 0.0,
        culling_boost::Float64 = 0.0
    )
    ext = _require_bridge_ext(
        :AlgebraicGamesWildlifeEpidemiologyExt,
        :biosecurity_institution, :WildlifeEpidemiology
    )
    return ext._biosecurity_institution_impl(;
        biosecurity_boost,
        vaccination_boost, culling_boost
    )
end

# --- EcologicalMonitoring.jl bridge stubs ---

"""
    observation_lens(channel) -> Lens

Lift an `EcologicalMonitoring.ObservationChannel` `L[y, θ]` into a linear [`Lens`](@ref):
forward maps a state distribution `p ↦ L * p`, backward pulls observation-space
payoffs back via `r ↦ L' * r`. Preserves channel composition functorially.
Requires `using EcologicalMonitoring`.
"""
function observation_lens(channel)
    ext = _require_bridge_ext(
        :AlgebraicGamesEcologicalMonitoringExt,
        :observation_lens, :EcologicalMonitoring
    )
    return ext._observation_lens_impl(channel)
end

"""
    surveillance_observed_mfg(prob::MFGProblem, channel; kwargs...) -> MFGProblem

Wrap an [`MFGProblem`](@ref) with an `EcologicalMonitoring.ObservationChannel` so agents
best-respond to imperfect-detection surveillance observations.
Requires `using EcologicalMonitoring`.
"""
function surveillance_observed_mfg(prob::MFGProblem, channel; kwargs...)
    ext = _require_bridge_ext(
        :AlgebraicGamesEcologicalMonitoringExt,
        :surveillance_observed_mfg, :EcologicalMonitoring
    )
    return ext._surveillance_observed_mfg_impl(prob, channel; kwargs...)
end

# --- CategoricalInfluenceDiagrams.jl bridge stubs ---

"""
    open_game_from_influence_diagram(diagram; kwargs...) -> OpenGame

Lift a `CategoricalInfluenceDiagrams.InfluenceDiagramModel` or closed
`OpenInfluenceDiagram` into an [`OpenGame`](@ref) whose equilibrium diagnostics verify
expected-utility optimality of policies. Requires `using CategoricalInfluenceDiagrams`.
"""
function open_game_from_influence_diagram(diagram; kwargs...)
    ext = _require_bridge_ext(
        :AlgebraicGamesCIDExt,
        :open_game_from_influence_diagram,
        :CategoricalInfluenceDiagrams
    )
    return ext._open_game_from_id_impl(diagram; kwargs...)
end

# --- CategoricalDecisionAnalysis.jl bridge stubs ---

"""
    game_decision_pipeline(game::OpenGame, prior, leader_actions, eval_payoff; kwargs...)

Bridge an [`OpenGame`](@ref) into a typed `CategoricalDecisionAnalysis.DecisionPipeline`
compatible with value-of-information and fidelity bounds. Evaluates the leader's
equilibrium payoffs via [`equilibrium_payoff_table`](@ref).
Requires `using CategoricalDecisionAnalysis`.
"""
function game_decision_pipeline(game::OpenGame, args...; kwargs...)
    ext = _require_bridge_ext(
        :AlgebraicGamesCDAExt,
        :game_decision_pipeline,
        :CategoricalDecisionAnalysis
    )
    return ext._game_decision_pipeline_impl(game, args...; kwargs...)
end

"""
    equilibrium_payoff_table(game::OpenGame, leader_actions, states, eval_payoff; kwargs...)

Construct a `CategoricalDecisionAnalysis.PayoffTable` recording a decision-maker's
equilibrium payoffs across `leader_actions` and uncertain `states` (validating
compatibility with `game` when follower strategies or states are supplied).
Requires `using CategoricalDecisionAnalysis`.
"""
function equilibrium_payoff_table(game::OpenGame, args...; kwargs...)
    ext = _require_bridge_ext(
        :AlgebraicGamesCDAExt,
        :equilibrium_payoff_table,
        :CategoricalDecisionAnalysis
    )
    return ext._equilibrium_payoff_table_impl(game, args...; kwargs...)
end

# --- ResilienceCore.jl bridge stubs ---

"""
    game_coarsening_bound(P::ProfunctorCoupling, blocks; kwargs...)

Emit a `ResilienceCore.CoarseningBound` certifying the exact measure-weighted block-lumping
defect [`coarsening_defect`](@ref)`(P, blocks)` for coarse-graining `P` onto `blocks`.
Requires `using ResilienceCore`.
"""
function game_coarsening_bound(P::ProfunctorCoupling, blocks; kwargs...)
    ext = _require_bridge_ext(
        :AlgebraicGamesResilienceCoreExt,
        :game_coarsening_bound, :ResilienceCore
    )
    return ext._game_coarsening_bound_impl(P, blocks; kwargs...)
end

"""
    game_derivation_ledger(obj; kwargs...)

Emit a `ResilienceCore.ModelLedger` recording provenance events for an
[`OpenGameMorphism`](@ref), [`GameCospan`](@ref), or [`ProfunctorCoupling`](@ref).
Requires `using ResilienceCore`.
"""
function game_derivation_ledger(obj; kwargs...)
    ext = _require_bridge_ext(
        :AlgebraicGamesResilienceCoreExt,
        :game_derivation_ledger, :ResilienceCore
    )
    return ext._game_derivation_ledger_impl(obj; kwargs...)
end

# --- CategoricalEcology.jl bridge stubs ---

"""
    to_open_ecological_system(cospan::GameCospan; name=:game_cospan)
    to_open_ecological_system(net::CostGameNet; left=Symbol[], right=Symbol[], name=:game_net)

Lift an [`AlgebraicGames`](@ref) [`GameCospan`](@ref) or [`CostGameNet`](@ref) into a
`CategoricalEcology.OpenStockFlowCospan <: AbstractOpenEcologicalSystem` supporting the
unified `ecorecipes` Catlab cospan interface (`dom`, `codom`, `apex`, `compose`, `otimes`,
`oapply`). Requires `using CategoricalEcology`.
"""
function to_open_ecological_system(obj; kwargs...)
    ext = _require_bridge_ext(
        :AlgebraicGamesCategoricalEcologyExt,
        :to_open_ecological_system, :CategoricalEcology
    )
    return ext._to_open_ecological_system_impl(obj; kwargs...)
end
