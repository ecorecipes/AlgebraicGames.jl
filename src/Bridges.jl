#=
Bridges: zero-overwrite extension dispatch stubs connecting `AlgebraicGames.jl`
to the `ecorecipes` ecosystem without adding hard dependencies:

- `SocioEcologicalGames` (`AlgebraicGamesSocioEcologicalGamesExt`)
- `WildlifeEpidemiology` (`AlgebraicGamesWildlifeEpidemiologyExt`)
- `EcologicalMonitoring` (`AlgebraicGamesEcologicalMonitoringExt`)
- `CategoricalInfluenceDiagrams` (`AlgebraicGamesCIDExt`)
- `CategoricalDecisionAnalysis` (`AlgebraicGamesCDAExt`)
=#

"""
    MissingBridgeExtensionError <: Exception

Thrown when a weak-dependency bridge function in `AlgebraicGames` is called
before the required companion package has been loaded.
"""
struct MissingBridgeExtensionError <: Exception
    method::Symbol
    package::Symbol
end

function Base.showerror(io::IO, e::MissingBridgeExtensionError)
    return print(io, "MissingBridgeExtensionError: `", e.method,
                 "` requires loading `using ", e.package, "` first.")
end

function _require_bridge_ext(ext_name::Symbol, method::Symbol, pkg::Symbol)
    ext = Base.get_extension(AlgebraicGames, ext_name)
    ext === nothing && throw(MissingBridgeExtensionError(method, pkg))
    return ext
end

# --- SocioEcologicalGames.jl bridge stubs ---

"""
    to_open_game_morphism(game; kwargs...) -> OpenGameMorphism

Lift a `SocioEcologicalGames.DiscreteMarkovGame` (or compatible dynamic game)
into a decorated cospan `OpenGameMorphism` with forward state transitions and
backward discounted Bellman continuation lens. Requires `using SocioEcologicalGames`.
"""
function to_open_game_morphism(game; kwargs...)
    ext = _require_bridge_ext(:AlgebraicGamesSocioEcologicalGamesExt,
                              :to_open_game_morphism, :SocioEcologicalGames)
    return ext._to_open_game_morphism_impl(game; kwargs...)
end

"""
    to_game_net(model; kwargs...) -> CostGameNet

Compile a `SocioEcologicalGames.OstromCPRModel` or `WildlifeEpidemiology.MultiHostEnvModel`
into a composable `CostGameNet`. Requires loading the corresponding domain package.
"""
function to_game_net(model; kwargs...)
    for (ext_name, pred) in ((:AlgebraicGamesSocioEcologicalGamesExt, :_handles_game_net),
                             (:AlgebraicGamesWildlifeEpidemiologyExt, :_handles_game_net))
        ext = Base.get_extension(AlgebraicGames, ext_name)
        if ext !== nothing && getfield(ext, pred)(model)
            return ext._to_game_net_impl(model; kwargs...)
        end
    end
    throw(MissingBridgeExtensionError(:to_game_net, :SocioEcologicalGames))
end

"""
    ostrom_institution(; sanction_scale=1.0, wage_scale=1.0, effort_cap=1.0) -> Institution

Construct a composable policy `Institution` acting as an endomorphism on
`SocioEcologicalGames.OstromCPRModel` (scaling ostracism sanctions, opportunity
wage, or defector harvest effort). Requires `using SocioEcologicalGames`.
"""
function ostrom_institution(; sanction_scale::Float64=1.0,
                            wage_scale::Float64=1.0,
                            effort_cap::Float64=1.0)
    ext = _require_bridge_ext(:AlgebraicGamesSocioEcologicalGamesExt,
                              :ostrom_institution, :SocioEcologicalGames)
    return ext._ostrom_institution_impl(; sanction_scale, wage_scale, effort_cap)
end

"""
    fishery_mfg(model; T=20, x0=0.5, kwargs...) -> MFGProblem

Lift a `SocioEcologicalGames.GreatFishWarModel` into an `MFGProblem` whose
forward–backward sweep reproduces the symmetric Levhari–Mirman harvesting
dynamics. Requires `using SocioEcologicalGames`.
"""
function fishery_mfg(model; kwargs...)
    ext = _require_bridge_ext(:AlgebraicGamesSocioEcologicalGamesExt,
                              :fishery_mfg, :SocioEcologicalGames)
    return ext._fishery_mfg_impl(model; kwargs...)
end

# --- WildlifeEpidemiology.jl bridge stubs ---

"""
    wildlife_vaccination_mfg(model; kwargs...) -> MFGProblem

Lift a `WildlifeEpidemiology.MultiHostEnvModel` into a behavioral vaccination
`MFGProblem` coupling multi-host transmission with strategic vaccination effort.
Requires `using WildlifeEpidemiology`.
"""
function wildlife_vaccination_mfg(model; kwargs...)
    ext = _require_bridge_ext(:AlgebraicGamesWildlifeEpidemiologyExt,
                              :wildlife_vaccination_mfg, :WildlifeEpidemiology)
    return ext._wildlife_vaccination_mfg_impl(model; kwargs...)
end

"""
    biosecurity_institution(; biosecurity_boost=0.0, vaccination_boost=0.0, culling_boost=0.0) -> Institution

Construct a composable `Institution` acting as an endomorphism on
`WildlifeEpidemiology.MultiHostEnvModel` (strengthening biosecurity, vaccination,
or culling levers). Requires `using WildlifeEpidemiology`.
"""
function biosecurity_institution(; biosecurity_boost::Float64=0.0,
                                 vaccination_boost::Float64=0.0,
                                 culling_boost::Float64=0.0)
    ext = _require_bridge_ext(:AlgebraicGamesWildlifeEpidemiologyExt,
                              :biosecurity_institution, :WildlifeEpidemiology)
    return ext._biosecurity_institution_impl(; biosecurity_boost,
                                             vaccination_boost, culling_boost)
end

# --- EcologicalMonitoring.jl bridge stubs ---

"""
    observation_lens(channel) -> Lens

Lift an `EcologicalMonitoring.ObservationChannel` `L[y, θ]` into a `Lens`:
forward maps a state distribution `p ↦ L * p`, backward pulls observation-space
payoffs back via the transpose `r ↦ L' * r`. Preserves channel composition
functorially (`observation_lens(compose_channels(c1, c2)) == observation_lens(c1) ⋅ observation_lens(c2)`).
Requires `using EcologicalMonitoring`.
"""
function observation_lens(channel)
    ext = _require_bridge_ext(:AlgebraicGamesEcologicalMonitoringExt,
                              :observation_lens, :EcologicalMonitoring)
    return ext._observation_lens_impl(channel)
end

"""
    surveillance_observed_mfg(prob::MFGProblem, channel; kwargs...) -> MFGProblem

Wrap an `MFGProblem` with an `EcologicalMonitoring.ObservationChannel` so agents
best-respond to imperfect-detection surveillance observations. Requires
`using EcologicalMonitoring`.
"""
function surveillance_observed_mfg(prob::MFGProblem, channel; kwargs...)
    ext = _require_bridge_ext(:AlgebraicGamesEcologicalMonitoringExt,
                              :surveillance_observed_mfg, :EcologicalMonitoring)
    return ext._surveillance_observed_mfg_impl(prob, channel; kwargs...)
end

# --- CategoricalInfluenceDiagrams.jl bridge stubs ---

"""
    open_game_from_influence_diagram(diagram; kwargs...) -> OpenGame

Lift a single-agent `CategoricalInfluenceDiagrams.OpenInfluenceDiagram` (or
`InfluenceDiagrams.InfluenceDiagram`) into an `OpenGame` whose equilibrium
diagnostics verify expected-utility optimality of policies.
Requires `using CategoricalInfluenceDiagrams`.
"""
function open_game_from_influence_diagram(diagram; kwargs...)
    ext = _require_bridge_ext(:AlgebraicGamesCIDExt,
                              :open_game_from_influence_diagram,
                              :CategoricalInfluenceDiagrams)
    return ext._open_game_from_id_impl(diagram; kwargs...)
end

# --- CategoricalDecisionAnalysis.jl bridge stubs ---

"""
    game_decision_pipeline(game::OpenGame, prior, actions, states, payoff_fn; kwargs...)

Bridge an `OpenGame` (e.g. a Stackelberg leader or conservation enforcement
policy choice against follower best-responses) into a typed
`CategoricalDecisionAnalysis.DecisionPipeline` with exact payoff evaluation and
VOI compatibility. Requires `using CategoricalDecisionAnalysis`.
"""
function game_decision_pipeline(game::OpenGame, args...; kwargs...)
    ext = _require_bridge_ext(:AlgebraicGamesCDAExt,
                              :game_decision_pipeline,
                              :CategoricalDecisionAnalysis)
    return ext._game_decision_pipeline_impl(game, args...; kwargs...)
end

"""
    equilibrium_payoff_table(game::OpenGame, leader_actions, states, follower_response; kwargs...)

Construct a `CategoricalDecisionAnalysis` / `DecisionAnalysis` `PayoffTable`
recording a decision-maker's equilibrium payoffs across actions and uncertain
states. Requires `using CategoricalDecisionAnalysis`.
"""
function equilibrium_payoff_table(game::OpenGame, args...; kwargs...)
    ext = _require_bridge_ext(:AlgebraicGamesCDAExt,
                              :equilibrium_payoff_table,
                              :CategoricalDecisionAnalysis)
    return ext._equilibrium_payoff_table_impl(game, args...; kwargs...)
end
