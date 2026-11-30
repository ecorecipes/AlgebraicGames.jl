module AlgebraicGamesCDAExt

using AlgebraicGames
using AlgebraicGames: OpenGame, EquilibriumCheckError, check_equilibrium
import CategoricalDecisionAnalysis as CDA

function _equilibrium_payoff_table_impl(game::OpenGame,
                                        leader_actions::AbstractVector{Symbol},
                                        states::AbstractVector{Symbol},
                                        eval_payoff::Function)
    isempty(game.players) &&
        throw(EquilibriumCheckError("equilibrium_payoff_table requires an OpenGame with at least one player"))
    isempty(leader_actions) &&
        throw(ArgumentError("leader_actions must be non-empty"))
    isempty(states) &&
        throw(ArgumentError("states must be non-empty"))
    Q = [eval_payoff(a, s) for a in leader_actions, s in states]
    return CDA.PayoffTable(collect(leader_actions), collect(states), Q)
end

function _equilibrium_payoff_table_impl(game::OpenGame,
                                        leader_actions::AbstractVector{Symbol},
                                        states::AbstractVector{Symbol},
                                        follower_strategies::AbstractDict)
    length(game.players) >= 1 ||
        throw(EquilibriumCheckError("equilibrium_payoff_table requires an OpenGame with at least one player"))
    leader_name = game.players[1]
    function _eval_from_game(a, s)
        strats = Dict{String,Any}(string(k) => v for (k, v) in follower_strategies)
        strats[leader_name] = _ -> a
        lens = game.play(strats)
        _, back = lens.run(s)
        payoffs = back(nothing)
        return payoffs isa Tuple ? payoffs[1] : payoffs
    end
    return _equilibrium_payoff_table_impl(game, leader_actions, states, _eval_from_game)
end

function _game_decision_pipeline_impl(game::OpenGame,
                                      prior::CDA.FiniteBelief,
                                      leader_actions::AbstractVector{Symbol},
                                      eval_payoff;
                                      baseline::Union{Nothing,Symbol}=nothing,
                                      experiment::Union{Nothing,CDA.Experiment}=nothing,
                                      name::Symbol=:game_pipeline)
    if baseline !== nothing && !(baseline in leader_actions)
        throw(ArgumentError("baseline action :$baseline must be in leader_actions"))
    end
    states = collect(prior.states)
    payoff = _equilibrium_payoff_table_impl(game, leader_actions, states, eval_payoff)
    if experiment !== nothing
        fk = CDA.finite_kernel(experiment)
        return CDA.observation_pipeline(prior, fk, payoff; observe=true, name=name)
    end
    st_wire = CDA.FiniteAxis(:state, states)
    act_wire = CDA.FiniteAxis(:action, collect(leader_actions))
    return CDA.decision_pipeline(CDA.belief_box(:prior, st_wire, prior),
                                 CDA.policy_box(:decide, (), act_wire),
                                 CDA.utility_box(:payoff, (act_wire, st_wire), payoff.Q))
end

end # module AlgebraicGamesCDAExt
