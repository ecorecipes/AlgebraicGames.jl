module AlgebraicGamesCDAExt

using AlgebraicGames
using AlgebraicGames: OpenGame, check_equilibrium
import CategoricalDecisionAnalysis as CDA

function _equilibrium_payoff_table_impl(game::OpenGame,
                                        leader_actions::AbstractVector{Symbol},
                                        states::AbstractVector{Symbol},
                                        eval_payoff::Function)
    Q = [eval_payoff(a, s) for a in leader_actions, s in states]
    return CDA.PayoffTable(collect(leader_actions), collect(states), Q)
end

function _game_decision_pipeline_impl(game::OpenGame,
                                      prior::CDA.FiniteBelief,
                                      leader_actions::AbstractVector{Symbol},
                                      eval_payoff::Function;
                                      baseline::Union{Nothing,Symbol}=nothing,
                                      experiment::Union{Nothing,CDA.Experiment}=nothing,
                                      name::Symbol=:game_pipeline)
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
