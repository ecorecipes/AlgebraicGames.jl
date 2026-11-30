module AlgebraicGamesCIDExt

using AlgebraicGames
using AlgebraicGames: OpenGame, simultaneous_game
import CategoricalInfluenceDiagrams as CID

function _model_to_open_game(m::CID.InfluenceDiagramModel)
    id = CID.syntax(m)
    dnames = collect(CID.decision_names(id))
    isempty(dnames) && throw(ArgumentError("InfluenceDiagramModel has no decision nodes"))
    pnames = [string(d) for d in dnames]
    action_spaces = [collect(CID.all_deterministic_policies(m, d)) for d in dnames]
    return simultaneous_game(pnames,
                             action_spaces,
                             (pols...) -> begin
                                 strat = CID.Strategy(Dict(dnames[i] => pols[i]
                                                           for i in eachindex(dnames)))
                                 eu = Float64(CID.expected_utility(m, strat))
                                 ntuple(_ -> eu, length(dnames))
                             end)
end

function _open_game_from_id_impl(m::CID.InfluenceDiagramModel)
    return _model_to_open_game(m)
end

function _open_game_from_id_impl(oid::CID.OpenInfluenceDiagram;
                                 kernels::AbstractDict,
                                 utilities::AbstractDict)
    isempty(CID.inputs(oid)) && isempty(CID.outputs(oid)) ||
        throw(ArgumentError("open_game_from_influence_diagram requires a closed OpenInfluenceDiagram"))
    id = CID.apex(oid)
    m = CID.InfluenceDiagramModel(id)
    for (k, v) in kernels
        m = CID.bind_kernel(m, k => v)
    end
    for (k, v) in utilities
        m = CID.bind_utility(m, k => v)
    end
    return _model_to_open_game(m)
end

end # module AlgebraicGamesCIDExt
