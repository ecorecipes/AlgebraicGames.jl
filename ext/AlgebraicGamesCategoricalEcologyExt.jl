module AlgebraicGamesCategoricalEcologyExt

using AlgebraicGames
using AlgebraicGames: GameCospan, CostGameNet, cospan_states
import CategoricalEcology as CE

function _extract_flows(net::CostGameNet)
    flows = Tuple{Symbol,Symbol,Symbol,Float64}[]
    for tr in net.dynamics.transitions
        in_counts = Dict{Symbol,Int}()
        out_counts = Dict{Symbol,Int}()
        for s in tr.inputs
            in_counts[s] = get(in_counts, s, 0) + 1
        end
        for s in tr.outputs
            out_counts[s] = get(out_counts, s, 0) + 1
        end
        srcs = [s
                for s in unique(tr.inputs) if get(out_counts, s, 0) < get(in_counts, s, 0)]
        tgts = [s
                for s in unique(tr.outputs) if get(out_counts, s, 0) > get(in_counts, s, 0)]
        if length(srcs) == 1 && length(tgts) == 1
            push!(flows, (tr.name, srcs[1], tgts[1], tr.rate))
        elseif !isempty(tr.inputs) && !isempty(tr.outputs)
            # Multi-compartment transition: record directed flow pairs preserving name
            for (k, (u, v)) in enumerate(zip(tr.inputs, tr.outputs))
                u == v && continue
                fname = k == 1 ? tr.name : Symbol(tr.name, :_, k)
                push!(flows, (fname, u, v, tr.rate))
            end
        end
    end
    return flows
end

function _to_open_ecological_system_impl(g::GameCospan; name::Symbol=:game_cospan)
    stocks = copy(cospan_states(g))
    flows = _extract_flows(g.apex)
    return CE.open_stock_flow_cospan(name, stocks, flows;
                                     left=copy(g.left), right=copy(g.right), raw=g)
end

function _to_open_ecological_system_impl(net::CostGameNet;
                                         left::AbstractVector{Symbol}=Symbol[],
                                         right::AbstractVector{Symbol}=Symbol[],
                                         name::Symbol=:game_net)
    stocks = copy(net.dynamics.states)
    flows = _extract_flows(net)
    return CE.open_stock_flow_cospan(name, stocks, flows;
                                     left=collect(Symbol, left),
                                     right=collect(Symbol, right), raw=net)
end

end # module AlgebraicGamesCategoricalEcologyExt
