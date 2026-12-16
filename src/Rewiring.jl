#=
Rewiring: pure local rewriting operations on `CostGameNet`s.

Preserves all internal references: compartment names, transition inputs/outputs,
decision observations, control-link targets, initial conditions, and state cost targets.
=#

# Rebuild a CostGameNet from transformed parts with optional state/transition renaming map.
function _rebuild(
        cg::CostGameNet, states::Vector{Symbol},
        transitions::Vector{<:NamedTuple}, links::Vector{<:NamedTuple};
        state_map::AbstractDict{Symbol, Symbol} = Dict{Symbol, Symbol}()
    )
    rn(x) = get(state_map, x, x)
    dg = DynamicGameNet(states)
    for p in game_players(cg.dynamics)
        add_player!(dg, p)
    end
    for tr in transitions
        add_transition!(
            dg, tr.name, tr.rate, tr.inputs, tr.outputs;
            rate_law = get(tr, :rate_law, MassActionRate())
        )
    end
    for d in cg.dynamics.form.decisions
        add_game_decision!(
            dg, d.name, d.player;
            observes = [rn(o) for o in d.observes],
            actions = copy(d.actions)
        )
    end
    for cl in links
        add_control_link!(dg, cl.decision, cl.transition; modifier = cl.modifier)
    end
    state_set = Set(states)
    for (s, v) in cg.dynamics.initial
        rs = rn(s)
        rs in state_set && (dg.initial[rs] = v)
    end
    cg2 = CostGameNet(dg)
    for ct in cg.costs
        tgt = ct.type == :quadratic_control ? ct.target : rn(ct.target)
        add_cost!(cg2, ct.name, ct.player, ct.type, tgt, ct.weight)
    end
    return cg2
end

function _transitions_nt(cg)
    return [
        (
            name = t.name, rate = t.rate, inputs = copy(t.inputs),
            outputs = copy(t.outputs), rate_law = t.rate_law,
        )
            for t in cg.dynamics.transitions
    ]
end
function _links_nt(cg)
    return [
        (decision = cl.decision, transition = cl.transition, modifier = cl.modifier)
            for cl in cg.dynamics.control_links
    ]
end

"""
    relabel(cg::CostGameNet, renaming::AbstractDict{Symbol,Symbol}) -> CostGameNet

Rename compartments and transitions through `renaming` (identity outside its keys).
Consistently updates states, transition inputs/outputs, control-link targets, decision
observations, initial conditions, and state-targeted cost terms. Rejects collisions
that would merge distinct states into duplicate names.
"""
function relabel(cg::CostGameNet, renaming::AbstractDict{Symbol, Symbol})
    rn(x) = get(renaming, x, x)
    states = [rn(s) for s in cg.dynamics.states]
    length(unique(states)) == length(states) ||
        throw(InvalidGameNetError("relabel renaming is not injective on states: $states"))
    trans = [
        (
            name = rn(t.name), rate = t.rate, inputs = [rn(s) for s in t.inputs],
            outputs = [rn(s) for s in t.outputs],
            rate_law = _relabel_rate_law(t.rate_law, rn),
        ) for t in cg.dynamics.transitions
    ]
    links = [
        (decision = cl.decision, transition = rn(cl.transition), modifier = cl.modifier)
            for cl in cg.dynamics.control_links
    ]
    return _rebuild(cg, states, trans, links; state_map = renaming)
end

"""
    retarget_control(cg, decision, new_transition; modifier=nothing) -> CostGameNet

Move `decision`'s control link onto `new_transition`. Optionally change the `modifier`.
Validates that both `decision` and `new_transition` exist in `cg`.
"""
function retarget_control(
        cg::CostGameNet, decision::Symbol, new_transition::Symbol;
        modifier = nothing
    )
    any(d -> d.name == decision, cg.dynamics.form.decisions) ||
        throw(InvalidGameNetError("Unknown decision `$decision` in retarget_control"))
    any(t -> t.name == new_transition, cg.dynamics.transitions) ||
        throw(InvalidGameNetError("Unknown transition `$new_transition` in retarget_control"))
    links = [
        cl.decision == decision ?
            (
                decision = decision, transition = new_transition,
                modifier = (modifier === nothing ? cl.modifier : modifier),
            ) :
            (decision = cl.decision, transition = cl.transition, modifier = cl.modifier)
            for cl in cg.dynamics.control_links
    ]
    return _rebuild(cg, copy(cg.dynamics.states), _transitions_nt(cg), links)
end

"""
    sir_to_seir(cg::CostGameNet; σ=0.2, infection=:infection, E=:E) -> CostGameNet

Refine an SIR game-net into the SEIR analogue by inserting a latent compartment
`E`: the infection transition `S + I → I + I` is rerouted to `S + I → E + I`, and a
new `illness` transition `E → I` (rate `σ`) is added.
"""
function sir_to_seir(
        cg::CostGameNet; σ::Real = 0.2, infection::Symbol = :infection,
        E::Symbol = :E
    )
    σ >= 0 || throw(InvalidGameNetError("Progression rate σ must be non-negative, got $σ"))
    E in cg.dynamics.states &&
        throw(InvalidGameNetError("Latent state `$E` already exists in the game net"))
    any(t -> t.name == infection, cg.dynamics.transitions) ||
        throw(InvalidGameNetError("Infection transition `$infection` not found in game net"))
    states = copy(cg.dynamics.states)
    si = findfirst(==(:S), states)
    insert!(states, si === nothing ? 1 : si + 1, E)
    trans = NamedTuple[]
    for t in cg.dynamics.transitions
        if t.name == infection
            outs = copy(t.outputs)
            idx = findfirst(==(:I), outs)
            idx !== nothing && (outs[idx] = E)
            push!(
                trans,
                (
                    name = t.name, rate = t.rate, inputs = copy(t.inputs),
                    outputs = outs, rate_law = t.rate_law,
                )
            )
        else
            push!(
                trans,
                (
                    name = t.name, rate = t.rate, inputs = copy(t.inputs),
                    outputs = copy(t.outputs), rate_law = t.rate_law,
                )
            )
        end
    end
    push!(trans, (name = :illness, rate = Float64(σ), inputs = [E], outputs = [:I]))
    cg2 = _rebuild(cg, states, trans, _links_nt(cg))
    haskey(cg2.dynamics.initial, E) || (cg2.dynamics.initial[E] = 0.0)
    return cg2
end
