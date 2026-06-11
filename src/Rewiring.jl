#=
Rewiring: a compositional specification view of epidemic MFGs (Bridge 1). The
review's point is that changing an epidemic MFG model should be a LOCAL edit to a
game-net, not a re-derivation. The package already exposes the modular pieces; this
module gives pure rewriting operations so that "SIR → SEIR" or "vaccination →
distancing" are local rewires that leave the rest of the net untouched.

## Module dictionary (MFG ingredient ↔ package construct)

| MFG ingredient           | Construct                                            |
|--------------------------|------------------------------------------------------|
| health-state transitions | `DynamicTransition` (`add_transition!`)              |
| private action / control | `decision` + `ControlLink` (`add_control_link!`)     |
| aggregation / mean field | the coupling profunctor (`coend` / `graphon_pressure`) |
| payoff / cost            | `GameCostTerm` (`add_cost!`)                          |
| forward dynamics         | `generate_vectorfield`                               |
| equilibrium closure      | the FBODE fixed point (`solve_*` / `mean_field_trace`) |
=#

# Rebuild a CostGameNet from transformed parts.
function _rebuild(cg::CostGameNet, states::Vector{Symbol},
                  transitions::Vector{<:NamedTuple}, links::Vector{<:NamedTuple})
    dg = DynamicGameNet(states)
    for p in game_players(cg.dynamics); add_player!(dg, p); end
    for tr in transitions
        add_transition!(dg, tr.name, tr.rate, tr.inputs, tr.outputs)
    end
    for d in cg.dynamics.form.decisions
        add_decision!(dg, d.name, d.player; observes=copy(d.observes), actions=copy(d.actions))
    end
    for cl in links
        add_control_link!(dg, cl.decision, cl.transition; modifier=cl.modifier)
    end
    for (s, v) in cg.dynamics.initial
        s in states && (dg.initial[s] = v)
    end
    cg2 = CostGameNet(dg)
    for ct in cg.costs
        add_cost!(cg2, ct.name, ct.player, ct.type, ct.target, ct.weight)
    end
    cg2
end

_transitions_nt(cg) = [(name=t.name, rate=t.rate, inputs=copy(t.inputs), outputs=copy(t.outputs))
                       for t in cg.dynamics.transitions]
_links_nt(cg) = [(decision=cl.decision, transition=cl.transition, modifier=cl.modifier)
                 for cl in cg.dynamics.control_links]

"""
    relabel(cg::CostGameNet, renaming::Dict{Symbol,Symbol}) -> CostGameNet

Rename compartments/transitions through `renaming` (identity outside its keys).
A pure relabelling; preserves all dynamics and conservation.
"""
function relabel(cg::CostGameNet, renaming::Dict{Symbol,Symbol})
    rn(x) = get(renaming, x, x)
    states = [rn(s) for s in cg.dynamics.states]
    trans = [(name=rn(t.name), rate=t.rate, inputs=[rn(s) for s in t.inputs],
              outputs=[rn(s) for s in t.outputs]) for t in cg.dynamics.transitions]
    links = [(decision=cl.decision, transition=rn(cl.transition), modifier=cl.modifier)
             for cl in cg.dynamics.control_links]
    _rebuild(cg, states, trans, links)
end

"""
    retarget_control(cg, decision, new_transition; modifier=nothing) -> CostGameNet

Move `decision`'s control link onto `new_transition` (the "vaccination → distancing"
rewire: a control that scaled one transition now scales another). Optionally change
the `modifier`. A local edit — every other link and transition is untouched.
"""
function retarget_control(cg::CostGameNet, decision::Symbol, new_transition::Symbol;
                          modifier=nothing)
    links = [cl.decision == decision ?
             (decision=decision, transition=new_transition,
              modifier=(modifier === nothing ? cl.modifier : modifier)) :
             (decision=cl.decision, transition=cl.transition, modifier=cl.modifier)
             for cl in cg.dynamics.control_links]
    _rebuild(cg, copy(cg.dynamics.states), _transitions_nt(cg), links)
end

"""
    sir_to_seir(cg::CostGameNet; σ=0.2, infection=:infection, E=:E) -> CostGameNet

Refine an SIR game-net into the SEIR analogue by inserting a latent compartment
`E`: the infection transition `S + I → I + I` is rerouted to `S + I → E + I`, and a
new `illness` transition `E → I` (rate `σ`) is added. A local refinement — recovery
and all controls/costs are preserved.
"""
function sir_to_seir(cg::CostGameNet; σ::Float64=0.2, infection::Symbol=:infection, E::Symbol=:E)
    states = copy(cg.dynamics.states)
    si = findfirst(==(:S), states)
    insert!(states, (si === nothing ? 1 : si) + 1, E)
    trans = NamedTuple[]
    for t in cg.dynamics.transitions
        if t.name == infection
            outs = copy(t.outputs)
            idx = findfirst(==(:I), outs)           # the newly-infected output becomes E
            idx !== nothing && (outs[idx] = E)
            push!(trans, (name=t.name, rate=t.rate, inputs=copy(t.inputs), outputs=outs))
        else
            push!(trans, (name=t.name, rate=t.rate, inputs=copy(t.inputs), outputs=copy(t.outputs)))
        end
    end
    push!(trans, (name=:illness, rate=σ, inputs=[E], outputs=[:I]))
    cg2 = _rebuild(cg, states, trans, _links_nt(cg))
    haskey(cg2.dynamics.initial, E) || (cg2.dynamics.initial[E] = 0.0)
    cg2
end
