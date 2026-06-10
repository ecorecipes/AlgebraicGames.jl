#=
OpenGameComposition: composition of open game nets as a category of cospans,
with composition given by **pushout** (gluing along shared boundary compartments)
rather than the ad-hoc name-mangling of `compose_games_*`.

An open game net is a *structured cospan*

        L  ─→  apex  ←─  R

whose apex is a `CostGameNet` and whose feet `L`, `R` are ordered lists of
boundary compartments exposed for gluing. Sequential composition `g ⋄ h`
identifies `g`'s right foot with `h`'s left foot positionally and takes the
pushout of the apexes over that shared interface; the monoidal product `g ⊠ h`
is the disjoint union with concatenated feet.

This is the decorated/structured-cospan recipe (Fong; Baez–Courser): the colimit
is computed on the boundary compartments and the decoration (transitions,
decisions, costs) is transported along the induced injections. With **disjoint
interiors** (interior compartments uniquely named per region) the pushout reduces
to "union with the boundary identified", which is associative and unital on the
nose — the category laws proved in `proofs/.../OpenGameCospan.lean`.
=#

"""
    GameCospan

An open game net presented as a structured cospan `L → apex ← R`. `apex` is a
`CostGameNet`; `left` and `right` are ordered vectors of boundary compartment
names (elements of `apex.dynamics.states`).
"""
struct GameCospan
    apex::CostGameNet
    left::Vector{Symbol}
    right::Vector{Symbol}
end

"""Compartments (states) of the apex."""
cospan_states(g::GameCospan) = g.apex.dynamics.states

"""
    open_game_net(net::CostGameNet; left=Symbol[], right=Symbol[]) -> GameCospan

Present a `CostGameNet` as an open game net with the given boundary feet. Each
foot entry must be a compartment of `net`.
"""
function open_game_net(net::CostGameNet; left::Vector{Symbol}=Symbol[],
                       right::Vector{Symbol}=Symbol[])
    for s in vcat(left, right)
        s ∈ net.dynamics.states || error("boundary compartment $s is not a state of the net")
    end
    GameCospan(net, copy(left), copy(right))
end

"""
    identity_cospan(states) -> GameCospan

The identity open game net on the interface `states`: a bare `CostGameNet` with
those compartments, no transitions, and `left = right = states`. It is the
identity for `⋄`.
"""
function identity_cospan(states::Vector{Symbol})
    dg = DynamicGameNet(copy(states))
    GameCospan(CostGameNet(dg), copy(states), copy(states))
end

# Add all parts of `src` into the dynamic game net `dg` (and cost net `cg`),
# renaming compartments through `smap` (identity outside its keys) and suffixing
# transition / decision / player / cost names on collision with `taken`.
function _absorb!(dg::DynamicGameNet, costs::Vector{GameCostTerm},
                  src::CostGameNet, smap::Dict{Symbol,Symbol}, taken)
    rn(s) = get(smap, s, s)
    for s in src.dynamics.states
        rs = rn(s)
        rs ∈ dg.states || push!(dg.states, rs)
    end
    fresh(name, kind) = begin
        nm = name
        i = 1
        while (nm, kind) in taken
            i += 1
            nm = Symbol(name, :_, i)
        end
        push!(taken, (nm, kind))
        nm
    end
    pmap = Dict{Symbol,Symbol}()
    for p in game_players(src)
        np = fresh(p, :player)
        pmap[p] = np
        add_player!(dg, np)
    end
    dmap = Dict{Symbol,Symbol}()
    for d in src.dynamics.form.decisions
        nd = fresh(d.name, :decision)
        dmap[d.name] = nd
        add_decision!(dg, nd, get(pmap, d.player, d.player);
                      observes=[rn(o) for o in d.observes], actions=copy(d.actions))
    end
    tmap = Dict{Symbol,Symbol}()
    for tr in src.dynamics.transitions
        nt = fresh(tr.name, :transition)
        tmap[tr.name] = nt
        add_transition!(dg, nt, tr.rate, [rn(s) for s in tr.inputs], [rn(s) for s in tr.outputs])
    end
    for cl in src.dynamics.control_links
        add_control_link!(dg, get(dmap, cl.decision, cl.decision),
                          get(tmap, cl.transition, cl.transition); modifier=cl.modifier)
    end
    for (s, v) in src.dynamics.initial
        dg.initial[rn(s)] = v
    end
    for ct in src.costs
        target = ct.type == :quadratic_control ? get(dmap, ct.target, ct.target) : rn(ct.target)
        push!(costs, GameCostTerm(fresh(ct.name, :cost), get(pmap, ct.player, ct.player),
                                  ct.type, target, ct.weight))
    end
end

"""
    compose_cospan(g::GameCospan, h::GameCospan) -> GameCospan
    g ⋄ h

Sequential composition by **pushout**: identify `g.right[i]` with `h.left[i]`
positionally, glue the apexes over that interface, and expose `g.left` / `h.right`
as the new feet. Requires `length(g.right) == length(h.left)`; interior (non-foot)
compartments should be uniquely named across `g` and `h`.
"""
function compose_cospan(g::GameCospan, h::GameCospan)
    length(g.right) == length(h.left) ||
        error("non-composable: |right(g)|=$(length(g.right)) ≠ |left(h)|=$(length(h.left))")
    # Pushout gluing map on compartments: h.left[i] ↦ g.right[i].
    smap = Dict{Symbol,Symbol}(h.left[i] => g.right[i] for i in eachindex(h.left))

    dg = DynamicGameNet(copy(g.apex.dynamics.states))
    taken = Set{Tuple{Symbol,Symbol}}()
    costs = GameCostTerm[]
    _absorb!(dg, costs, g.apex, Dict{Symbol,Symbol}(), taken)
    _absorb!(dg, costs, h.apex, smap, taken)
    cg = CostGameNet(dg)
    append!(cg.costs, costs)
    # The new right foot is h's right foot transported through the pushout gluing.
    new_right = [get(smap, s, s) for s in h.right]
    GameCospan(cg, copy(g.left), new_right)
end

const ⋄ = compose_cospan

"""
    tensor_cospan(g::GameCospan, h::GameCospan) -> GameCospan
    g ⊠ h

Monoidal product: disjoint union of the apexes with feet concatenated
(`left = [left(g); left(h)]`, `right = [right(g); right(h)]`).
"""
function tensor_cospan(g::GameCospan, h::GameCospan)
    dg = DynamicGameNet(Symbol[])
    taken = Set{Tuple{Symbol,Symbol}}()
    costs = GameCostTerm[]
    _absorb!(dg, costs, g.apex, Dict{Symbol,Symbol}(), taken)
    _absorb!(dg, costs, h.apex, Dict{Symbol,Symbol}(), taken)
    cg = CostGameNet(dg)
    append!(cg.costs, costs)
    GameCospan(cg, vcat(g.left, h.left), vcat(g.right, h.right))
end

const ⊠ = tensor_cospan

"""
    cospan_vectorfield(g::GameCospan) -> Function

The composed forward dynamics of the open net's apex — `generate_vectorfield`
applied to `g.apex`. By functoriality of the decorated-cospan semantics this is
the gluing of the parts' vector fields along the shared boundary.
"""
cospan_vectorfield(g::GameCospan) = generate_vectorfield(g.apex)

# --- Structural fingerprint, for testing the category laws up to isomorphism ---

"""
    cospan_signature(g::GameCospan) -> NamedTuple

A relabelling-invariant fingerprint of an open game net: the sorted compartment
multiset and the sorted multiset of transition signatures `(rate, sorted inputs,
sorted outputs)`, together with the boundary feet. Two open nets with equal
signatures are isomorphic as decorated cospans.
"""
function cospan_signature(g::GameCospan)
    states = sort(g.apex.dynamics.states)
    trans = sort([(tr.rate, sort(tr.inputs), sort(tr.outputs))
                  for tr in g.apex.dynamics.transitions])
    (nstates=length(states), states=states, transitions=trans,
     left=copy(g.left), right=copy(g.right))
end

"""Whether two open game nets are isomorphic as decorated cospans (equal signature)."""
cospan_isomorphic(g::GameCospan, h::GameCospan) = cospan_signature(g) == cospan_signature(h)
