#=
OpenGameComposition: composition of open game nets as a category of structured cospans,
with composition given by genuine disjoint-union-then-quotient **pushout** (via union-find)
and monoidal product given by genuine disjoint union.
=#

"""
    GameCospan

An open game net presented as a structured cospan `L → apex ← R`. `apex` is a
[`CostGameNet`](@ref); `left` and `right` are ordered vectors of boundary compartment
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

Present a [`CostGameNet`](@ref) as an open game net with the given boundary feet. Each
foot entry must be a compartment of `net`.
"""
function open_game_net(
        net::CostGameNet; left::Vector{Symbol} = Symbol[],
        right::Vector{Symbol} = Symbol[]
    )
    state_set = Set(net.dynamics.states)
    for s in left
        s in state_set ||
            throw(InvalidGameNetError("left boundary compartment `$s` is not a state of the net"))
    end
    for s in right
        s in state_set ||
            throw(InvalidGameNetError("right boundary compartment `$s` is not a state of the net"))
    end
    return GameCospan(net, copy(left), copy(right))
end

"""
    identity_cospan(states) -> GameCospan

The identity open game net on the interface `states`: a bare [`CostGameNet`](@ref) with
those compartments, no transitions, and `left = right = states`. It is the identity for `⋄`.
"""
function identity_cospan(states::Vector{Symbol})
    dg = DynamicGameNet(copy(states))
    return GameCospan(CostGameNet(dg), copy(states), copy(states))
end

# Absorb `src` into `dg` and `costs`, transporting state names via `smap` and
# suffixing colliding transition/decision/player/cost names. Existing initial conditions
# on glued states are preserved rather than silently overwritten.
function _absorb!(
        dg::DynamicGameNet, costs::Vector{GameCostTerm},
        src::CostGameNet, smap::AbstractDict{Symbol, Symbol}, taken
    )
    rn(s) = get(smap, s, s)
    for s in src.dynamics.states
        rs = rn(s)
        rs in dg.states || push!(dg.states, rs)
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
    pmap = Dict{Symbol, Symbol}()
    for p in game_players(src)
        np = fresh(p, :player)
        pmap[p] = np
        add_player!(dg, np)
    end
    dmap = Dict{Symbol, Symbol}()
    for d in src.dynamics.form.decisions
        nd = fresh(d.name, :decision)
        dmap[d.name] = nd
        add_game_decision!(
            dg, nd, get(pmap, d.player, d.player);
            observes = [rn(o) for o in d.observes], actions = copy(d.actions)
        )
    end
    tmap = Dict{Symbol, Symbol}()
    for tr in src.dynamics.transitions
        nt = fresh(tr.name, :transition)
        tmap[tr.name] = nt
        add_transition!(
            dg, nt, tr.rate, [rn(s) for s in tr.inputs],
            [rn(s) for s in tr.outputs];
            rate_law = _relabel_rate_law(tr.rate_law, rn)
        )
    end
    for cl in src.dynamics.control_links
        add_control_link!(
            dg, get(dmap, cl.decision, cl.decision),
            get(tmap, cl.transition, cl.transition); modifier = cl.modifier
        )
    end
    for (s, v) in src.dynamics.initial
        rs = rn(s)
        haskey(dg.initial, rs) || (dg.initial[rs] = v)
    end
    for ct in src.costs
        target = ct.type == :quadratic_control ? get(dmap, ct.target, ct.target) :
            rn(ct.target)
        push!(
            costs,
            GameCostTerm(
                fresh(ct.name, :cost), get(pmap, ct.player, ct.player),
                ct.type, target, ct.weight
            )
        )
    end
    return
end

# Union-find helper over integer node IDs 1..N
function _uf_find!(parent::Vector{Int}, x::Int)
    while parent[x] != x
        parent[x] = parent[parent[x]]
        x = parent[x]
    end
    return x
end

function _uf_union!(parent::Vector{Int}, a::Int, b::Int)
    ra = _uf_find!(parent, a)
    rb = _uf_find!(parent, b)
    if ra != rb
        # Keep the smaller index as root (prefers left-cospan g representatives)
        if ra < rb
            parent[rb] = ra
        else
            parent[ra] = rb
        end
    end
    return nothing
end

"""
    compose_cospan(g::GameCospan, h::GameCospan) -> GameCospan
    g ⋄ h

Sequential composition by genuine **pushout** (disjoint union followed by equivalence-class
quotient via union-find): identifies `g.right[i]` with `h.left[i]` positionally, handles
non-monic legs via transitive closure, and keeps non-glued interior compartments disjoint
even if they share a symbol name across `g` and `h`.
"""
function compose_cospan(g::GameCospan, h::GameCospan)
    length(g.right) == length(h.left) ||
        throw(
        GameInterfaceMismatchError(
            "compose_cospan",
            "|right(g)|=$(length(g.right)) != |left(h)|=$(length(h.left))"
        )
    )
    g_states = g.apex.dynamics.states
    h_states = h.apex.dynamics.states
    ng = length(g_states)
    nh = length(h_states)
    g_idx = Dict(s => i for (i, s) in enumerate(g_states))
    h_idx = Dict(s => ng + i for (i, s) in enumerate(h_states))

    parent = collect(1:(ng + nh))
    for i in eachindex(g.right)
        _uf_union!(parent, g_idx[g.right[i]], h_idx[h.left[i]])
    end

    # Assign canonical names to equivalence classes (preferring g's names, then unique fresh names)
    used_names = Set{Symbol}()
    root_name = Dict{Int, Symbol}()
    for (i, s) in enumerate(g_states)
        r = _uf_find!(parent, i)
        if !haskey(root_name, r)
            root_name[r] = s
            push!(used_names, s)
        end
    end
    for (i, s) in enumerate(h_states)
        r = _uf_find!(parent, ng + i)
        if !haskey(root_name, r)
            nm = s
            k = 1
            while nm in used_names
                k += 1
                nm = Symbol(s, :_, k)
            end
            root_name[r] = nm
            push!(used_names, nm)
        end
    end

    smap_g = Dict{Symbol, Symbol}(
        s => root_name[_uf_find!(parent, i)]
            for (i, s) in enumerate(g_states)
    )
    smap_h = Dict{Symbol, Symbol}(
        s => root_name[_uf_find!(parent, ng + i)]
            for (i, s) in enumerate(h_states)
    )

    dg = DynamicGameNet(Symbol[])
    taken = Set{Tuple{Symbol, Symbol}}()
    costs = GameCostTerm[]
    _absorb!(dg, costs, g.apex, smap_g, taken)
    _absorb!(dg, costs, h.apex, smap_h, taken)
    cg = CostGameNet(dg)
    append!(cg.costs, costs)
    new_left = Symbol[smap_g[s] for s in g.left]
    new_right = Symbol[smap_h[s] for s in h.right]
    return GameCospan(cg, new_left, new_right)
end

"""
    g ⋄ h

Infix alias for [`compose_cospan`](@ref)`(g, h)`, pushout composition of open game cospans.
"""
const ⋄ = compose_cospan

"""
    tensor_cospan(g::GameCospan, h::GameCospan) -> GameCospan
    g ⊠ h

Monoidal product: genuine **disjoint union** of the apexes (disambiguating any colliding
state names in `h` so `g ⊠ g` doubles the state space cleanly) with feet concatenated
(`left = [left(g); left(h)]`, `right = [right(g); right(h)]`).
"""
function tensor_cospan(g::GameCospan, h::GameCospan)
    used_names = Set(g.apex.dynamics.states)
    smap_h = Dict{Symbol, Symbol}()
    for s in h.apex.dynamics.states
        nm = s
        k = 1
        while nm in used_names
            k += 1
            nm = Symbol(s, :_, k)
        end
        smap_h[s] = nm
        push!(used_names, nm)
    end
    dg = DynamicGameNet(Symbol[])
    taken = Set{Tuple{Symbol, Symbol}}()
    costs = GameCostTerm[]
    _absorb!(dg, costs, g.apex, Dict{Symbol, Symbol}(), taken)
    _absorb!(dg, costs, h.apex, smap_h, taken)
    cg = CostGameNet(dg)
    append!(cg.costs, costs)
    new_left = vcat(copy(g.left), Symbol[smap_h[s] for s in h.left])
    new_right = vcat(copy(g.right), Symbol[smap_h[s] for s in h.right])
    return GameCospan(cg, new_left, new_right)
end

"""
    g ⊠ h

Infix alias for [`tensor_cospan`](@ref)`(g, h)`, disjoint-union monoidal product of open game cospans.
"""
const ⊠ = tensor_cospan

"""
    cospan_vectorfield(g::GameCospan) -> Function

The composed forward dynamics of the open net's apex — [`generate_vectorfield`](@ref)
applied to `g.apex`.
"""
cospan_vectorfield(g::GameCospan) = generate_vectorfield(g.apex)

# --- Structural signature & genuine relabelling-invariant isomorphism ---

"""
    cospan_signature(g::GameCospan) -> NamedTuple

Structural fingerprint of an open game cospan, including compartment count, sorted
transitions, players, decisions, control-link modifiers, cost summaries, and feet.
For relabelling-invariant isomorphism testing across renamed interior compartments,
use [`cospan_isomorphic`](@ref).
"""
function cospan_signature(g::GameCospan)
    states = sort(g.apex.dynamics.states)
    trans = sort(
        [
            (tr.rate, sort(tr.inputs), sort(tr.outputs))
                for tr in g.apex.dynamics.transitions
        ]
    )
    mods = sort([cl.modifier for cl in g.apex.dynamics.control_links])
    cost_summary = sort([(ct.type, ct.weight) for ct in g.apex.costs])
    return (
        nstates = length(states), states = states, transitions = trans,
        nplayers = length(game_players(g.apex)),
        ndecisions = length(g.apex.dynamics.form.decisions),
        control_modifiers = mods, costs = cost_summary,
        left = copy(g.left), right = copy(g.right),
    )
end

function _state_degree_sig(cg::CostGameNet, s::Symbol)
    in_rates = sort([tr.rate for tr in cg.dynamics.transitions if s in tr.inputs])
    out_rates = sort([tr.rate for tr in cg.dynamics.transitions if s in tr.outputs])
    cost_w = sort(
        [
            (ct.type, ct.weight)
                for ct in cg.costs if ct.type != :quadratic_control && ct.target == s
        ]
    )
    return (in_rates, out_rates, cost_w)
end

function _transitions_match(g::GameCospan, h::GameCospan, bij::Dict{Symbol, Symbol})
    tg = sort(
        [
            (
                tr.rate, sort([bij[s] for s in tr.inputs]),
                sort([bij[s] for s in tr.outputs]),
                _rate_law_sig(tr.rate_law, s -> bij[s]),
            )
                for tr in g.apex.dynamics.transitions
        ]
    )
    th = sort(
        [
            (
                tr.rate, sort(tr.inputs), sort(tr.outputs),
                _rate_law_sig(tr.rate_law, identity),
            )
                for tr in h.apex.dynamics.transitions
        ]
    )
    tg == th || return false
    cg = sort(
        [
            (
                ct.type, ct.type == :quadratic_control ? :_ctrl : bij[ct.target],
                ct.weight,
            )
                for ct in g.apex.costs
        ]
    )
    ch = sort(
        [
            (ct.type, ct.type == :quadratic_control ? :_ctrl : ct.target, ct.weight)
                for ct in h.apex.costs
        ]
    )
    return cg == ch
end

"""
    cospan_isomorphic(g::GameCospan, h::GameCospan) -> Bool

True iff there exists a state bijection `ϕ : states(g) → states(h)` preserving both feet
positionally (`ϕ(g.left[i]) == h.left[i]`, `ϕ(g.right[i]) == h.right[i]`), the transition
multiset `(rate, inputs, outputs)`, player/decision/control-link counts and modifiers,
and state-targeted cost terms. Invariant under relabelling of interior compartments.
"""
function cospan_isomorphic(g::GameCospan, h::GameCospan)
    length(g.left) == length(h.left) || return false
    length(g.right) == length(h.right) || return false
    gs = g.apex.dynamics.states
    hs = h.apex.dynamics.states
    length(gs) == length(hs) || return false
    length(g.apex.dynamics.transitions) == length(h.apex.dynamics.transitions) ||
        return false
    length(game_players(g.apex)) == length(game_players(h.apex)) || return false
    length(g.apex.dynamics.form.decisions) == length(h.apex.dynamics.form.decisions) ||
        return false
    sort([cl.modifier for cl in g.apex.dynamics.control_links]) ==
        sort([cl.modifier for cl in h.apex.dynamics.control_links]) || return false
    length(g.apex.costs) == length(h.apex.costs) || return false

    # Anchor bijection on feet
    bij = Dict{Symbol, Symbol}()
    rev = Dict{Symbol, Symbol}()
    for (a, b) in Iterators.flatten((zip(g.left, h.left), zip(g.right, h.right)))
        if haskey(bij, a)
            bij[a] == b || return false
        elseif haskey(rev, b)
            return false
        else
            bij[a] = b
            rev[b] = a
        end
    end

    # Remaining interior states grouped by degree signature
    rem_g = [s for s in gs if !haskey(bij, s)]
    rem_h = [s for s in hs if !haskey(rev, s)]
    sig_g = Dict(s => _state_degree_sig(g.apex, s) for s in rem_g)
    sig_h = Dict(s => _state_degree_sig(h.apex, s) for s in rem_h)

    used_h = Set{Symbol}()
    function _search(idx::Int)
        if idx > length(rem_g)
            return _transitions_match(g, h, bij)
        end
        sg = rem_g[idx]
        target_sig = sig_g[sg]
        for sh in rem_h
            (sh in used_h || sig_h[sh] != target_sig) && continue
            bij[sg] = sh
            push!(used_h, sh)
            if _search(idx + 1)
                return true
            end
            delete!(used_h, sh)
            delete!(bij, sg)
        end
        return false
    end

    return _search(1)
end
