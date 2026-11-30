#=
Stratification: building heterogeneous game nets by **typed pullback**, the
AlgebraicPetri-style stratification the README only gestured at.

A `TypedGameNet` is a game net `G` together with a typing `τ : compartments(G) → T`
into a type system `T`. Given a base disease model and a "stratification object"
both typed over `T`, the stratified model is the **pullback** `G ×_T A`: its
compartments are the type-compatible pairs `{(c, a) : τ_G(c) = τ_A(a)}` (the
fibered product), and its transitions are obtained by replicating the base
transitions across the matching strata.

The headline payoff: the six-group strategic-vaccination model — which we
previously *hardcoded* — is recovered as `stratify(SIR-with-vaccination, groups)`,
i.e. as SIR pulled back over the health-state type system against a six-group
demographic object. Adding an axis (age, geography) is then another factor in the
pullback, not new solver code.

The pullback's universal property is proved in `proofs/.../Stratification.lean`.
=#

"""
    TypedGameNet

A game net `net` with a typing `τ` assigning a type (a `Symbol` in the type
system) to each compartment.
"""
struct TypedGameNet
    net::CostGameNet
    τ::Dict{Symbol,Symbol}
end

"""
    typed_game_net(net; types) -> TypedGameNet

Type a game net. `types` is either a `Dict{Symbol,Symbol}` (compartment → type)
or a function `compartment -> type`. Every compartment must receive a type.
"""
function typed_game_net(net::CostGameNet; types)
    τ = types isa AbstractDict ? Dict{Symbol,Symbol}(types) :
        Dict{Symbol,Symbol}(s => types(s) for s in net.dynamics.states)
    for s in net.dynamics.states
        haskey(τ, s) ||
            throw(InvalidGameNetError("compartment `$s` is untyped in typed_game_net"))
    end
    return TypedGameNet(net, τ)
end

"""Type of compartment `s` in the typed net."""
type_of(G::TypedGameNet, s::Symbol) = G.τ[s]

"""
    pullback_states(G::TypedGameNet, A::TypedGameNet) -> Vector{Tuple{Symbol,Symbol}}

The **pullback of compartment sets** over the shared type system: the fibered
product `{(c, a) : τ_G(c) = τ_A(a)}`. The two projections are `first` and `second`.
This is the genuine limit underlying stratification (a *product* only when every
compartment shares one type).
"""
function pullback_states(G::TypedGameNet, A::TypedGameNet)
    return vec([(cG, cA)
                for cG in G.net.dynamics.states, cA in A.net.dynamics.states
                if G.τ[cG] == A.τ[cA]])
end

"""
    stratify_game_net(base::CostGameNet, groups; rate, init, cost_weight, label=(x,g)->Symbol(g,:_,x)) -> CostGameNet

Diagonal (within-group) stratification of `base` over `groups`. Categorically the
pullback of `base` (compartments typed by their own health state) against the
demographic object `(health types) × groups` over the health-type system: the
compartment set is the fibered product `base.states × groups`, and each base
transition is replicated within each group.

- `rate(transition_name, group) -> Float64` gives the (possibly group-specific)
  rate of each stratified transition (default: the base rate).
- `init(state, group) -> Float64` gives stratified initial conditions.
- `cost_weight(cost_term, group) -> Float64` gives group-specific cost weights
  (default: `cost_term.weight`).
- `label(state_or_part, group) -> Symbol` names stratified parts (default `g_part`).
"""
function stratify_game_net(base::CostGameNet, groups::Vector{Symbol};
                           rate=(trname, g) -> _base_rate(base, trname),
                           init=(s, g) -> get(base.dynamics.initial, s, 0.0),
                           cost_weight=(ct, g) -> ct.weight,
                           label=(x, g) -> Symbol(g, :_, x))
    L(x, g) = label(x, g)
    states = [L(s, g) for g in groups for s in base.dynamics.states]
    dg = DynamicGameNet(states)
    for g in groups
        for p in game_players(base)
            add_player!(dg, L(p, g))
        end
        for tr in base.dynamics.transitions
            r_val = Float64(rate(tr.name, g))
            add_transition!(dg, L(tr.name, g), r_val,
                            [L(s, g) for s in tr.inputs], [L(s, g) for s in tr.outputs])
        end
        for d in base.dynamics.form.decisions
            add_game_decision!(dg, L(d.name, g), L(d.player, g);
                               observes=[L(o, g) for o in d.observes],
                               actions=copy(d.actions))
        end
        for cl in base.dynamics.control_links
            add_control_link!(dg, L(cl.decision, g), L(cl.transition, g);
                              modifier=cl.modifier)
        end
        for s in base.dynamics.states
            dg.initial[L(s, g)] = Float64(init(s, g))
        end
    end
    cg = CostGameNet(dg)
    for g in groups, ct in base.costs
        add_cost!(cg, L(ct.name, g), L(ct.player, g), ct.type, L(ct.target, g),
                  Float64(cost_weight(ct, g)))
    end
    return cg
end

# Unexported compatibility alias (avoids export clash with CBN/CID/CPD/IPM/MCM `stratify`)
const stratify = stratify_game_net

function _base_rate(base::CostGameNet, trname::Symbol)
    return base.dynamics.transitions[findfirst(t -> t.name == trname,
                                               base.dynamics.transitions)].rate
end

"""
    strategic_vaccination_stratified(model::StrategicVaccinationMFG;
                                     labels=[:g1,…,:gK]) -> CostGameNet

Recover the multi-population strategic-vaccination local game net by stratifying a
single-group SIR-with-vaccination(-and-waning) base over the `K` demographic groups,
preserving per-group rates, waning transitions (whenever any group has `η[k] > 0`),
initial conditions, and per-group infection cost weights `c_I[k]`.
"""
function strategic_vaccination_stratified(model::StrategicVaccinationMFG;
                                          labels::Vector{Symbol}=[Symbol(:g, k)
                                                                  for k in 1:(model.K)])
    has_waning = any(>(0.0), model.η)
    base = strategic_vaccination_game_net(;
                                          β=model.β[1], λI=_alphabar_I(model, 1),
                                          κ=model.κ[1], γ=model.γ[1],
                                          c_I=model.c_I[1],
                                          η=(has_waning ? max(model.η[1], 1e-12) : 0.0),
                                          w=model.w[1, 1], m=model.m[1], S0=model.π0[1, 1],
                                          I0=model.π0[1, 2])
    gindex = Dict(labels[k] => k for k in 1:(model.K))
    function rate(trname, g)
        k = gindex[g]
        if trname == :infection
            model.β[k] * model.w[k, k] * _alphabar_I(model, k) * model.m[k]
        elseif trname == :vaccinate
            model.κ[k]
        elseif trname == :recovery
            model.γ[k]
        elseif trname == :waning
            model.η[k]
        else
            _base_rate(base, trname)
        end
    end
    function init(s, g)
        return s == :S ? model.π0[gindex[g], 1] :
               s == :I ? model.π0[gindex[g], 2] : model.π0[gindex[g], 3]
    end
    cost_weight(ct, g) = ct.name == :infection_cost ? model.c_I[gindex[g]] : ct.weight
    return stratify_game_net(base, labels; rate=rate, init=init, cost_weight=cost_weight)
end
