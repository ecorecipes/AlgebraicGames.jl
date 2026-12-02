#=
ACSetGames: Games as Attributed C-Sets (ACSets) using Catlab.jl.

This module defines the game schema using Catlab's `@present` / `@acset_type`
machinery, following the AlgebraicPetri.jl pattern exactly. Games are transparent
database instances that can be queried, composed via structured cospans (`oapply`),
and used to generate dynamics (`vectorfield`).

## Schema hierarchy

    SchPetriNet ⊂ SchGameNet ⊂ SchLabelledGameNet

| Table | Role | AlgebraicPetri analogue |
|-------|------|------------------------|
| S | States (compartments) | Species |
| T | Transitions | Transitions |
| I | Input arcs | Input arcs |
| O | Output arcs | Output arcs |
| P | Players | — (new) |
| D | Decisions | — (new) |
| CL | Control links (decision → transition) | — (new) |
| K | Cost terms | — (new) |
=#

# ============================================================================
# SCHEMA DEFINITION
# ============================================================================

"""
    SchGameNet

Catlab `FreeSchema` extending `SchPetriNet` (`S, T, I, O`) with strategic game-net
tables (`P` players, `D` decisions, `CL` control links, `K` cost terms).
"""
@present SchGameNet(FreeSchema) begin
    # --- Petri net core (same structure as AlgebraicPetri) ---
    S::Ob           # States / compartments
    T::Ob           # Transitions
    I::Ob           # Input arcs (reactants)
    O::Ob           # Output arcs (products)

    it::Hom(I, T)   # input arc → transition
    is::Hom(I, S)   # input arc → state
    ot::Hom(O, T)   # output arc → transition
    os::Hom(O, S)   # output arc → state

    # --- Game-theoretic extension ---
    P::Ob           # Players
    D::Ob           # Decisions (control variables)
    CL::Ob          # Control links (how decisions modify transitions)
    K::Ob           # Cost terms (objective function components)

    dp::Hom(D, P)       # decision → player (who controls it)
    cld::Hom(CL, D)     # control link → decision
    clt::Hom(CL, T)     # control link → transition (what it modifies)
    kp::Hom(K, P)       # cost → player (whose objective)
end

"""
    SchLabelledGameNet

Attributed extension of [`SchGameNet`](@ref) adding compartment/transition/player/decision
labels, transition rates, decision bounds, control modifiers, and cost term weights/types.
"""
@present SchLabelledGameNet <: SchGameNet begin
    Name::AttrType
    Rate::AttrType
    Weight::AttrType
    Bound::AttrType
    CostType::AttrType
    Modifier::AttrType
    Target::AttrType

    sname::Attr(S, Name)        # state label
    tname::Attr(T, Name)        # transition label
    trate::Attr(T, Rate)        # transition rate parameter
    pname::Attr(P, Name)        # player label
    dname::Attr(D, Name)        # decision label
    dlb::Attr(D, Bound)         # decision lower bound
    dub::Attr(D, Bound)         # decision upper bound
    kname::Attr(K, Name)        # cost term label
    kweight::Attr(K, Weight)    # cost weight
    ktype::Attr(K, CostType)    # :linear_state, :quadratic_state, :quadratic_control
    ktarget::Attr(K, Target)    # which state/decision the cost references
    clmod::Attr(CL, Modifier)   # :complement (1-u), :direct (u), :scaling
end

# ============================================================================
# ACSET TYPES
# ============================================================================

"""Abstract supertype for Catlab ACSet game nets based on [`SchLabelledGameNet`](@ref)."""
@abstract_acset_type AbstractGameNet
"""Parametric Catlab ACSet type implementing [`SchLabelledGameNet`](@ref)."""
@acset_type GameNetUntyped(
    SchLabelledGameNet;
    index = [:it, :is, :ot, :os, :dp, :cld, :clt, :kp]
) <:
AbstractGameNet

"""A labelled game net with standard attribute types."""
const GameNetACSet = GameNetUntyped{Symbol, Float64, Float64, Float64, Symbol, Symbol, Symbol}

const OpenGameNetObACSet, OpenGameNetACSet = OpenACSetTypes(GameNetUntyped, :S)
@doc """Structured-cospan object type (feet over states `S`) for [`GameNetUntyped`](@ref).""" OpenGameNetObACSet
@doc """Structured-cospan morphism type (open game net over states `S`) for [`GameNetUntyped`](@ref).""" OpenGameNetACSet

# ============================================================================
# QUERY API (following AlgebraicPetri conventions)
# ============================================================================

"""Number of states."""
ns(g::AbstractGameNet) = nparts(g, :S)
"""Number of transitions."""
nt(g::AbstractGameNet) = nparts(g, :T)
"""Number of players."""
np(g::AbstractGameNet) = nparts(g, :P)
"""Number of decisions."""
nd(g::AbstractGameNet) = nparts(g, :D)
"""Number of control links."""
ncl(g::AbstractGameNet) = nparts(g, :CL)
"""Number of cost terms."""
nk(g::AbstractGameNet) = nparts(g, :K)

"""State names."""
snames(g::AbstractGameNet) = subpart(g, :sname)
"""Transition names."""
tnames(g::AbstractGameNet) = subpart(g, :tname)
"""Player names."""
pnames(g::AbstractGameNet) = subpart(g, :pname)
"""Decision names."""
dnames(g::AbstractGameNet) = subpart(g, :dname)

"""State name by index."""
sname(g::AbstractGameNet, i) = subpart(g, i, :sname)
"""Transition name by index."""
tname(g::AbstractGameNet, i) = subpart(g, i, :tname)
"""Player name by index."""
pname(g::AbstractGameNet, i) = subpart(g, i, :pname)
"""Decision name by index."""
dname(g::AbstractGameNet, i) = subpart(g, i, :dname)
"""Transition rate."""
trate(g::AbstractGameNet, i) = subpart(g, i, :trate)

"""Input states for transition t."""
tinputs(g::AbstractGameNet, t) = subpart(g, incident(g, t, :it), :is)
"""Output states for transition t."""
toutputs(g::AbstractGameNet, t) = subpart(g, incident(g, t, :ot), :os)

"""Decisions for player p."""
pdecisions(g::AbstractGameNet, p) = incident(g, p, :dp)
"""Control links for transition t."""
tcontrols(g::AbstractGameNet, t) = incident(g, t, :clt)
"""Control links for decision d."""
dcontrols(g::AbstractGameNet, d) = incident(g, d, :cld)
"""Costs for player p."""
pcosts(g::AbstractGameNet, p) = incident(g, p, :kp)

"""Player index by name."""
player_idx(g::AbstractGameNet, name::Symbol) = only(incident(g, name, :pname))
"""State index by name."""
state_idx(g::AbstractGameNet, name::Symbol) = only(incident(g, name, :sname))
"""Decision index by name."""
decision_idx(g::AbstractGameNet, name::Symbol) = only(incident(g, name, :dname))
"""Transition index by name."""
transition_idx(g::AbstractGameNet, name::Symbol) = only(incident(g, name, :tname))

# ============================================================================
# CONSTRUCTORS
# ============================================================================

"""
    GameNet(states, transitions...) -> GameNetACSet

Construct a game net from states and transitions, following the AlgebraicPetri
constructor pattern.

# Example
```julia
g = GameNet([:S, :I, :R],
    (:infection, 0.5) => ((:S, :I) => (:I, :I)),
    (:recovery, 0.25) => (:I => :R))
```
"""
function GameNet(states::Vector{Symbol}, transitions::Pair...)
    g = GameNetACSet()
    # Add states
    state_map = Dict{Symbol, Int}()
    for s in states
        idx = add_part!(g, :S; sname = s)
        state_map[s] = idx
    end
    # Add transitions
    for tr_pair in transitions
        (tname_val, rate) = tr_pair.first
        io_pair = tr_pair.second
        ins_raw = io_pair.first
        outs_raw = io_pair.second
        t = add_part!(g, :T; tname = tname_val, trate = Float64(rate))
        inputs = ins_raw isa Symbol ? [ins_raw] : collect(ins_raw)
        outputs = outs_raw isa Symbol ? [outs_raw] : collect(outs_raw)
        for s in inputs
            add_part!(g, :I; it = t, is = state_map[s])
        end
        for s in outputs
            add_part!(g, :O; ot = t, os = state_map[s])
        end
    end
    return g
end

"""
    add_player!(g, name) -> player index

Add a player to the game net.
"""
add_player!(g::AbstractGameNet, name::Symbol) = add_part!(g, :P; pname = name)

"""
    add_game_decision!(g::AbstractGameNet, name, player; lb=0.0, ub=1.0) -> decision index

Add a decision variable controlled by `player` with bounds `[lb, ub]`.
"""
function add_game_decision!(
        g::AbstractGameNet, name::Symbol, player::Symbol;
        lb::Real = 0.0, ub::Real = 1.0
    )
    p = player_idx(g, player)
    return add_part!(g, :D; dname = name, dp = p, dlb = Float64(lb), dub = Float64(ub))
end

"""
    add_control_link!(g, decision, transition; modifier=:complement) -> link index

Link a decision to a transition it modifies. The modifier specifies how:
- `:complement` → factor `(1 - u)` (distancing, lockdown)
- `:direct` / `:scaling` / `:linear` → factor `u` (vaccination rate, effort)
- `:additive` → additive rate term `+u`
"""
function add_control_link!(
        g::AbstractGameNet, decision::Symbol, transition::Symbol;
        modifier::Symbol = :complement
    )
    d = decision_idx(g, decision)
    t = transition_idx(g, transition)
    return add_part!(g, :CL; cld = d, clt = t, clmod = modifier)
end

"""
    add_cost!(g, name, player, type, target, weight) -> cost index

Add a cost term to a player's objective.
"""
function add_cost!(
        g::AbstractGameNet, name::Symbol, player::Symbol,
        type::Symbol, target::Symbol, weight::Real
    )
    p = player_idx(g, player)
    return add_part!(
        g, :K; kname = name, kp = p, kweight = Float64(weight), ktype = type,
        ktarget = target
    )
end

# ============================================================================
# DISPLAY
# ============================================================================

function Base.show(io::IO, ::MIME"text/plain", g::AbstractGameNet)
    println(
        io, "GameNet with $(ns(g)) states, $(nt(g)) transitions, ",
        "$(np(g)) players, $(nd(g)) decisions, $(nk(g)) costs"
    )
    # States
    println(io, "  States: ", join(snames(g), ", "))
    # Transitions
    for t in parts(g, :T)
        ins = [sname(g, s) for s in tinputs(g, t)]
        outs = [sname(g, s) for s in toutputs(g, t)]
        # Control modifiers
        cls = tcontrols(g, t)
        mods = String[]
        for cl in cls
            d = subpart(g, cl, :cld)
            mod = subpart(g, cl, :clmod)
            dn = dname(g, d)
            push!(mods, mod == :complement ? "(1-$dn)" : "($dn)")
        end
        mod_str = isempty(mods) ? "" : " × " * join(mods, " × ")
        println(
            io, "  $(tname(g, t)): $(join(ins, " + ")) → $(join(outs, " + "))",
            "  [rate=$(trate(g, t))$mod_str]"
        )
    end
    # Players
    for p in parts(g, :P)
        pn = pname(g, p)
        decs = pdecisions(g, p)
        costs_p = pcosts(g, p)
        println(io, "  Player :$pn")
        for d in decs
            dn = dname(g, d)
            lb = subpart(g, d, :dlb)
            ub = subpart(g, d, :dub)
            # Which transitions does this decision control?
            cls = dcontrols(g, d)
            trans = [tname(g, subpart(g, cl, :clt)) for cl in cls]
            println(io, "    Decision :$dn ∈ [$lb, $ub] modifies $(join(trans, ", "))")
        end
        for k in costs_p
            kn = subpart(g, k, :kname)
            kw = subpart(g, k, :kweight)
            kt = subpart(g, k, :ktype)
            ktg = subpart(g, k, :ktarget)
            println(io, "    Cost :$kn = $(kw)·$(kt)($ktg)")
        end
    end
    return
end

# ============================================================================
# CODE GENERATION: vectorfield from ACSet
# ============================================================================

"""
    vectorfield(g::AbstractGameNet) -> Function

Generate ODE dynamics `(m, u, t) -> dm` from the game ACSet.
Follows the AlgebraicPetri `vectorfield()` pattern exactly.

For each transition: `rate × ∏ control_modifiers × ∏ input_states`.
"""
function acset_vectorfield(g::AbstractGameNet)
    n = ns(g)
    decision_order = collect(parts(g, :D))
    decision_index = Dict(d => idx for (idx, d) in enumerate(decision_order))
    return (m, u, t) -> begin
        length(u) == length(decision_order) ||
            throw(DimensionMismatch("Expected $(length(decision_order)) decision values, got $(length(u))"))
        dm = zeros(n)
        for t_idx in parts(g, :T)
            rate = trate(g, t_idx)
            # Control modifiers
            for cl in tcontrols(g, t_idx)
                d = subpart(g, cl, :cld)
                mod = subpart(g, cl, :clmod)
                if mod == :complement
                    rate *= (1 - u[decision_index[d]])
                elseif mod == :direct || mod == :scaling
                    rate *= u[decision_index[d]]
                end
            end
            # Mass action: multiply by input states
            for i_arc in incident(g, t_idx, :it)
                s = subpart(g, i_arc, :is)
                rate *= m[s]
            end
            # Stoichiometry: subtract inputs, add outputs
            for i_arc in incident(g, t_idx, :it)
                dm[subpart(g, i_arc, :is)] -= rate
            end
            for o_arc in incident(g, t_idx, :ot)
                dm[subpart(g, o_arc, :os)] += rate
            end
        end
        dm
    end
end

"""
    running_cost(g, player_name) -> Function

Generate running cost `(m, u, t) -> scalar` for a player from the ACSet.
"""
function acset_running_cost(g::AbstractGameNet, player::Symbol)
    p = player_idx(g, player)
    decision_order = collect(parts(g, :D))
    decision_index = Dict(d => idx for (idx, d) in enumerate(decision_order))
    return (m, u, t) -> begin
        length(u) == length(decision_order) ||
            throw(DimensionMismatch("Expected $(length(decision_order)) decision values, got $(length(u))"))
        cost = 0.0
        for k in pcosts(g, p)
            kw = subpart(g, k, :kweight)
            kt = subpart(g, k, :ktype)
            ktg = subpart(g, k, :ktarget)
            if kt == :linear_state
                cost += kw * m[state_idx(g, ktg)]
            elseif kt == :quadratic_state
                cost += 0.5 * kw * m[state_idx(g, ktg)]^2
            elseif kt == :quadratic_control
                cost += 0.5 * kw * u[decision_index[decision_idx(g, ktg)]]^2
            end
        end
        cost
    end
end

# ============================================================================
# BRIDGE: ACSet → EpiGameNet (for solver integration)
# ============================================================================

"""
    to_epi_game_net(g::AbstractGameNet) -> EpiGameNet

Convert an ACSet game net to an EpiGameNet for use with the existing
MFG solvers (`to_mfg_problem`, `to_stackelberg`).
"""
function to_epi_game_net(g::AbstractGameNet)
    eg = EpiGameNet(collect(snames(g)))
    # Transitions
    for t in parts(g, :T)
        ins = [sname(g, s) for s in tinputs(g, t)]
        outs = [sname(g, s) for s in toutputs(g, t)]
        push!(eg.transitions, Transition(tname(g, t), trate(g, t), ins, outs))
    end
    # Players
    eg.players = collect(pnames(g))
    # Controls (from decisions + control links)
    for d in parts(g, :D)
        dn = dname(g, d)
        pn = pname(g, subpart(g, d, :dp))
        lb = subpart(g, d, :dlb)
        ub = subpart(g, d, :dub)
        # Find which transition this decision controls
        cls = dcontrols(g, d)
        for cl in cls
            tn = tname(g, subpart(g, cl, :clt))
            add_control!(eg, dn, pn, tn; lb = lb, ub = ub, modifier = subpart(g, cl, :clmod))
        end
    end
    # Costs
    for k in parts(g, :K)
        pn = pname(g, subpart(g, k, :kp))
        push!(
            eg.costs,
            CostTerm(
                subpart(g, k, :kname), pn,
                subpart(g, k, :ktype), subpart(g, k, :ktarget),
                subpart(g, k, :kweight)
            )
        )
    end
    return eg
end

"""
    to_mfg_problem(g::AbstractGameNet; T, Δt, type=:nash, player=nothing) -> MFGProblem

Generate an MFGProblem from the game ACSet by converting to EpiGameNet.
"""
function acset_to_mfg_problem(
        g::AbstractGameNet, initial::AbstractDict{Symbol, <:Real};
        T::Float64, Δt::Float64,
        type::Symbol = :nash, player::Union{Symbol, Nothing} = nothing
    )
    eg = to_epi_game_net(g)
    eg.initial = Dict{Symbol, Float64}(k => Float64(v) for (k, v) in initial)
    return to_mfg_problem(eg; T, Δt, type, player)
end

# ============================================================================
# STANDARD GAME CONSTRUCTORS (ACSet versions)
# ============================================================================

"""
    SIRGameNet(; β, γ) -> GameNetACSet

SIR Petri net as a game ACSet (no players yet).
"""
function SIRGameNet(; β = 0.5, γ = 0.25)
    return GameNet(
        [:S, :I, :R],
        (:infection, β) => ((:S, :I) => (:I, :I)),
        (:recovery, γ) => (:I => :R)
    )
end

"""
    NashNPIGameNet(; β, γ, c_I, c_u) -> GameNetACSet

SIR + individual distancing player as a game ACSet.
"""
function NashNPIGameNet(; β = 0.5, γ = 0.25, c_I = 1.0, c_u = 2.0)
    g = SIRGameNet(; β = β, γ = γ)
    add_player!(g, :individual)
    add_decision!(g, :u, :individual; lb = 0.0, ub = 1.0)
    add_control_link!(g, :u, :infection; modifier = :complement)
    add_cost!(g, :infection_cost, :individual, :linear_state, :I, c_I)
    add_cost!(g, :distancing_cost, :individual, :quadratic_control, :u, c_u)
    return g
end

"""
    StackelbergNPIGameNet(; β, γ, c_I, c_u, c_inf, c_lam) -> GameNetACSet

SIR + individual + regulator as a game ACSet.
Built by adding a leader to the Nash game — the categorical composition.
"""
function StackelbergNPIGameNet(;
        β = 0.5, γ = 0.25, c_I = 1.0, c_u = 2.0,
        c_inf = 5.0, c_lam = 0.5
    )
    g = NashNPIGameNet(; β = β, γ = γ, c_I = c_I, c_u = c_u)
    # Compose: add leader
    add_player!(g, :regulator)
    add_decision!(g, :λ, :regulator; lb = 0.0, ub = 0.5)
    add_control_link!(g, :λ, :infection; modifier = :complement)
    add_cost!(g, :reg_infection, :regulator, :quadratic_state, :I, c_inf)
    add_cost!(g, :lockdown_cost, :regulator, :quadratic_control, :λ, c_lam)
    return g
end
