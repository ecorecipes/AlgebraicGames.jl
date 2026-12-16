#=
CategoricalGames: A general category-theoretic framework for games.

# Categorical foundations

A **game** is a morphism in a symmetric monoidal category whose objects are
**arenas** (typed interfaces) and whose morphisms are **open games** (strategic
interactions with boundary). The key structures:

## 1. Arena (Object)

An arena A = (A⁺, A⁻) pairs a forward type A⁺ (observations/states flowing
right) with a backward type A⁻ (utilities/costates flowing left). This is
an object in the category **Lens** (or more generally **Optic**).

In the polynomial functor perspective: A = Σ_{a ∈ A⁺} y^{A⁻} — each
position a has a set of responses A⁻.

## 2. Open Game (Morphism)

An open game G: (X, S) → (Y, R) consists of:
- Σ_G: strategy set (one strategy per player/decision)
- play: Σ → Lens(X,S,Y,R)  — given strategies, produce a bidirectional map
- equil: Σ × Context → Bool — equilibrium predicate

Composition:
- Sequential (;): leader-follower / time stepping / Stackelberg
- Parallel (⊗): simultaneous moves / multi-group / graphon
- Trace (feedback): mean field coupling / fixed-point equilibrium

## 3. Schema levels

We define a hierarchy of ACSet schemas, each extending the previous:

  SchArena ⊂ SchGameForm ⊂ SchOpenGameNet ⊂ SchDynamicGameNet ⊂ SchCostGameNet

| Schema | What it adds | Models |
|--------|-------------|--------|
| SchArena | Typed ports (forward/backward) | Wire types for composition |
| SchGameForm | Players, decisions, actions | Normal-form games |
| SchOpenGameNet | Boundary ports for composition | Open games, wiring diagrams |
| SchDynamicGameNet | States, transitions (Petri net) | MFG, dynamic games |
| SchCostGameNet | Cost terms, control modifiers | Optimization, welfare |

Each level is a schema extension (via Catlab's `<:` or manual inclusion),
so a CostGameNet IS-A DynamicGameNet IS-A OpenGameNet IS-A GameForm.

## 4. Connection to existing abstractions

| This framework | Ghani-Hedges | AlgebraicPetri | AlgebraicGames.jl |
|---------------|-------------|----------------|-------------------|
| Arena | (X, S) object | Species set | Lens type params |
| Game morphism | OpenGame | Petri net morphism | OpenGame struct |
| Decision | dependentDecision | — | decision() |
| Transition | — | Transition | Transition struct |
| Control | — | — | Control struct |
| Composition | >>>, &&& | oapply | compose_seq/par |
| Equilibrium | best response | — | check_equilibrium |
=#

# ============================================================================
# LEVEL 0: ARENA — the object type for game categories
# ============================================================================

"""
    Arena

An arena (also called an interface or polynomial position) pairs a forward
type with a backward type. It is the object type in the game category.

- `fwd`: labels/types flowing forward (observations, states, actions)
- `bwd`: labels/types flowing backward (utilities, costates, payoffs)

Arenas compose:
- Sequentially: A;B connects A.fwd_out to B.fwd_in
- In parallel: A⊗B pairs their ports
"""
struct Arena
    fwd::Vector{Symbol}   # forward port labels
    bwd::Vector{Symbol}   # backward port labels
end

Arena() = Arena(Symbol[], Symbol[])
Arena(fwd::Symbol, bwd::Symbol) = Arena([fwd], [bwd])
Base.:(==)(a::Arena, b::Arena) = a.fwd == b.fwd && a.bwd == b.bwd
Base.hash(a::Arena, h::UInt) = hash(a.fwd, hash(a.bwd, hash(:Arena, h)))

"""Tensor product of arenas: pair all ports."""
function tensor(a1::Arena, a2::Arena)
    return Arena(vcat(a1.fwd, a2.fwd), vcat(a1.bwd, a2.bwd))
end

"""Tensor product of arenas."""
(⊗)(a1::Arena, a2::Arena) = tensor(a1, a2)

"""Monoidal unit object for arenas."""
𝟙(::Type{Arena}) = unit_arena()

"""The unit arena (no ports)."""
unit_arena() = Arena()

Base.show(io::IO, a::Arena) = print(
    io,
    "($(join(a.fwd, ","))  →  $(join(a.bwd, ",")))"
)

# ============================================================================
# LEVEL 1: GAME FORM — the minimal game structure
# ============================================================================

"""
    GameForm

The structural skeleton of a game: players, decision nodes, and
the information/action structure connecting them. No dynamics, no costs —
just WHO decides WHAT given WHICH information.

This is the game-theoretic analogue of a Petri net schema: it captures
structure without numerical content.

# Components
- `players`: named agents
- `decisions`: named decision points, each owned by a player
- `actions`: named actions available at each decision point
- `observations`: information edges (which decision observes which output)
- `outcomes`: named outcome nodes
- `payoff_edges`: which outcomes affect which player's payoff
"""
struct GameForm
    # Players
    players::Vector{Symbol}

    # Decision nodes: (name, player, domain_arena, codomain_arena)
    decisions::Vector{
        @NamedTuple{
            name::Symbol, player::Symbol,
            observes::Vector{Symbol},
            actions::Vector{Symbol},
        }
    }

    # Outcome/payoff structure: (name, depends_on, affects_player)
    payoffs::Vector{
        @NamedTuple{
            name::Symbol, player::Symbol,
            depends_on::Vector{Symbol},
        }
    }
end

function GameForm()
    return GameForm(
        Symbol[],
        @NamedTuple{
            name::Symbol, player::Symbol, observes::Vector{Symbol},
            actions::Vector{Symbol},
        }[],
        @NamedTuple{name::Symbol, player::Symbol, depends_on::Vector{Symbol}}[]
    )
end

function add_player!(gf::GameForm, name::Symbol)
    push!(gf.players, name)
    return gf
end

"""
    add_game_decision!(gf, name, player; observes=Symbol[], actions=Symbol[])

Add a decision node owned by `player` observing `observes` with available `actions`.
"""
function add_game_decision!(
        gf::GameForm, name::Symbol, player::Symbol;
        observes::Vector{Symbol} = Symbol[],
        actions::Vector{Symbol} = Symbol[]
    )
    push!(gf.decisions, (name = name, player = player, observes = observes, actions = actions))
    return gf
end

# Unexported compatibility alias (avoids export clash with InfluenceDiagrams/CID `add_decision!`)
const add_decision! = add_game_decision!

"""
    add_payoff!(gf, name, player; depends_on=Symbol[])

Add an outcome/payoff node for `player` depending on `depends_on`.
"""
function add_payoff!(
        gf::GameForm, name::Symbol, player::Symbol;
        depends_on::Vector{Symbol} = Symbol[]
    )
    push!(gf.payoffs, (name = name, player = player, depends_on = depends_on))
    return gf
end

"""The arena (interface) of a game form: what types flow on its boundary."""
function arena(gf::GameForm)
    fwd = Symbol[]
    bwd = Symbol[]
    for d in gf.decisions
        append!(fwd, d.observes)
        append!(fwd, d.actions)
    end
    for p in gf.payoffs
        push!(bwd, p.name)
    end
    return Arena(unique(fwd), unique(bwd))
end

# Information structure queries
"""Players in the game."""
game_players(gf::GameForm) = gf.players
"""Decisions belonging to a player."""
player_decisions(gf::GameForm, p::Symbol) = filter(d -> d.player == p, gf.decisions)
"""All actions available to a player."""
function player_actions(gf::GameForm, p::Symbol)
    decs = player_decisions(gf, p)
    isempty(decs) && return Symbol[]
    return reduce(vcat, (d.actions for d in decs))
end

function Base.show(io::IO, gf::GameForm)
    println(
        io,
        "GameForm with $(length(gf.players)) players, $(length(gf.decisions)) decisions"
    )
    for p in gf.players
        decs = player_decisions(gf, p)
        pays = filter(py -> py.player == p, gf.payoffs)
        println(io, "  Player :$p")
        for d in decs
            obs = isempty(d.observes) ? "nothing" : join(d.observes, ", ")
            acts = isempty(d.actions) ? "?" : join(d.actions, ", ")
            println(io, "    Decision :$(d.name): observes ($obs), chooses from {$acts}")
        end
        for py in pays
            deps = isempty(py.depends_on) ? "all" : join(py.depends_on, ", ")
            println(io, "    Payoff :$(py.name): depends on ($deps)")
        end
    end
    return
end

# ============================================================================
# LEVEL 2: OPEN GAME NET — composable game with boundary
# ============================================================================

"""
    OpenGameNet

A game form with explicit boundary ports for composition. The boundary
specifies which variables are exposed for wiring to other games.

This is the game-theoretic analogue of an Open Petri Net: the game has
an interior (players, decisions) and a boundary (shared variables).

Composition via `compose_games` glues two OpenGameNets at shared boundary
variables, analogous to `oapply` for Petri nets.

# Boundary structure
- `exposed_fwd`: forward variables visible to the outside (states, observations)
- `exposed_bwd`: backward variables visible to the outside (payoff signals)
"""
struct OpenGameNet
    form::GameForm
    exposed_fwd::Vector{Symbol}   # forward boundary ports
    exposed_bwd::Vector{Symbol}   # backward boundary ports
end

"""Expose all variables on the boundary (fully open game)."""
OpenGameNet(gf::GameForm) = begin
    a = arena(gf)
    OpenGameNet(gf, a.fwd, a.bwd)
end

"""The boundary arena of an open game net."""
boundary(ogn::OpenGameNet) = Arena(ogn.exposed_fwd, ogn.exposed_bwd)

function Base.show(io::IO, ogn::OpenGameNet)
    println(io, "OpenGameNet")
    println(io, "  Boundary: $(boundary(ogn))")
    print(io, "  Interior: ")
    return show(io, ogn.form)
end

# ============================================================================
# LEVEL 3: DYNAMIC GAME NET — adds state dynamics (Petri net layer)
# ============================================================================

"""
    DynamicTransition(name, rate, inputs, outputs; rate_law = MassActionRate())

A state transition in a [`DynamicGameNet`](@ref), supporting both polynomial mass-action
kinetics ([`MassActionRate`](@ref), default) and non-polynomial saturating rate laws
([`HollingTypeIIRate`](@ref), [`CustomRateLaw`](@ref)).
"""
struct DynamicTransition
    name::Symbol
    rate::Float64
    inputs::Vector{Symbol}    # consumed states
    outputs::Vector{Symbol}   # produced states
    rate_law::AbstractRateLaw
end

function DynamicTransition(
        name::Symbol, rate::Real, inputs::Vector{Symbol}, outputs::Vector{Symbol};
        rate_law::AbstractRateLaw = MassActionRate()
    )
    return DynamicTransition(name, Float64(rate), inputs, outputs, rate_law)
end

"""
    ControlLink

A link between a decision and a transition: the decision's action
multiplicatively modifies the transition rate.

The `modifier` field specifies HOW the control enters:
- `:complement` → factor `(1 - u)` (default: distancing, lockdown)
- `:direct` → factor `u` (vaccination rate, treatment intensity)
- `:scaling` → factor `u` as a direct scaling
"""
struct ControlLink
    decision::Symbol    # which decision node
    transition::Symbol  # which transition it modifies
    modifier::Symbol    # :complement, :direct, :scaling
end

"""
    DynamicGameNet

A game with state dynamics: extends GameForm with a Petri net layer
(states, transitions) and control links (how decisions affect dynamics).

This is the general version of `EpiGameNet` — it works for any
compartmental model, not just SIR.

# Components (inherited from GameForm)
- players, decisions, payoffs

# Components (new — dynamics layer)
- `states`: named state variables (compartments)
- `transitions`: Petri net transitions with rates
- `control_links`: how decisions modify transitions
- `initial`: initial conditions
"""
struct DynamicGameNet
    # Game structure
    form::GameForm

    # Dynamic structure (Petri net)
    states::Vector{Symbol}
    transitions::Vector{DynamicTransition}
    control_links::Vector{ControlLink}

    # Initial conditions
    initial::Dict{Symbol, Float64}
end

function DynamicGameNet(states::Vector{Symbol})
    return DynamicGameNet(
        GameForm(), states, DynamicTransition[], ControlLink[],
        Dict{Symbol, Float64}()
    )
end

# --- Mutation API ---

add_player!(dg::DynamicGameNet, name::Symbol) = (add_player!(dg.form, name); dg)

function add_game_decision!(
        dg::DynamicGameNet, name::Symbol, player::Symbol;
        observes::Vector{Symbol} = Symbol[],
        actions::Vector{Symbol} = Symbol[]
    )
    add_game_decision!(dg.form, name, player; observes, actions)
    return dg
end

function add_transition!(
        dg::DynamicGameNet, name::Symbol, rate::Real,
        inputs::Vector{Symbol}, outputs::Vector{Symbol};
        rate_law::AbstractRateLaw = MassActionRate()
    )
    push!(dg.transitions, DynamicTransition(name, Float64(rate), inputs, outputs, rate_law))
    return dg
end

function add_holling_transition!(
        dg::DynamicGameNet, name::Symbol, rate::Real,
        inputs::Vector{Symbol}, outputs::Vector{Symbol};
        half_saturation::Real,
        saturating_state::Symbol = isempty(inputs) ?
            throw(InvalidGameNetError("saturating_state must be specified when inputs is empty")) :
            first(inputs),
        hill_exponent::Real = 1.0
    )
    law = HollingTypeIIRate(half_saturation, saturating_state; hill_exponent)
    return add_transition!(dg, name, rate, inputs, outputs; rate_law = law)
end

function add_control_link!(
        dg::DynamicGameNet, decision::Symbol,
        transition::Symbol; modifier::Symbol = :complement
    )
    push!(dg.control_links, ControlLink(decision, transition, modifier))
    return dg
end

function add_payoff!(
        dg::DynamicGameNet, name::Symbol, player::Symbol;
        depends_on::Vector{Symbol} = Symbol[]
    )
    add_payoff!(dg.form, name, player; depends_on)
    return dg
end

function set_initial!(dg::DynamicGameNet, state::Symbol, value::Real)
    dg.initial[state] = Float64(value)
    return dg
end

# --- Queries ---

"""Number of states (compartments) in a [`DynamicGameNet`](@ref) or [`CostGameNet`](@ref)."""
ngame_states(dg::DynamicGameNet) = length(dg.states)
"""Index of state `s` in a [`DynamicGameNet`](@ref) or [`CostGameNet`](@ref) (or `nothing`)."""
game_state_index(dg::DynamicGameNet, s::Symbol) = findfirst(==(s), dg.states)
# Unexported compatibility aliases (avoid export clashes with BN/ID/FK/MC `nstates`/`state_index`)
const nstates = ngame_states
const state_index = game_state_index
game_players(dg::DynamicGameNet) = game_players(dg.form)

"""Controls modifying a given transition."""
function transition_controls(dg::DynamicGameNet, t::Symbol)
    return filter(cl -> cl.transition == t, dg.control_links)
end

"""Transitions whose inputs include a given state."""
function outgoing_transitions(dg::DynamicGameNet, s::Symbol)
    return filter(tr -> s ∈ tr.inputs, dg.transitions)
end

"""Decisions belonging to a player."""
function player_decisions(dg::DynamicGameNet, p::Symbol)
    return player_decisions(dg.form, p)
end

"""All decision names."""
all_decisions(dg::DynamicGameNet) = [d.name for d in dg.form.decisions]

"""Decision index (for mapping to control vector)."""
decision_index(dg::DynamicGameNet, d::Symbol) = findfirst(
    x -> x.name == d,
    dg.form.decisions
)

function Base.show(io::IO, dg::DynamicGameNet)
    println(io, "DynamicGameNet")
    println(io, "  States ($(nstates(dg))): ", join(dg.states, ", "))
    println(io, "  Transitions ($(length(dg.transitions))):")
    for tr in dg.transitions
        ctrls = transition_controls(dg, tr.name)
        ctrl_str = join(
            [
                "($(cl.modifier == :complement ? "1-" : "")$(cl.decision))"
                    for cl in ctrls
            ], " × "
        )
        mod_str = isempty(ctrl_str) ? "" : " × $ctrl_str"
        println(
            io,
            "    $(tr.name): $(join(tr.inputs, " + ")) → $(join(tr.outputs, " + "))",
            "  [rate=$(tr.rate)$mod_str$(_rate_law_label(tr.rate_law))]"
        )
    end
    show(io, dg.form)
    return if !isempty(dg.initial)
        println(
            io, "  Initial: ",
            join(
                [
                    "$k=$(round(v, digits = 4))"
                        for (k, v) in sort(collect(dg.initial); by = first)
                ], ", "
            )
        )
    end
end

# ============================================================================
# LEVEL 4: COST GAME NET — adds cost/objective functions
# ============================================================================

"""
    CostTerm

A term in a player's objective function.

Types:
- `:linear_state` — `weight · m_target` (e.g., infection cost c_I · m_I)
- `:quadratic_state` — `weight/2 · m_target²` (e.g., regulator's c_inf/2 · m_I²)
- `:quadratic_control` — `weight/2 · u²` (e.g., distancing cost c_u/2 · u²)
- `:terminal_state` — `weight · m_target(T)` (terminal cost)
"""
struct GameCostTerm
    name::Symbol
    player::Symbol
    type::Symbol        # :linear_state, :quadratic_state, :quadratic_control, :terminal_state
    target::Symbol      # state or decision name
    weight::Float64
end

"""
    CostGameNet

The complete game with dynamics AND cost structure. This is the most general
schema: it contains everything needed to generate solvers for Nash MFG,
social optimum, Stackelberg, and other equilibrium concepts.

This generalizes `EpiGameNet` to arbitrary compartmental game models.
"""
struct CostGameNet
    dynamics::DynamicGameNet
    costs::Vector{GameCostTerm}
end

CostGameNet(dg::DynamicGameNet) = CostGameNet(dg, GameCostTerm[])

function add_cost!(
        cg::CostGameNet, name::Symbol, player::Symbol,
        type::Symbol, target::Symbol, weight::Real
    )
    push!(cg.costs, GameCostTerm(name, player, type, target, Float64(weight)))
    return cg
end

# Delegate dynamics queries
ngame_states(cg::CostGameNet) = ngame_states(cg.dynamics)
game_state_index(cg::CostGameNet, s::Symbol) = game_state_index(cg.dynamics, s)
game_players(cg::CostGameNet) = game_players(cg.dynamics)
player_decisions(cg::CostGameNet, p::Symbol) = player_decisions(cg.dynamics, p)
all_decisions(cg::CostGameNet) = all_decisions(cg.dynamics)
decision_index(cg::CostGameNet, d::Symbol) = decision_index(cg.dynamics, d)
transition_controls(cg::CostGameNet, t::Symbol) = transition_controls(cg.dynamics, t)
outgoing_transitions(cg::CostGameNet, s::Symbol) = outgoing_transitions(cg.dynamics, s)

"""Cost terms for a given player."""
player_costs(cg::CostGameNet, p::Symbol) = filter(c -> c.player == p, cg.costs)

function Base.show(io::IO, cg::CostGameNet)
    show(io, cg.dynamics)
    println(io, "  Cost terms ($(length(cg.costs))):")
    for p in game_players(cg)
        pcs = player_costs(cg, p)
        isempty(pcs) && continue
        println(
            io, "    :$p objective: ",
            join(["$(c.weight)·$(c.type)($(c.target))" for c in pcs], " + ")
        )
    end
    return
end

# ============================================================================
# COMPOSITION: Building complex games from simpler ones
# ============================================================================

_prefixed(prefix::Symbol, name::Symbol) = Symbol(prefix, :_, name)

function _fresh_sym(base::Symbol, used::Set{Symbol})
    nm = base
    k = 1
    while nm in used
        k += 1
        nm = Symbol(base, :_, k)
    end
    push!(used, nm)
    return nm
end

function _rename_target(
        target::Symbol, state_map::Dict{Symbol, Symbol},
        decision_map::Dict{Symbol, Symbol}
    )
    return if haskey(decision_map, target)
        decision_map[target]
    else
        get(state_map, target, target)
    end
end

"""
    compose_games_sequential(g1::CostGameNet, g2::CostGameNet) -> CostGameNet

Sequential composition: `g1`'s output states feed into `g2`'s input states by merging
shared state names while disambiguating colliding transition, decision, and cost names.
For pushout-based composition over explicit feet, see [`compose_cospan`](@ref).
"""
function compose_games_sequential(g1::CostGameNet, g2::CostGameNet)
    all_states = unique(vcat(g1.dynamics.states, g2.dynamics.states))
    dg = DynamicGameNet(all_states)

    for p in unique(vcat(game_players(g1), game_players(g2)))
        add_player!(dg, p)
    end

    transition_names = Set(t.name for t in g1.dynamics.transitions)
    decision_names = Set(all_decisions(g1))
    cost_names = Set(c.name for c in g1.costs)
    state_map_2 = Dict{Symbol, Symbol}()
    transition_map_2 = Dict{Symbol, Symbol}()
    decision_map_2 = Dict{Symbol, Symbol}()

    for tr in g1.dynamics.transitions
        add_transition!(dg, tr.name, tr.rate, tr.inputs, tr.outputs; rate_law = tr.rate_law)
    end
    for tr in g2.dynamics.transitions
        name = _fresh_sym(tr.name, transition_names)
        transition_map_2[tr.name] = name
        add_transition!(dg, name, tr.rate, tr.inputs, tr.outputs; rate_law = tr.rate_law)
    end

    for d in g1.dynamics.form.decisions
        add_game_decision!(dg, d.name, d.player; observes = d.observes, actions = d.actions)
    end
    for d in g2.dynamics.form.decisions
        name = _fresh_sym(d.name, decision_names)
        decision_map_2[d.name] = name
        add_game_decision!(dg, name, d.player; observes = d.observes, actions = d.actions)
    end

    append!(dg.control_links, g1.dynamics.control_links)
    for cl in g2.dynamics.control_links
        add_control_link!(
            dg,
            get(decision_map_2, cl.decision, cl.decision),
            get(transition_map_2, cl.transition, cl.transition);
            modifier = cl.modifier
        )
    end

    merge!(dg.initial, g1.dynamics.initial)
    merge!(dg.initial, g2.dynamics.initial)

    cg = CostGameNet(dg)
    append!(cg.costs, g1.costs)
    for ct in g2.costs
        cost_name = _fresh_sym(ct.name, cost_names)
        add_cost!(
            cg, cost_name, ct.player, ct.type,
            _rename_target(ct.target, state_map_2, decision_map_2), ct.weight
        )
    end

    return cg
end

"""
    g1 ⋅ g2

Left-to-right sequential composition for `CostGameNet`. Thin Unicode alias for
[`compose_games_sequential`](@ref).
"""
(⋅)(g1::CostGameNet, g2::CostGameNet) = compose_games_sequential(g1, g2)

"""
    g2 ∘ g1

Base Julia's right-to-left composition order for `CostGameNet`.
"""
Base.:∘(g2::CostGameNet, g1::CostGameNet) = compose_games_sequential(g1, g2)

"""
    compose_games_parallel(g1::CostGameNet, g2::CostGameNet;
                           prefix1=:pop1, prefix2=:pop2, shared_states=Symbol[]) -> CostGameNet

Parallel composition: `g1` and `g2` run simultaneously with prefixed state spaces
(`prefix1`, `prefix2`) except for states listed in `shared_states`.
"""
function compose_games_parallel(
        g1::CostGameNet, g2::CostGameNet;
        prefix1::Symbol = :pop1, prefix2::Symbol = :pop2,
        shared_states::Vector{Symbol} = Symbol[]
    )
    # Prefix states to distinguish populations
    s1 = [s ∈ shared_states ? s : Symbol(prefix1, :_, s) for s in g1.dynamics.states]
    s2 = [s ∈ shared_states ? s : Symbol(prefix2, :_, s) for s in g2.dynamics.states]
    all_states = unique(vcat(s1, s2))

    dg = DynamicGameNet(all_states)

    # Merge players with prefixes
    player_map_1 = Dict(p => _prefixed(prefix1, p) for p in game_players(g1))
    player_map_2 = Dict(p => _prefixed(prefix2, p) for p in game_players(g2))
    for p in game_players(g1)
        add_player!(dg, player_map_1[p])
    end
    for p in game_players(g2)
        add_player!(dg, player_map_2[p])
    end

    # Merge transitions with renamed states
    rename1 = Dict(g1.dynamics.states[i] => s1[i] for i in eachindex(s1))
    rename2 = Dict(g2.dynamics.states[i] => s2[i] for i in eachindex(s2))
    transition_map_1 = Dict(
        tr.name => _prefixed(prefix1, tr.name)
            for tr in g1.dynamics.transitions
    )
    transition_map_2 = Dict(
        tr.name => _prefixed(prefix2, tr.name)
            for tr in g2.dynamics.transitions
    )
    decision_map_1 = Dict(
        d.name => _prefixed(prefix1, d.name)
            for d in g1.dynamics.form.decisions
    )
    decision_map_2 = Dict(
        d.name => _prefixed(prefix2, d.name)
            for d in g2.dynamics.form.decisions
    )

    for tr in g1.dynamics.transitions
        rn1(s) = get(rename1, s, s)
        add_transition!(
            dg, transition_map_1[tr.name], tr.rate,
            [rn1(s) for s in tr.inputs],
            [rn1(s) for s in tr.outputs];
            rate_law = _relabel_rate_law(tr.rate_law, rn1)
        )
    end
    for tr in g2.dynamics.transitions
        rn2(s) = get(rename2, s, s)
        add_transition!(
            dg, transition_map_2[tr.name], tr.rate,
            [rn2(s) for s in tr.inputs],
            [rn2(s) for s in tr.outputs];
            rate_law = _relabel_rate_law(tr.rate_law, rn2)
        )
    end

    for d in g1.dynamics.form.decisions
        add_decision!(
            dg, decision_map_1[d.name], player_map_1[d.player];
            observes = [get(rename1, s, s) for s in d.observes],
            actions = [_prefixed(prefix1, a) for a in d.actions]
        )
    end
    for d in g2.dynamics.form.decisions
        add_decision!(
            dg, decision_map_2[d.name], player_map_2[d.player];
            observes = [get(rename2, s, s) for s in d.observes],
            actions = [_prefixed(prefix2, a) for a in d.actions]
        )
    end

    for cl in g1.dynamics.control_links
        add_control_link!(
            dg, decision_map_1[cl.decision], transition_map_1[cl.transition];
            modifier = cl.modifier
        )
    end
    for cl in g2.dynamics.control_links
        add_control_link!(
            dg, decision_map_2[cl.decision], transition_map_2[cl.transition];
            modifier = cl.modifier
        )
    end

    # Merge initial conditions
    for (k, v) in g1.dynamics.initial
        dg.initial[get(rename1, k, k)] = v
    end
    for (k, v) in g2.dynamics.initial
        dg.initial[get(rename2, k, k)] = v
    end

    cg = CostGameNet(dg)
    for ct in g1.costs
        add_cost!(
            cg, _prefixed(prefix1, ct.name), player_map_1[ct.player], ct.type,
            _rename_target(ct.target, rename1, decision_map_1), ct.weight
        )
    end
    for ct in g2.costs
        add_cost!(
            cg, _prefixed(prefix2, ct.name), player_map_2[ct.player], ct.type,
            _rename_target(ct.target, rename2, decision_map_2), ct.weight
        )
    end

    return cg
end

"""
    g1 ⊗ g2

Parallel composition for `CostGameNet`. This is a thin Unicode alias for
`compose_games_parallel`.
"""
(⊗)(g1::CostGameNet, g2::CostGameNet) = compose_games_parallel(g1, g2)

"""
    add_leader!(game, leader_name; decisions, control_links, costs) -> CostGameNet

Add a leader player to an existing game, transforming Nash → Stackelberg.
This is the categorical operation of **sequential pre-composition** with a
leader game.

The leader's decisions modify existing transitions via control links,
and the leader has their own cost function.
"""
function add_leader!(
        cg::CostGameNet, leader::Symbol;
        decisions::Vector{<:NamedTuple} = NamedTuple[],
        control_links::Vector{<:NamedTuple} = NamedTuple[],
        costs::Vector{<:NamedTuple} = NamedTuple[]
    )
    add_player!(cg.dynamics, leader)
    for d in decisions
        add_decision!(
            cg.dynamics, d.name, leader;
            observes = get(d, :observes, Symbol[]),
            actions = get(d, :actions, Symbol[])
        )
    end
    for cl in control_links
        add_control_link!(
            cg.dynamics, cl.decision, cl.transition;
            modifier = get(cl, :modifier, :complement)
        )
    end
    for c in costs
        add_cost!(cg, c.name, leader, c.type, c.target, c.weight)
    end
    return cg
end

# ============================================================================
# FUNCTOR: schema game-form → executable open game
# ============================================================================

"""
    to_open_game(cg::CostGameNet; observe=identity) -> OpenGame

Map the **game-form skeleton** of a schema-level `CostGameNet` to an executable
[`OpenGame`](@ref): each decision node becomes an atomic `decision` open game
over its symbolic action set, and the decisions are tensored together with `⊗`
(simultaneous structure).

# Functoriality (what holds, and what does not)
This is a *faithful functor on the decision skeleton*: it preserves identities
(`to_open_game(sir_game(...)) == 𝟙(OpenGame)`, no decisions) and the monoidal
structure on decision sets, i.e. the executable game carries exactly one player
node per schema decision, in order. `test/category_laws_tests.jl` checks this
arity/monoidal preservation.

It is deliberately **not** advertised as a strong monoidal functor into
`MFGProblem`. Two gaps, both flagged in the README's "tooling needed" note:

1. The schema's `⋅`/`⊗` rename colliding decisions (`:u` → `:u_2`,
   `:pop1_u`), whereas executable composition allows repeated node names, so the
   square commutes only **up to that renaming** (a lax/named functor, not a
   strict one).
2. The dynamics and cost data are not yet transported as the lens/payoff part of
   the open game — that requires the boundary schema and pushout composition the
   README describes. For executable dynamics use `generate_vectorfield` /
   `acset_to_mfg_problem` instead.

`observe` maps a decision's observed state into the action-selection input
(default: identity).
"""
function to_open_game(cg::CostGameNet; observe = identity)
    decs = cg.dynamics.form.decisions
    isempty(decs) && return identity_game()
    games = map(decs) do d
        actions = isempty(d.actions) ? [d.name] : d.actions
        return decision(string(d.name), _ -> actions)
    end
    return reduce(compose_parallel, games)
end

# ============================================================================
# CODE GENERATION: From schema to executable dynamics
# ============================================================================

"""
    generate_vectorfield(game::CostGameNet) -> Function
    generate_vectorfield(dg::DynamicGameNet) -> Function

Generate ODE dynamics `(m, u, t) -> dm` from the game schema.
Analogous to AlgebraicPetri's `vectorfield()`.

For each transition, computes the control-modified effective rate
`rate_eff = tr.rate × ∏ control_modifiers`, evaluates `tr.rate_law` (mass-action polynomial
[`MassActionRate`](@ref), saturating [`HollingTypeIIRate`](@ref), or
[`CustomRateLaw`](@ref)), and applies stoichiometry (subtract inputs, add outputs).
"""
function generate_vectorfield(cg::CostGameNet)
    dg = cg.dynamics
    ns = nstates(dg)
    decisions = all_decisions(dg)
    sidx_fn = s -> game_state_index(dg, s)

    return (m, u, t) -> begin
        dm = zeros(Float64, ns)
        for tr in dg.transitions
            eff_rate = tr.rate
            # Control modifiers
            for cl in transition_controls(dg, tr.name)
                didx = findfirst(==(cl.decision), decisions)
                didx === nothing && continue
                if cl.modifier == :complement
                    eff_rate *= (1 - u[didx])
                elseif cl.modifier == :direct || cl.modifier == :scaling ||
                        cl.modifier == :linear
                    eff_rate *= u[didx]
                elseif cl.modifier == :additive
                    eff_rate += u[didx]
                else
                    throw(InvalidGameNetError("Unknown control modifier `$(cl.modifier)` on transition `$(tr.name)`"))
                end
            end
            flux = _eval_transition_rate_law(tr.rate_law, eff_rate, tr.inputs, m, sidx_fn)
            # Stoichiometry
            for s in tr.inputs
                dm[game_state_index(dg, s)] -= flux
            end
            for s in tr.outputs
                dm[game_state_index(dg, s)] += flux
            end
        end
        return dm
    end
end

generate_vectorfield(dg::DynamicGameNet) = generate_vectorfield(CostGameNet(dg))

"""
    generate_running_cost(game, player) -> Function

Generate the running cost `(m, u, t) -> scalar` for a specific player.
"""
function generate_running_cost(cg::CostGameNet, player::Symbol)
    dg = cg.dynamics
    decisions = all_decisions(dg)

    return (m, u, t) -> begin
        cost = 0.0
        for ct in player_costs(cg, player)
            if ct.type == :linear_state
                cost += ct.weight * m[state_index(dg, ct.target)]
            elseif ct.type == :quadratic_state
                cost += 0.5 * ct.weight * m[state_index(dg, ct.target)]^2
            elseif ct.type == :quadratic_control
                didx = findfirst(==(ct.target), decisions)
                didx !== nothing && (cost += 0.5 * ct.weight * u[didx]^2)
            end
        end
        cost
    end
end

# ============================================================================
# STANDARD GAME CONSTRUCTORS
# ============================================================================

"""
    sir_game(; β, γ) -> CostGameNet

Construct an SIR compartmental game with no players/controls/costs —
just the epidemiological dynamics. Add players via `add_player!`,
controls via `add_decision!` + `add_control_link!`, costs via `add_cost!`.
"""
function sir_game(;
        β::Float64 = 0.5, γ::Float64 = 0.25,
        S0::Float64 = 0.99, I0::Float64 = 0.01
    )
    dg = DynamicGameNet([:S, :I, :R])
    add_transition!(dg, :infection, β, [:S, :I], [:I, :I])
    add_transition!(dg, :recovery, γ, [:I], [:R])
    set_initial!(dg, :S, S0)
    set_initial!(dg, :I, I0)
    set_initial!(dg, :R, 1.0 - S0 - I0)
    return CostGameNet(dg)
end

"""
    seird_game(; β, σ, γ, δ) -> CostGameNet

Construct an SEIRD compartmental game.
"""
function seird_game(;
        β::Float64 = 0.5, σ::Float64 = 0.2,
        γ::Float64 = 0.1, δ::Float64 = 0.01,
        S0::Float64 = 0.99, E0::Float64 = 0.0, I0::Float64 = 0.01
    )
    dg = DynamicGameNet([:S, :E, :I, :R, :D])
    add_transition!(dg, :exposure, β, [:S, :I], [:E, :I])
    add_transition!(dg, :illness, σ, [:E], [:I])
    add_transition!(dg, :recovery, γ, [:I], [:R])
    add_transition!(dg, :death, δ, [:I], [:D])
    set_initial!(dg, :S, S0)
    set_initial!(dg, :E, E0)
    set_initial!(dg, :I, I0)
    set_initial!(dg, :R, 1.0 - S0 - E0 - I0)
    set_initial!(dg, :D, 0.0)
    return CostGameNet(dg)
end

"""
    nash_npi_game(; β, γ, c_I, c_u, ...) -> CostGameNet

Build a complete Nash NPI game: SIR dynamics + individual player with
distancing control and infection/distancing costs.
"""
function nash_npi_game(; β = 0.5, γ = 0.25, c_I = 1.0, c_u = 2.0, S0 = 0.99, I0 = 0.01)
    cg = sir_game(; β = β, γ = γ, S0 = S0, I0 = I0)

    # Add individual player with distancing decision
    add_player!(cg.dynamics, :individual)
    add_decision!(
        cg.dynamics, :distancing, :individual;
        observes = [:I], actions = [:u]
    )
    add_control_link!(cg.dynamics, :distancing, :infection; modifier = :complement)

    # Add costs
    add_cost!(cg, :infection_cost, :individual, :linear_state, :I, c_I)
    add_cost!(cg, :distancing_cost, :individual, :quadratic_control, :distancing, c_u)

    return cg
end

"""
    stackelberg_npi_game(; β, γ, c_I, c_u, c_inf, c_lam, ...) -> CostGameNet

Build a Stackelberg NPI game by composing a leader onto the Nash game.
The leader adds lockdown control on infection.
"""
function stackelberg_npi_game(;
        β = 0.5, γ = 0.25, c_I = 1.0, c_u = 2.0,
        c_inf = 5.0, c_lam = 0.5, S0 = 0.99, I0 = 0.01
    )
    # Start with Nash game
    cg = nash_npi_game(; β = β, γ = γ, c_I = c_I, c_u = c_u, S0 = S0, I0 = I0)

    # Add leader via composition
    add_leader!(
        cg, :regulator;
        decisions = [(name = :lockdown, observes = [:I], actions = [:λ])],
        control_links = [
            (
                decision = :lockdown, transition = :infection,
                modifier = :complement,
            ),
        ],
        costs = [
            (
                name = :reg_infection, type = :quadratic_state, target = :I,
                weight = c_inf,
            ),
            (
                name = :lockdown_cost, type = :quadratic_control, target = :lockdown,
                weight = c_lam,
            ),
        ]
    )

    return cg
end
