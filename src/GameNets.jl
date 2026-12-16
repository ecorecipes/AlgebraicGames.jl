#=
GameNets: Schema-based game representation (inspired by AlgebraicPetri.jl).

An `EpiGameNet` is a transparent, inspectable data structure that encodes:
- Compartments (S, I, R) — the state space
- Transitions (infection, recovery) — the population dynamics (Petri net)
- Players (individual, regulator) — the decision makers
- Controls (u, λ) — what each player decides, and which transition it modifies
- Costs — what each player minimizes (linear/quadratic in state or control)

From this schema, forward dynamics, backward dynamics, FOC, and cost functions
are GENERATED (analogous to AlgebraicPetri's `vectorfield()`). The game is data,
not code — you can inspect, modify, and compose it before solving.

Key composition: adding a leader to a Nash game gives a Stackelberg game.
=#

# --- Transition Rate Laws ---

"""
    AbstractRateLaw

Abstract supertype for reaction / transition rate laws in [`Transition`](@ref) and
[`DynamicTransition`](@ref):

- [`MassActionRate`](@ref): polynomial mass-action kinetics `rate × ∏_{s ∈ inputs} m[s]`.
- [`HollingTypeIIRate`](@ref): saturating Michaelis–Menten / Holling Type-II (or Hill
  Type-III) kinetics `rate × (∏_{s ∈ inputs \\ {S}} m[s]) × m[S]^h / (K^h + m[S]^h)`.
- [`CustomRateLaw`](@ref): arbitrary non-polynomial rate function evaluated on named states.
"""
abstract type AbstractRateLaw end

"""
    MassActionRate()

Standard polynomial mass-action kinetics: `rate × ∏_{s ∈ inputs} m[s]`.
"""
struct MassActionRate <: AbstractRateLaw end

"""
    HollingTypeIIRate(half_saturation, saturating_state; hill_exponent = 1.0)

Michaelis–Menten / Holling Type-II saturating kinetics (generalised to Hill Type-III when
`hill_exponent > 1.0`).

- When `saturating_state ∈ inputs` (e.g. consumer–resource uptake `inputs = [:x, :R]`,
  `saturating_state = :R`, or Allee sink `inputs = [:x2]`, `saturating_state = :x2`),
  the transition flux is:

```math
\\text{flux} = r_{\\text{eff}} \\left(\\prod_{s \\in \\text{inputs} \\setminus \\{S\\}} m_s\\right)
\\frac{m_S^h}{K^h + m_S^h},
```

  reducing for `h = 1` and `inputs = [:x, :R]` to the exact Holling Type-II form
  `a * x * R / (K + R)`.
- When `saturating_state ∉ inputs`, acts as an inhibitory saturating denominator
  `r_eff * (∏_{s ∈ inputs} m_s) / (K^h + m_S^h)`.

`saturating_state` is transported functorially under [`relabel`](@ref),
[`compose_cospan`](@ref), [`tensor_cospan`](@ref), [`compose_games_parallel`](@ref), and
[`stratify_game_net`](@ref).
"""
struct HollingTypeIIRate <: AbstractRateLaw
    half_saturation::Float64
    saturating_state::Symbol
    hill_exponent::Float64
    function HollingTypeIIRate(
            half_saturation::Real, saturating_state::Symbol;
            hill_exponent::Real = 1.0
        )
        K = Float64(half_saturation)
        h = Float64(hill_exponent)
        (isfinite(K) && K > 0.0) ||
            throw(InvalidGameNetError("HollingTypeIIRate requires finite half_saturation K > 0, got $half_saturation"))
        (isfinite(h) && h > 0.0) ||
            throw(InvalidGameNetError("HollingTypeIIRate requires finite hill_exponent > 0, got $hill_exponent"))
        return new(K, saturating_state, h)
    end
end

"""
    CustomRateLaw(fn, args::Vector{Symbol}; label = :custom)

Arbitrary non-polynomial transition rate law calling `fn(effective_rate, m[args[1]], ...)`
where `effective_rate` already incorporates base `rate` and all control modifiers.
Because state dependencies are declared symbolically in `args`, `CustomRateLaw` is
transported functorially under state relabelling and cospan pushouts.
"""
struct CustomRateLaw{F} <: AbstractRateLaw
    fn::F
    args::Vector{Symbol}
    label::Symbol
    function CustomRateLaw(fn::F, args::Vector{Symbol}; label::Symbol = :custom) where {F}
        return new{F}(fn, copy(args), label)
    end
end

_relabel_rate_law(law::MassActionRate, ::Function) = law
function _relabel_rate_law(law::HollingTypeIIRate, rn::Function)
    return HollingTypeIIRate(
        law.half_saturation, rn(law.saturating_state);
        hill_exponent = law.hill_exponent
    )
end
function _relabel_rate_law(law::CustomRateLaw, rn::Function)
    return CustomRateLaw(law.fn, Symbol[rn(s) for s in law.args]; label = law.label)
end

_rate_law_label(::MassActionRate) = ""
function _rate_law_label(law::HollingTypeIIRate)
    if law.hill_exponent == 1.0
        return ", HollingII(K=$(law.half_saturation), S=$(law.saturating_state))"
    end
    return ", Hill(K=$(law.half_saturation), S=$(law.saturating_state), h=$(law.hill_exponent))"
end
_rate_law_label(law::CustomRateLaw) = ", custom=$(law.label)($(join(law.args, ",")))"

_rate_law_sig(::MassActionRate, ::Function) = (:mass_action, 0.0, :_, 0.0)
function _rate_law_sig(law::HollingTypeIIRate, rn::Function)
    return (:holling_ii, law.half_saturation, rn(law.saturating_state), law.hill_exponent)
end
function _rate_law_sig(law::CustomRateLaw, ::Function)
    return (:custom, Float64(length(law.args)), law.label, 0.0)
end

function _eval_rate_law(
        ::MassActionRate, eff_rate::Float64, inputs::Vector{Symbol},
        m, sidx_fn
    )
    val = eff_rate
    for s in inputs
        idx = sidx_fn(s)
        idx === nothing && throw(InvalidGameNetError("Unknown input state `$s`"))
        val *= Float64(m[idx])
    end
    return val
end

function _eval_rate_law(
        law::HollingTypeIIRate, eff_rate::Float64, inputs::Vector{Symbol},
        m, sidx_fn
    )
    sat_idx = sidx_fn(law.saturating_state)
    sat_idx === nothing &&
        throw(InvalidGameNetError("Unknown saturating state `$(law.saturating_state)` in HollingTypeIIRate"))
    R = max(Float64(m[sat_idx]), 0.0)
    K = law.half_saturation
    h = law.hill_exponent
    val = eff_rate
    skipped_sat = false
    for s in inputs
        if !skipped_sat && s == law.saturating_state
            skipped_sat = true
            continue
        end
        idx = sidx_fn(s)
        idx === nothing && throw(InvalidGameNetError("Unknown input state `$s`"))
        val *= Float64(m[idx])
    end
    if skipped_sat
        if h == 1.0
            val *= R / (K + R)
        else
            Rh = R > 0.0 ? R^h : 0.0
            val *= Rh / (K^h + Rh)
        end
    else
        if h == 1.0
            val /= (K + R)
        else
            Rh = R > 0.0 ? R^h : 0.0
            val /= (K^h + Rh)
        end
    end
    return val
end

function _eval_rate_law(
        law::CustomRateLaw, eff_rate::Float64, ::Vector{Symbol},
        m, sidx_fn
    )
    n_args = length(law.args)
    vals = Vector{Float64}(undef, n_args)
    for k in 1:n_args
        idx = sidx_fn(law.args[k])
        idx === nothing &&
            throw(InvalidGameNetError("Unknown state `$(law.args[k])` in CustomRateLaw `$(law.label)`"))
        vals[k] = Float64(m[idx])
    end
    return Float64(law.fn(eff_rate, vals...))
end

function _eval_transition_rate_law(
        law::AbstractRateLaw, eff_rate::Float64, inputs::Vector{Symbol},
        m, sidx_fn
    )
    if law isa MassActionRate
        return _eval_rate_law(law, eff_rate, inputs, m, sidx_fn)
    elseif law isa HollingTypeIIRate
        return _eval_rate_law(law, eff_rate, inputs, m, sidx_fn)
    elseif law isa CustomRateLaw
        return _eval_rate_law(law, eff_rate, inputs, m, sidx_fn)
    end
    return _eval_rate_law(law, eff_rate, inputs, m, sidx_fn)
end

# --- Schema types ---

"""
    Transition(name, rate, inputs, outputs; rate_law = MassActionRate())

A transition in the epidemiological dynamics (a Petri net transition) supporting both
mass-action polynomial kinetics and non-polynomial saturating rate laws
([`HollingTypeIIRate`](@ref), [`CustomRateLaw`](@ref)).
"""
struct Transition
    name::Symbol
    rate::Float64
    inputs::Vector{Symbol}    # consumed compartments (reactants)
    outputs::Vector{Symbol}   # produced compartments (products)
    rate_law::AbstractRateLaw
end

function Transition(
        name::Symbol, rate::Real, inputs::Vector{Symbol}, outputs::Vector{Symbol};
        rate_law::AbstractRateLaw = MassActionRate()
    )
    return Transition(name, Float64(rate), inputs, outputs, rate_law)
end

"""A control variable owned by a player that multiplicatively modifies a transition.
The modifier determines whether the factor is `(1 - c)` or `c`."""
struct Control
    name::Symbol
    player::Symbol
    transition::Symbol        # which transition this control modifies
    lb::Float64
    ub::Float64
    modifier::Symbol          # :complement, :direct, :scaling
end

"""A cost term in a player's objective function.
Types: `:linear_state` (c·m), `:quadratic_state` (c/2·m²), `:quadratic_control` (c/2·u²)."""
struct CostTerm
    name::Symbol
    player::Symbol
    type::Symbol              # :linear_state, :quadratic_state, :quadratic_control
    target::Symbol            # which compartment or control
    weight::Float64
end

"""
    EpiGameNet

A transparent, schema-based representation of an epidemiological game.

Analogous to `LabelledReactionNet` in AlgebraicPetri.jl, but extended with
players, controls, and cost terms for game-theoretic analysis.

# Fields
- `compartments`: state variables (e.g., `[:S, :I, :R]`)
- `transitions`: Petri net transitions with mass-action rates
- `players`: decision-making agents
- `controls`: per-player control variables that modify transitions
- `costs`: per-player cost terms (state costs + control costs)
- `initial`: initial conditions `Dict(:S => 0.99, ...)`
"""
mutable struct EpiGameNet
    compartments::Vector{Symbol}
    transitions::Vector{Transition}
    players::Vector{Symbol}
    controls::Vector{Control}
    costs::Vector{CostTerm}
    initial::Dict{Symbol, Float64}
end

"""Construct an empty game with given compartments."""
EpiGameNet(compartments::Vector{Symbol}) = EpiGameNet(
    compartments, Transition[], Symbol[],
    Control[], CostTerm[],
    Dict{Symbol, Float64}()
)

# --- Mutation API ---

"""
    add_transition!(g::EpiGameNet, name, rate, inputs, outputs; rate_law = MassActionRate())

Add a transition (Petri net reaction) with optional non-polynomial `rate_law`.
"""
function add_transition!(
        g::EpiGameNet, name::Symbol, rate::Real,
        inputs::Vector{Symbol}, outputs::Vector{Symbol};
        rate_law::AbstractRateLaw = MassActionRate()
    )
    push!(g.transitions, Transition(name, Float64(rate), inputs, outputs, rate_law))
    return g
end

"""
    add_holling_transition!(net, name, rate, inputs, outputs;
                            half_saturation, saturating_state = first(inputs),
                            hill_exponent = 1.0)

Convenience builder adding a Michaelis–Menten / Holling Type-II (or Hill Type-III)
saturating transition to an [`EpiGameNet`](@ref) or [`DynamicGameNet`](@ref). For
`inputs = [:x, :R]` and `saturating_state = :R`, produces flux `rate * x * R / (K + R)`.
"""
function add_holling_transition!(
        g::EpiGameNet, name::Symbol, rate::Real,
        inputs::Vector{Symbol}, outputs::Vector{Symbol};
        half_saturation::Real,
        saturating_state::Symbol = isempty(inputs) ?
            throw(InvalidGameNetError("saturating_state must be specified when inputs is empty")) :
            first(inputs),
        hill_exponent::Real = 1.0
    )
    law = HollingTypeIIRate(half_saturation, saturating_state; hill_exponent)
    return add_transition!(g, name, rate, inputs, outputs; rate_law = law)
end

"""Add a player."""
function add_player!(g::EpiGameNet, name::Symbol)
    push!(g.players, name)
    return g
end

"""Add a control variable."""
function add_control!(
        g::EpiGameNet, name::Symbol, player::Symbol,
        transition::Symbol; lb = 0.0, ub = 1.0, modifier::Symbol = :complement
    )
    lb_f = Float64(lb)
    ub_f = Float64(ub)
    for ctrl in g.controls
        if ctrl.name == name
            ctrl.player == player ||
                throw(InvalidGameNetError("Control $name is already owned by $(ctrl.player), not $player"))
            ctrl.lb == lb_f ||
                throw(InvalidGameNetError("Control $name already has lower bound $(ctrl.lb), not $lb_f"))
            ctrl.ub == ub_f ||
                throw(InvalidGameNetError("Control $name already has upper bound $(ctrl.ub), not $ub_f"))
        end
    end
    push!(g.controls, Control(name, player, transition, lb_f, ub_f, modifier))
    return g
end

"""Add a cost term."""
function add_cost!(
        g::EpiGameNet, name::Symbol, player::Symbol,
        type::Symbol, target::Symbol, weight::Real
    )
    push!(g.costs, CostTerm(name, player, type, target, Float64(weight)))
    return g
end

"""Set initial condition for a compartment."""
function set_initial!(g::EpiGameNet, compartment::Symbol, value::Real)
    g.initial[compartment] = Float64(value)
    return g
end

# --- Inspection API ---

"""Number of compartments."""
ncompartments(g::EpiGameNet) = length(g.compartments)
"""Number of transitions."""
ntransitions(g::EpiGameNet) = length(g.transitions)
"""Number of players."""
nplayers(g::EpiGameNet) = length(g.players)
"""Number of distinct control variables."""
ncontrols(g::EpiGameNet) = length(_unique_controls(g))
"""Number of cost terms."""
ncosts(g::EpiGameNet) = length(g.costs)

"""Controls belonging to a player."""
player_controls(g::EpiGameNet, p::Symbol) = filter(c -> c.player == p, _unique_controls(g))
"""Costs belonging to a player."""
player_costs(g::EpiGameNet, p::Symbol) = filter(c -> c.player == p, g.costs)
"""Controls modifying a transition."""
transition_controls(g::EpiGameNet, t::Symbol) = filter(c -> c.transition == t, g.controls)
"""Transitions that a compartment is an input to."""
outgoing_transitions(g::EpiGameNet, s::Symbol) = filter(tr -> s ∈ tr.inputs, g.transitions)

function Base.show(io::IO, g::EpiGameNet)
    println(io, "EpiGameNet")
    println(io, "  Compartments ($(ncompartments(g))): ", join(g.compartments, ", "))
    println(io, "  Transitions ($(ntransitions(g))):")
    for tr in g.transitions
        ctrls = transition_controls(g, tr.name)
        ctrl_str = isempty(ctrls) ? "" :
            " × " * join([_modifier_label(c) for c in ctrls], " × ")
        println(
            io,
            "    $(tr.name): $(join(tr.inputs, " + ")) → $(join(tr.outputs, " + "))  [rate=$(tr.rate)$ctrl_str$(_rate_law_label(tr.rate_law))]"
        )
    end
    println(io, "  Players ($(nplayers(g))): ", join(g.players, ", "))
    for p in g.players
        ctrls = player_controls(g, p)
        costs_p = player_costs(g, p)
        if !isempty(ctrls)
            println(
                io, "    $(p) controls: ",
                join(
                    [
                        "$(c.name) ∈ [$(c.lb), $(c.ub)] on " *
                            join(
                            [
                                "$(link.transition) $(link.modifier == :complement ? "(1-u)" : "(u)")"
                                    for link in filter(link -> link.name == c.name, g.controls)
                            ],
                            ", "
                        )
                            for c in ctrls
                    ], "; "
                )
            )
        end
        if !isempty(costs_p)
            println(
                io, "    $(p) costs: ",
                join(["$(c.weight)·$(c.type)($(c.target))" for c in costs_p], " + ")
            )
        end
    end
    return if !isempty(g.initial)
        println(
            io, "  Initial: ",
            join(["$k=$v" for (k, v) in sort(collect(g.initial); by = first)], ", ")
        )
    end
end

# --- Code generation ---

"""Index of compartment in the state vector."""
_sidx(g::EpiGameNet, s::Symbol) = findfirst(==(s), g.compartments)

"""Distinct controls in first-occurrence order."""
function _unique_controls(g::EpiGameNet)
    seen = Set{Symbol}()
    controls = Control[]
    for ctrl in g.controls
        if ctrl.name ∉ seen
            push!(controls, ctrl)
            push!(seen, ctrl.name)
        end
    end
    return controls
end

"""Index of control in the control vector."""
function _cidx(g::EpiGameNet, c::Symbol)
    for (idx, ctrl) in enumerate(_unique_controls(g))
        if ctrl.name == c
            return idx
        end
    end
    throw(InvalidGameNetError("Unknown control: $c"))
end

function _modifier_label(ctrl::Control)
    return if ctrl.modifier == :complement
        "(1-$(ctrl.name))"
    elseif ctrl.modifier == :direct || ctrl.modifier == :scaling || ctrl.modifier == :linear
        "($(ctrl.name))"
    elseif ctrl.modifier == :additive
        "(+$(ctrl.name))"
    else
        throw(InvalidGameNetError("Unknown control modifier: $(ctrl.modifier)"))
    end
end

function _control_multiplier(modifier::Symbol, value::Real)
    return if modifier == :complement
        1 - value
    elseif modifier == :direct || modifier == :scaling || modifier == :linear
        value
    else
        throw(InvalidGameNetError("Unknown control modifier: $(modifier)"))
    end
end

function _control_response_sign(modifier::Symbol)
    return if modifier == :complement
        1.0
    elseif modifier == :direct || modifier == :scaling || modifier == :linear
        -1.0
    else
        throw(InvalidGameNetError("Unknown control modifier: $(modifier)"))
    end
end

function _transition_by_name(g::EpiGameNet, name::Symbol)
    for tr in g.transitions
        if tr.name == name
            return tr
        end
    end
    throw(InvalidGameNetError("Unknown transition: $name"))
end

function _transition_source_target(tr::Transition)
    input_counts = Dict{Symbol, Int}()
    output_counts = Dict{Symbol, Int}()
    for s in tr.inputs
        input_counts[s] = get(input_counts, s, 0) + 1
    end
    for s in tr.outputs
        output_counts[s] = get(output_counts, s, 0) + 1
    end

    sources = Symbol[]
    targets = Symbol[]
    for s in unique(vcat(tr.inputs, tr.outputs))
        in_count = get(input_counts, s, 0)
        out_count = get(output_counts, s, 0)
        if out_count < in_count
            push!(sources, s)
        elseif out_count > in_count
            push!(targets, s)
        end
    end

    if length(sources) == 1 && length(targets) == 1
        return (sources[1], targets[1])
    end
    throw(InvalidGameNetError("Transition $(tr.name) must have exactly one source and one target compartment; got $(sources) -> $(targets)"))
end

function _exit_transitions(g::EpiGameNet, comp::Symbol)
    return filter(outgoing_transitions(g, comp)) do tr
        source_comp, _ = _transition_source_target(tr)
        return source_comp == comp
    end
end

function _transition_rate(
        g::EpiGameNet, tr::Transition, m, get_control_value::Function;
        skip_control::Union{Symbol, Nothing} = nothing,
        skip_input::Union{Symbol, Nothing} = nothing
    )
    eff_rate = tr.rate
    for ctrl in transition_controls(g, tr.name)
        ctrl.name == skip_control && continue
        eff_rate *= _control_multiplier(
            ctrl.modifier,
            get_control_value(ctrl.name, ctrl.player)
        )
    end
    sidx_fn = s -> _sidx(g, s)
    if skip_input === nothing
        return _eval_transition_rate_law(tr.rate_law, eff_rate, tr.inputs, m, sidx_fn)
    end
    law = tr.rate_law
    if law isa MassActionRate
        rate = eff_rate
        for s in tr.inputs
            s == skip_input && continue
            rate *= Float64(m[_sidx(g, s)])
        end
        return rate
    elseif law isa HollingTypeIIRate
        sat_idx = _sidx(g, law.saturating_state)
        sat_idx === nothing &&
            throw(InvalidGameNetError("Unknown saturating state `$(law.saturating_state)` in HollingTypeIIRate"))
        R = max(Float64(m[sat_idx]), 0.0)
        K = law.half_saturation
        h = law.hill_exponent
        sat_in_inputs = law.saturating_state in tr.inputs
        if skip_input == law.saturating_state
            val = eff_rate
            skipped_sat = false
            for s in tr.inputs
                if !skipped_sat && s == law.saturating_state
                    skipped_sat = true
                    continue
                end
                val *= Float64(m[_sidx(g, s)])
            end
            if sat_in_inputs
                if h == 1.0
                    return val * (K / (K + R)^2)
                else
                    Rh = R > 0.0 ? R^h : 0.0
                    Kh = K^h
                    return R > 0.0 ? val * (h * Kh * R^(h - 1.0) / (Kh + Rh)^2) : 0.0
                end
            else
                if h == 1.0
                    return -val / (K + R)^2
                else
                    Rh = R > 0.0 ? R^h : 0.0
                    Kh = K^h
                    return R > 0.0 ? -val * (h * R^(h - 1.0) / (Kh + Rh)^2) : 0.0
                end
            end
        else
            val = eff_rate
            skipped_sat = false
            for s in tr.inputs
                s == skip_input && continue
                if !skipped_sat && s == law.saturating_state
                    skipped_sat = true
                    continue
                end
                val *= Float64(m[_sidx(g, s)])
            end
            if sat_in_inputs
                if h == 1.0
                    return val * (R / (K + R))
                else
                    Rh = R > 0.0 ? R^h : 0.0
                    return val * (Rh / (K^h + Rh))
                end
            else
                if h == 1.0
                    return val / (K + R)
                else
                    Rh = R > 0.0 ? R^h : 0.0
                    return val / (K^h + Rh)
                end
            end
        end
    else
        # Finite-difference partial derivative for CustomRateLaw
        idx = _sidx(g, skip_input)
        idx === nothing && return 0.0
        eps_fd = 1.0e-7 * max(1.0, abs(Float64(m[idx])))
        m_plus = Float64.(collect(m))
        m_minus = copy(m_plus)
        m_plus[idx] += eps_fd
        m_minus[idx] -= eps_fd
        f_plus = _eval_transition_rate_law(law, eff_rate, tr.inputs, m_plus, sidx_fn)
        f_minus = _eval_transition_rate_law(law, eff_rate, tr.inputs, m_minus, sidx_fn)
        return (f_plus - f_minus) / (2.0 * eps_fd)
    end
end

function _generate_cost(g::EpiGameNet, player::Symbol, control_index::Dict{Symbol, Int})
    return (m, u, t) -> begin
        length(u) == length(control_index) ||
            throw(DimensionMismatch("Expected $(length(control_index)) control values, got $(length(u))"))
        cost = 0.0
        for ct in player_costs(g, player)
            if ct.type == :linear_state
                cost += ct.weight * m[_sidx(g, ct.target)]
            elseif ct.type == :quadratic_state
                cost += 0.5 * ct.weight * m[_sidx(g, ct.target)]^2
            elseif ct.type == :quadratic_control
                cidx = get(control_index, ct.target, nothing)
                cidx === nothing && continue
                cost += 0.5 * ct.weight * u[cidx]^2
            end
        end
        cost
    end
end

"""
    generate_forward(game) -> Function

Generate forward dynamics `(m, u, t) -> dm` from the game schema.
Analogous to AlgebraicPetri's `vectorfield()`.

For each transition, the rate is: `base_rate × ∏(1-cᵢ) × ∏(m_input)` (mass action with control modifiers).
The stoichiometry subtracts inputs and adds outputs.
"""
function generate_forward(g::EpiGameNet)
    nc = ncompartments(g)
    controls = _unique_controls(g)
    control_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(controls))
    return (m, u, t) -> begin
        length(u) == length(controls) ||
            throw(DimensionMismatch("Expected $(length(controls)) control values, got $(length(u))"))
        get_control_value(name, player) = u[control_index[name]]
        dm = zeros(nc)
        for tr in g.transitions
            rate = _transition_rate(g, tr, m, get_control_value)
            # Stoichiometry
            for s in tr.inputs
                dm[_sidx(g, s)] -= rate
            end
            for s in tr.outputs
                dm[_sidx(g, s)] += rate
            end
        end
        dm
    end
end

"""
    generate_nash_backward(game, player, T) -> Function

Generate backward HJB dynamics for the Nash MFG for a given player.
Returns `(m, J_next, u, t) -> J`.

For each compartment j, the backward equation is:
  dJⱼ/dt = running_cost_j + Σ_transitions_from_j rate × (J_target - J_j)

Compartments with a single linear exit and constant cost get analytical solutions.
"""
function generate_nash_backward(g::EpiGameNet, player::Symbol, T::Float64, Δt::Float64)
    controls = _unique_controls(g)
    control_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(controls))
    player_ctrls = player_controls(g, player)

    # Running cost per compartment for this player
    state_costs = Dict{Symbol, Float64}()
    for ct in player_costs(g, player)
        if ct.type == :linear_state
            state_costs[ct.target] = get(state_costs, ct.target, 0.0) + ct.weight
        end
    end

    # Quadratic control costs for this player
    ctrl_costs = Dict{Symbol, Float64}()
    for ct in player_costs(g, player)
        if ct.type == :quadratic_control
            ctrl_costs[ct.target] = ct.weight
        end
    end

    analytical = _precompute_analytical(g, player, T, Δt)

    # Map each compartment to player controls that act on its exit transitions
    comp_ctrls = Dict{Symbol, Vector{Control}}()
    for comp in g.compartments
        exit_names = Set(tr.name for tr in _exit_transitions(g, comp))
        matched = [
            ctrl
                for ctrl in player_ctrls
                if any(
                    c.name == ctrl.name && c.player == player &&
                    (c.transition in exit_names)
                    for c in g.controls
                )
        ]
        comp_ctrls[comp] = matched
    end

    return (m, J_next, u, t) -> begin
        length(u) == length(controls) ||
            throw(DimensionMismatch("Expected $(length(controls)) control values, got $(length(u))"))
        get_control_value(name, owner) = u[control_index[name]]
        J = copy(J_next)
        for (j, comp) in enumerate(g.compartments)
            if haskey(analytical, j)
                J[j] = analytical[j][t]
                continue
            end
            # Numerical backward for this compartment
            driver = 0.0
            # Running state cost
            driver += get(state_costs, comp, 0.0)
            # Quadratic control cost (only for player controls acting on this compartment's exits)
            for ctrl in comp_ctrls[comp]
                cw = get(ctrl_costs, ctrl.name, 0.0)
                if cw > 0
                    driver += 0.5 * cw * u[control_index[ctrl.name]]^2
                end
            end
            # Transition terms: for each transition OUT of this compartment
            for tr in outgoing_transitions(g, comp)
                source_comp, target_comp = _transition_source_target(tr)
                source_comp == comp || continue
                rate = _transition_rate(g, tr, m, get_control_value; skip_input = source_comp)
                J_target = J_next[_sidx(g, target_comp)]
                J_source = J_next[j]
                driver += rate * (J_target - J_source)
            end
            J[j] = J_next[j] + driver * Δt
        end
        J
    end
end

"""
    generate_so_backward(game, T, Δt) -> Function

Generate backward costate dynamics for the Social Optimum.
The planner's costate equations differ from the Nash individual's HJB by
including population-level effects (the m_S externality factor).
"""
function generate_so_backward(g::EpiGameNet, T::Float64, Δt::Float64)
    nc = ncompartments(g)
    controls = _unique_controls(g)
    control_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(controls))
    # State costs (linear)
    state_costs = Dict{Symbol, Float64}()
    for ct in g.costs
        if ct.type == :linear_state
            state_costs[ct.target] = get(state_costs, ct.target, 0.0) + ct.weight
        end
    end

    return (m, λ_next, u, t) -> begin
        length(u) == length(controls) ||
            throw(DimensionMismatch("Expected $(length(controls)) control values, got $(length(u))"))
        get_control_value(name, owner) = u[control_index[name]]
        λ = copy(λ_next)
        for (j, comp) in enumerate(g.compartments)
            driver = 0.0
            # ∂cost/∂m_j
            driver += get(state_costs, comp, 0.0)
            # ∂dynamics/∂m_j terms (costate equation)
            for tr in g.transitions
                # Mass action partial derivative w.r.t. m_j
                if comp ∈ tr.inputs
                    partial = _transition_rate(g, tr, m, get_control_value; skip_input = comp)
                    # Costate: driver = -dλ/dt = -(∂f/∂m)ᵀ λ + ∂cost/∂m
                    # Stoichiometric contribution: partial × (Σ_output λ - Σ_input λ)
                    for s_in in tr.inputs
                        sidx_in = _sidx(g, s_in)
                        driver -= partial * λ_next[sidx_in]
                    end
                    for s_out in tr.outputs
                        sidx_out = _sidx(g, s_out)
                        driver += partial * λ_next[sidx_out]
                    end
                end
            end
            λ[j] = λ_next[j] + driver * Δt
        end
        λ
    end
end

"""
    generate_nash_foc(game, player, T, Δt) -> Function

Generate the Nash first-order condition `(m, J_next, t) -> u*`.
For each quadratic-control-cost control, the FOC is:
  `weight·u = transition_rate_without_control × value_gap`
"""
function generate_nash_foc(g::EpiGameNet, player::Symbol, T::Float64, Δt::Float64)
    ctrl_costs = Dict{Symbol, Float64}()
    for ct in player_costs(g, player)
        if ct.type == :quadratic_control
            ctrl_costs[ct.target] = ct.weight
        end
    end

    # Precompute analytical J for compartments that have them
    analytical = _precompute_analytical(g, player, T, Δt)
    controls = _unique_controls(g)
    control_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(controls))
    player_ctrls = player_controls(g, player)

    return (m, J_next, t) -> begin
        u_opt = [clamp(0.0, ctrl.lb, ctrl.ub) for ctrl in controls]
        for _ in 1:100
            u_cur = u_opt
            u_new = copy(u_cur)
            get_control_value = let u_ref = u_cur
                (name, owner) -> u_ref[control_index[name]]
            end
            for ctrl in player_ctrls
                cw = get(ctrl_costs, ctrl.name, 0.0)
                if cw <= 0
                    continue
                end

                response = 0.0
                for link in filter(
                        candidate -> candidate.name == ctrl.name &&
                            candidate.player == player, g.controls
                    )
                    tr = _transition_by_name(g, link.transition)
                    source_comp, target_comp = _transition_source_target(tr)
                    source_mass = m[_sidx(g, source_comp)]
                    rate = source_mass > 1.0e-12 ?
                        _transition_rate(
                            g, tr, m, get_control_value;
                            skip_control = ctrl.name,
                            skip_input = source_comp
                        ) :
                        0.0
                    J_source = J_next[_sidx(g, source_comp)]
                    target_idx = _sidx(g, target_comp)
                    J_target = haskey(analytical, target_idx) ?
                        analytical[target_idx][t + 1] : J_next[target_idx]
                    response += _control_response_sign(link.modifier) * rate *
                        (J_target - J_source)
                end

                u_new[control_index[ctrl.name]] = clamp(response / cw, ctrl.lb, ctrl.ub)
            end

            maximum(abs.(u_new .- u_opt)) < 1.0e-10 && return u_new
            u_opt = u_new
        end
        u_opt
    end
end

"""
    generate_so_foc(game, T, Δt) -> Function

Generate the Social Optimum FOC. Differs from Nash by using the full social rate
(includes the m_S factor — the externality).
"""
function generate_so_foc(g::EpiGameNet, T::Float64, Δt::Float64)
    ctrl_costs = Dict{Symbol, Float64}()
    for ct in g.costs
        if ct.type == :quadratic_control
            ctrl_costs[ct.target] = ct.weight
        end
    end
    controls = _unique_controls(g)
    control_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(controls))

    return (m, λ_next, t) -> begin
        u_opt = [clamp(0.0, ctrl.lb, ctrl.ub) for ctrl in controls]
        for _ in 1:100
            u_cur = u_opt
            u_new = copy(u_cur)
            get_control_value = let u_ref = u_cur
                (name, owner) -> u_ref[control_index[name]]
            end
            for ctrl in controls
                cw = get(ctrl_costs, ctrl.name, 0.0)
                if cw <= 0
                    continue
                end

                response = 0.0
                for link in filter(candidate -> candidate.name == ctrl.name, g.controls)
                    tr = _transition_by_name(g, link.transition)
                    source_comp, target_comp = _transition_source_target(tr)
                    rate = _transition_rate(
                        g, tr, m, get_control_value;
                        skip_control = ctrl.name
                    )
                    λ_source = λ_next[_sidx(g, source_comp)]
                    λ_target = λ_next[_sidx(g, target_comp)]
                    response += _control_response_sign(link.modifier) * rate *
                        (λ_target - λ_source)
                end

                u_new[control_index[ctrl.name]] = clamp(response / cw, ctrl.lb, ctrl.ub)
            end

            maximum(abs.(u_new .- u_opt)) < 1.0e-10 && return u_new
            u_opt = u_new
        end
        u_opt
    end
end

"""Generate running cost function for a player."""
function generate_cost(g::EpiGameNet, player::Symbol)
    controls = _unique_controls(g)
    control_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(controls))
    return _generate_cost(g, player, control_index)
end

"""Generate total social running cost (sum over all players' costs)."""
function generate_social_cost(g::EpiGameNet)
    controls = _unique_controls(g)
    control_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(controls))
    return (m, u, t) -> begin
        length(u) == length(controls) ||
            throw(DimensionMismatch("Expected $(length(controls)) control values, got $(length(u))"))
        cost = 0.0
        for ct in g.costs
            if ct.type == :linear_state
                cost += ct.weight * m[_sidx(g, ct.target)]
            elseif ct.type == :quadratic_state
                cost += 0.5 * ct.weight * m[_sidx(g, ct.target)]^2
            elseif ct.type == :quadratic_control
                cidx = control_index[ct.target]
                cost += 0.5 * ct.weight * u[cidx]^2
            end
        end
        cost
    end
end

# Helper: precompute analytical J for simple compartments
function _precompute_analytical(g::EpiGameNet, player::Symbol, T::Float64, Δt::Float64)
    n_steps = round(Int, T / Δt)
    ts = range(0.0, T; length = n_steps + 1)
    state_costs = Dict{Symbol, Float64}()
    for ct in player_costs(g, player)
        if ct.type == :linear_state
            state_costs[ct.target] = get(state_costs, ct.target, 0.0) + ct.weight
        end
    end
    absorbing_zero = Set{Symbol}()
    analytical = Dict{Int, Vector{Float64}}()
    for (j, comp) in enumerate(g.compartments)
        out_tr = _exit_transitions(g, comp)
        if isempty(out_tr) && !haskey(state_costs, comp)
            push!(absorbing_zero, comp)
            analytical[j] = zeros(n_steps + 1)
        end
    end
    for (j, comp) in enumerate(g.compartments)
        haskey(analytical, j) && continue
        out_tr = _exit_transitions(g, comp)
        if length(out_tr) == 1
            tr = out_tr[1]
            ctrls = transition_controls(g, tr.name)
            if length(tr.inputs) == 1 && tr.inputs[1] == comp && isempty(ctrls) &&
                    length(tr.outputs) == 1 && (tr.outputs[1] in absorbing_zero)
                exit_rate = tr.rate
                cost = get(state_costs, comp, 0.0)
                if exit_rate > 0
                    analytical[j] = [
                        cost / exit_rate * (1 - exp(-exit_rate * (T - ts[t])))
                            for t in 1:(n_steps + 1)
                    ]
                end
            end
        end
    end
    return analytical
end

function _initial_state(g::EpiGameNet)
    m0 = [get(g.initial, s, 0.0) for s in g.compartments]
    if sum(m0) < 1.0 - 1.0e-10
        for (j, s) in enumerate(g.compartments)
            if !haskey(g.initial, s)
                m0[j] = 1.0 - sum(m0) + m0[j]
            end
        end
    end
    return m0
end

# --- High-level constructors ---

"""
    to_mfg_problem(game; T, Δt, type=:nash, player=nothing) -> MFGProblem

Generate an `MFGProblem` from the game schema.

- `type=:nash`: individual Nash MFG (requires `player`)
- `type=:social_optimum`: social planner's problem
"""
function to_mfg_problem(
        g::EpiGameNet; T::Float64, Δt::Float64,
        type::Symbol = :nash, player::Union{Symbol, Nothing} = nothing
    )
    if type == :nash
        player = player === nothing ? g.players[1] : player
        forward = generate_forward(g)
        backward = generate_nash_backward(g, player, T, Δt)
        foc = generate_nash_foc(g, player, T, Δt)
        cost = generate_cost(g, player)
    elseif type == :social_optimum
        forward = generate_forward(g)
        backward = generate_so_backward(g, T, Δt)
        foc = generate_so_foc(g, T, Δt)
        cost = generate_social_cost(g)
    else
        throw(InvalidGameNetError("Unknown type: $type. Use :nash or :social_optimum"))
    end

    n_steps = round(Int, T / Δt)
    m0 = _initial_state(g)
    J_terminal = zeros(ncompartments(g))

    controls = _unique_controls(g)
    lb = isempty(controls) ? 0.0 : minimum(c.lb for c in controls)
    ub = isempty(controls) ? 1.0 : maximum(c.ub for c in controls)

    return MFGProblem(n_steps, Δt, m0, J_terminal, forward, backward, foc, cost, (lb, ub))
end

"""
    to_stackelberg(game; leader, T, Δt, follower_player=nothing) -> StackelbergMFG

Generate a `StackelbergMFG` from a game with multiple players.
The `leader` player's controls become the outer optimization variables;
the remaining player(s) play Nash MFG as followers.
"""
function to_stackelberg(
        g::EpiGameNet; leader::Symbol, T::Float64, Δt::Float64,
        follower_player::Union{Symbol, Nothing} = nothing
    )
    follower = follower_player === nothing ?
        first(p for p in g.players if p != leader) : follower_player

    leader_ctrls = player_controls(g, leader)
    follower_ctrls = player_controls(g, follower)
    leader_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(leader_ctrls))
    follower_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(follower_ctrls))
    n_steps = round(Int, T / Δt)

    # make_follower: given leader's λ trajectory, build follower's Nash problem
    make_follower_fn = λ_traj -> begin
        forward = (m, u, t) -> begin
            length(u) == length(follower_ctrls) ||
                throw(DimensionMismatch("Expected $(length(follower_ctrls)) follower controls, got $(length(u))"))
            function get_control_value(name, owner)
                return owner == leader ? λ_traj[t][leader_index[name]] :
                    u[follower_index[name]]
            end
            dm = zeros(ncompartments(g))
            for tr in g.transitions
                rate = _transition_rate(g, tr, m, get_control_value)
                for s in tr.inputs
                    dm[_sidx(g, s)] -= rate
                end
                for s in tr.outputs
                    dm[_sidx(g, s)] += rate
                end
            end
            dm
        end

        # For backward/FOC, we need the follower's problem parameterized by λ
        # Reuse the schema-based generation with λ baked in
        backward = generate_nash_backward_with_leader(g, follower, leader, λ_traj, T, Δt)
        foc = generate_nash_foc_with_leader(g, follower, leader, λ_traj, T, Δt)
        cost = _generate_cost(g, follower, follower_index)

        m0 = _initial_state(g)

        fb = minimum(c.lb for c in follower_ctrls)
        fu = maximum(c.ub for c in follower_ctrls)

        MFGProblem(
            n_steps, Δt, m0, zeros(ncompartments(g)),
            forward, backward, foc, cost, (fb, fu)
        )
    end

    # Leader cost
    leader_cost_fn = (m_traj, λ_traj) -> begin
        cost = 0.0
        Δt_val = T / n_steps
        for t in 1:n_steps
            for ct in player_costs(g, leader)
                if ct.type == :linear_state
                    cost += ct.weight * m_traj[t][_sidx(g, ct.target)] * Δt_val
                elseif ct.type == :quadratic_state
                    cost += 0.5 * ct.weight * m_traj[t][_sidx(g, ct.target)]^2 * Δt_val
                elseif ct.type == :quadratic_control
                    cost += 0.5 * ct.weight * λ_traj[t][leader_index[ct.target]]^2 * Δt_val
                end
            end
        end
        cost
    end

    λ_lb = minimum(c.lb for c in leader_ctrls)
    λ_ub = maximum(c.ub for c in leader_ctrls)

    return StackelbergMFG(
        make_follower_fn, leader_cost_fn,
        length(leader_ctrls), (λ_lb, λ_ub), n_steps, T / n_steps
    )
end

# Helpers for Stackelberg: backward/FOC with leader's controls baked in
function generate_nash_backward_with_leader(g, follower, leader, λ_traj, T, Δt)
    nc = ncompartments(g)
    n_steps = round(Int, T / Δt)
    leader_ctrls = player_controls(g, leader)
    follower_ctrls = player_controls(g, follower)
    leader_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(leader_ctrls))
    follower_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(follower_ctrls))
    analytical = _precompute_analytical(g, follower, T, Δt)
    state_costs = Dict{Symbol, Float64}()
    ctrl_costs = Dict{Symbol, Float64}()
    for ct in player_costs(g, follower)
        if ct.type == :linear_state
            state_costs[ct.target] = get(state_costs, ct.target, 0.0) + ct.weight
        elseif ct.type == :quadratic_control
            ctrl_costs[ct.target] = ct.weight
        end
    end

    comp_ctrls = Dict{Symbol, Vector{Control}}()
    for comp in g.compartments
        exit_names = Set(tr.name for tr in _exit_transitions(g, comp))
        comp_ctrls[comp] = [
            ctrl
                for ctrl in follower_ctrls
                if any(
                    c.name == ctrl.name && c.player == follower &&
                    (c.transition in exit_names)
                    for c in g.controls
                )
        ]
    end

    return (m, J_next, u, t) -> begin
        length(u) == length(follower_ctrls) ||
            throw(DimensionMismatch("Expected $(length(follower_ctrls)) follower controls, got $(length(u))"))
        function get_control_value(name, owner)
            return owner == leader ? λ_traj[t][leader_index[name]] : u[follower_index[name]]
        end
        J = copy(J_next)
        for (j, comp) in enumerate(g.compartments)
            if haskey(analytical, j)
                J[j] = analytical[j][t]
                continue
            end
            driver = get(state_costs, comp, 0.0)
            for ctrl in comp_ctrls[comp]
                cw = get(ctrl_costs, ctrl.name, 0.0)
                if cw > 0
                    driver += 0.5 * cw * u[follower_index[ctrl.name]]^2
                end
            end
            for tr in outgoing_transitions(g, comp)
                source_comp, target_comp = _transition_source_target(tr)
                source_comp == comp || continue
                rate = _transition_rate(g, tr, m, get_control_value; skip_input = source_comp)
                J_target = J_next[_sidx(g, target_comp)]
                driver += rate * (J_target - J_next[j])
            end
            J[j] = J_next[j] + driver * Δt
        end
        J
    end
end

function generate_nash_foc_with_leader(g, follower, leader, λ_traj, T, Δt)
    leader_ctrls = player_controls(g, leader)
    follower_ctrls = player_controls(g, follower)
    leader_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(leader_ctrls))
    follower_index = Dict(ctrl.name => idx for (idx, ctrl) in enumerate(follower_ctrls))
    ctrl_costs = Dict{Symbol, Float64}()
    for ct in player_costs(g, follower)
        if ct.type == :quadratic_control
            ctrl_costs[ct.target] = ct.weight
        end
    end
    analytical = _precompute_analytical(g, follower, T, Δt)

    return (m, J_next, t) -> begin
        u_opt = [clamp(0.0, ctrl.lb, ctrl.ub) for ctrl in follower_ctrls]
        for _ in 1:100
            u_cur = u_opt
            u_new = copy(u_cur)
            get_control_value = let u_ref = u_cur
                (name, owner) -> owner == leader ? λ_traj[t][leader_index[name]] :
                    u_ref[follower_index[name]]
            end
            for ctrl in follower_ctrls
                cw = get(ctrl_costs, ctrl.name, 0.0)
                cw <= 0 && continue

                response = 0.0
                for link in filter(
                        candidate -> candidate.name == ctrl.name &&
                            candidate.player == follower, g.controls
                    )
                    tr = _transition_by_name(g, link.transition)
                    source_comp, target_comp = _transition_source_target(tr)
                    source_mass = m[_sidx(g, source_comp)]
                    rate = source_mass > 1.0e-12 ?
                        _transition_rate(
                            g, tr, m, get_control_value;
                            skip_control = ctrl.name,
                            skip_input = source_comp
                        ) :
                        0.0
                    J_source = J_next[_sidx(g, source_comp)]
                    target_idx = _sidx(g, target_comp)
                    J_target = haskey(analytical, target_idx) ?
                        analytical[target_idx][t + 1] : J_next[target_idx]
                    response += _control_response_sign(link.modifier) * rate *
                        (J_target - J_source)
                end

                u_new[follower_index[ctrl.name]] = clamp(response / cw, ctrl.lb, ctrl.ub)
            end

            maximum(abs.(u_new .- u_opt)) < 1.0e-10 && return u_new
            u_opt = u_new
        end
        u_opt
    end
end

# --- Composition: add a leader to get Stackelberg ---

"""
    add_leader!(game, player, controls, costs) -> EpiGameNet

Add a leader player with controls and costs to an existing game.
This transforms a Nash game into a Stackelberg game by composition:
`Stackelberg = Leader ; Nash`.

The leader's controls modify existing transitions (e.g., lockdown modifies
infection), and the leader's costs reflect the regulator's objective.
"""
function add_leader!(
        g::EpiGameNet, player::Symbol;
        controls::Vector{<:NamedTuple} = NamedTuple[],
        costs::Vector{<:NamedTuple} = NamedTuple[]
    )
    add_player!(g, player)
    for c in controls
        add_control!(
            g, c.name, player, c.transition;
            lb = get(c, :lb, 0.0), ub = get(c, :ub, 1.0),
            modifier = get(c, :modifier, :complement)
        )
    end
    for c in costs
        add_cost!(g, c.name, player, c.type, c.target, c.weight)
    end
    return g
end
