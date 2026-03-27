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

# --- Schema types ---

"""A transition in the epidemiological dynamics (a Petri net transition)."""
struct Transition
    name::Symbol
    rate::Float64
    inputs::Vector{Symbol}    # consumed compartments (reactants)
    outputs::Vector{Symbol}   # produced compartments (products)
end

"""A control variable owned by a player that multiplicatively modifies a transition.
The control enters as `(1 - c)` factor on the transition rate."""
struct Control
    name::Symbol
    player::Symbol
    transition::Symbol        # which transition this control modifies
    lb::Float64
    ub::Float64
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
EpiGameNet(compartments::Vector{Symbol}) =
    EpiGameNet(compartments, Transition[], Symbol[], Control[], CostTerm[], Dict{Symbol,Float64}())

# --- Mutation API ---

"""Add a transition (Petri net reaction)."""
function add_transition!(g::EpiGameNet, name::Symbol, rate::Real,
                         inputs::Vector{Symbol}, outputs::Vector{Symbol})
    push!(g.transitions, Transition(name, Float64(rate), inputs, outputs))
    g
end

"""Add a player."""
function add_player!(g::EpiGameNet, name::Symbol)
    push!(g.players, name)
    g
end

"""Add a control variable."""
function add_control!(g::EpiGameNet, name::Symbol, player::Symbol,
                      transition::Symbol; lb=0.0, ub=1.0)
    push!(g.controls, Control(name, player, transition, lb, ub))
    g
end

"""Add a cost term."""
function add_cost!(g::EpiGameNet, name::Symbol, player::Symbol,
                   type::Symbol, target::Symbol, weight::Real)
    push!(g.costs, CostTerm(name, player, type, target, Float64(weight)))
    g
end

"""Set initial condition for a compartment."""
function set_initial!(g::EpiGameNet, compartment::Symbol, value::Real)
    g.initial[compartment] = Float64(value)
    g
end

# --- Inspection API ---

"""Number of compartments."""
ncompartments(g::EpiGameNet) = length(g.compartments)
"""Number of transitions."""
ntransitions(g::EpiGameNet) = length(g.transitions)
"""Number of players."""
nplayers(g::EpiGameNet) = length(g.players)
"""Number of controls."""
ncontrols(g::EpiGameNet) = length(g.controls)
"""Number of cost terms."""
ncosts(g::EpiGameNet) = length(g.costs)

"""Controls belonging to a player."""
player_controls(g::EpiGameNet, p::Symbol) = filter(c -> c.player == p, g.controls)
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
        ctrl_str = isempty(ctrls) ? "" : " × " * join(["(1-$(c.name))" for c in ctrls], " × ")
        println(io, "    $(tr.name): $(join(tr.inputs, " + ")) → $(join(tr.outputs, " + "))  [rate=$(tr.rate)$ctrl_str]")
    end
    println(io, "  Players ($(nplayers(g))): ", join(g.players, ", "))
    for p in g.players
        ctrls = player_controls(g, p)
        costs_p = player_costs(g, p)
        if !isempty(ctrls)
            println(io, "    $(p) controls: ", join(["$(c.name) ∈ [$(c.lb), $(c.ub)] on $(c.transition)" for c in ctrls], "; "))
        end
        if !isempty(costs_p)
            println(io, "    $(p) costs: ", join(["$(c.weight)·$(c.type)($(c.target))" for c in costs_p], " + "))
        end
    end
    if !isempty(g.initial)
        println(io, "  Initial: ", join(["$k=$v" for (k,v) in sort(collect(g.initial), by=first)], ", "))
    end
end

# --- Code generation ---

"""Index of compartment in the state vector."""
_sidx(g::EpiGameNet, s::Symbol) = findfirst(==(s), g.compartments)

"""Index of control in the control vector."""
_cidx(g::EpiGameNet, c::Symbol) = findfirst(x -> x.name == c, g.controls)

"""
    generate_forward(game) -> Function

Generate forward dynamics `(m, u, t) -> dm` from the game schema.
Analogous to AlgebraicPetri's `vectorfield()`.

For each transition, the rate is: `base_rate × ∏(1-cᵢ) × ∏(m_input)` (mass action with control modifiers).
The stoichiometry subtracts inputs and adds outputs.
"""
function generate_forward(g::EpiGameNet)
    nc = ncompartments(g)
    (m, u, t) -> begin
        dm = zeros(nc)
        for tr in g.transitions
            rate = tr.rate
            # Control modifiers: multiply by (1-c) for each control on this transition
            for ctrl in transition_controls(g, tr.name)
                cidx = _cidx(g, ctrl.name)
                rate *= (1 - u[cidx])
            end
            # Mass action: multiply by each input compartment
            for s in tr.inputs
                rate *= m[_sidx(g, s)]
            end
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
    nc = ncompartments(g)
    n_steps = round(Int, T / Δt)
    ts = range(0.0, T, length=n_steps + 1)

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

    # Identify analytical compartments: single linear exit, constant cost, no control
    analytical = Dict{Int, Vector{Float64}}()
    for (j, comp) in enumerate(g.compartments)
        out_tr = outgoing_transitions(g, comp)
        if length(out_tr) == 1
            tr = out_tr[1]
            ctrls = transition_controls(g, tr.name)
            # Linear exit: the only input is this compartment, no other inputs
            if length(tr.inputs) == 1 && tr.inputs[1] == comp && isempty(ctrls)
                exit_rate = tr.rate
                cost = get(state_costs, comp, 0.0)
                if exit_rate > 0
                    J_pre = [cost / exit_rate * (1 - exp(-exit_rate * (T - ts[t]))) for t in 1:n_steps+1]
                    analytical[j] = J_pre
                end
            end
        elseif isempty(out_tr) && !haskey(state_costs, comp)
            # No exits, no costs → J = 0
            analytical[j] = zeros(n_steps + 1)
        end
    end

    (m, J_next, u, t) -> begin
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
            # Quadratic control cost (for controls owned by this player)
            for ctrl in player_controls(g, player)
                cidx = _cidx(g, ctrl.name)
                cw = get(ctrl_costs, ctrl.name, 0.0)
                if cw > 0
                    driver += 0.5 * cw * u[cidx]^2
                end
            end
            # Transition terms: for each transition OUT of this compartment
            for tr in outgoing_transitions(g, comp)
                # Compute rate (individual perspective: divide out this compartment)
                rate = tr.rate
                for ctrl in transition_controls(g, tr.name)
                    cidx = _cidx(g, ctrl.name)
                    rate *= (1 - u[cidx])
                end
                # Mass action without the current compartment (individual rate)
                for s in tr.inputs
                    if s != comp
                        rate *= m[_sidx(g, s)]
                    end
                end
                # Value gap: J_target - J_source
                # Target is the first output compartment that differs from source
                target_comp = nothing
                for s in tr.outputs
                    if s != comp
                        target_comp = s
                        break
                    end
                end
                if target_comp === nothing
                    # Self-loop: target = source (e.g., catalytic I in infection)
                    continue
                end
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
    # State costs (linear)
    state_costs = Dict{Symbol, Float64}()
    for ct in g.costs
        if ct.type == :linear_state
            state_costs[ct.target] = get(state_costs, ct.target, 0.0) + ct.weight
        end
    end

    (m, λ_next, u, t) -> begin
        λ = copy(λ_next)
        for (j, comp) in enumerate(g.compartments)
            driver = 0.0
            # ∂cost/∂m_j
            driver += get(state_costs, comp, 0.0)
            # ∂dynamics/∂m_j terms (costate equation)
            for tr in g.transitions
                rate = tr.rate
                for ctrl in transition_controls(g, tr.name)
                    cidx = _cidx(g, ctrl.name)
                    rate *= (1 - u[cidx])
                end
                # Mass action partial derivative w.r.t. m_j
                if comp ∈ tr.inputs
                    partial = rate
                    for s in tr.inputs
                        if s != comp
                            partial *= m[_sidx(g, s)]
                        end
                    end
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
            # Also recovery-type transitions where comp is NOT an input
            # but appears in the output → need ∂/∂m_j of the recovery flow
            for tr in g.transitions
                if comp ∉ tr.inputs
                    # Check if this transition produces or consumes comp
                    for s in tr.inputs
                        if _sidx(g, s) == j
                            # This shouldn't happen since comp ∉ tr.inputs
                        end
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

    n_steps = round(Int, T / Δt)
    ts = range(0.0, T, length=n_steps + 1)

    # Precompute analytical J for compartments that have them
    analytical = _precompute_analytical(g, player, T, Δt)

    (m, J_next, t) -> begin
        u_opt = zeros(ncontrols(g))
        for (cidx, ctrl) in enumerate(g.controls)
            if ctrl.player != player
                continue
            end
            cw = get(ctrl_costs, ctrl.name, 0.0)
            if cw <= 0
                continue
            end
            # Find the transition this control modifies
            tr = nothing
            for tr_candidate in g.transitions
                if tr_candidate.name == ctrl.transition
                    tr = tr_candidate
                    break
                end
            end
            tr === nothing && continue

            # Compute rate without this control (but with other controls)
            rate = tr.rate
            for other_ctrl in transition_controls(g, tr.name)
                if other_ctrl.name != ctrl.name
                    other_cidx = _cidx(g, other_ctrl.name)
                    rate *= (1 - u_opt[other_cidx])  # approximate: use current u_opt
                end
            end

            # Mass action rate (individual perspective)
            source_comp = nothing
            target_comp = nothing
            for s in tr.inputs
                rate *= m[_sidx(g, s)]
            end
            # For individual FOC: divide out the player's compartment
            # The individual faces rate = base_rate * other_inputs
            # Find source (player's compartment) and target
            source_comp = tr.inputs[1]  # first input is the "source" compartment
            for s in tr.outputs
                if s != source_comp
                    target_comp = s
                    break
                end
            end

            # Individual rate: divide by source compartment
            if m[_sidx(g, source_comp)] > 1e-12
                indiv_rate = rate / m[_sidx(g, source_comp)]
            else
                indiv_rate = 0.0
            end

            # Value gap
            J_source = J_next[_sidx(g, source_comp)]
            J_target = haskey(analytical, _sidx(g, target_comp)) ?
                       analytical[_sidx(g, target_comp)][t+1] : J_next[_sidx(g, target_comp)]

            u_opt[cidx] = clamp(indiv_rate * (J_target - J_source) / cw, ctrl.lb, ctrl.ub)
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

    (m, λ_next, t) -> begin
        u_opt = zeros(ncontrols(g))
        for (cidx, ctrl) in enumerate(g.controls)
            cw = get(ctrl_costs, ctrl.name, 0.0)
            if cw <= 0
                continue
            end
            tr = nothing
            for tr_candidate in g.transitions
                if tr_candidate.name == ctrl.transition
                    tr = tr_candidate
                    break
                end
            end
            tr === nothing && continue

            # Social rate: full mass action (no dividing by compartment)
            rate = tr.rate
            for other_ctrl in transition_controls(g, tr.name)
                if other_ctrl.name != ctrl.name
                    other_cidx = _cidx(g, other_ctrl.name)
                    rate *= (1 - u_opt[other_cidx])
                end
            end
            for s in tr.inputs
                rate *= m[_sidx(g, s)]
            end

            # Costate gap
            source_comp = tr.inputs[1]
            target_comp = nothing
            for s in tr.outputs
                if s != source_comp
                    target_comp = s
                    break
                end
            end
            target_comp === nothing && continue

            λ_source = λ_next[_sidx(g, source_comp)]
            λ_target = λ_next[_sidx(g, target_comp)]
            u_opt[cidx] = clamp(rate * (λ_target - λ_source) / cw, ctrl.lb, ctrl.ub)
        end
        u_opt
    end
end

"""Generate running cost function for a player."""
function generate_cost(g::EpiGameNet, player::Symbol)
    (m, u, t) -> begin
        cost = 0.0
        for ct in player_costs(g, player)
            if ct.type == :linear_state
                cost += ct.weight * m[_sidx(g, ct.target)]
            elseif ct.type == :quadratic_state
                cost += 0.5 * ct.weight * m[_sidx(g, ct.target)]^2
            elseif ct.type == :quadratic_control
                cidx = _cidx(g, ct.target)
                cost += 0.5 * ct.weight * u[cidx]^2
            end
        end
        cost
    end
end

"""Generate total social running cost (sum over all players' costs)."""
function generate_social_cost(g::EpiGameNet)
    (m, u, t) -> begin
        cost = 0.0
        for ct in g.costs
            if ct.type == :linear_state
                cost += ct.weight * m[_sidx(g, ct.target)]
            elseif ct.type == :quadratic_state
                cost += 0.5 * ct.weight * m[_sidx(g, ct.target)]^2
            elseif ct.type == :quadratic_control
                cidx = _cidx(g, ct.target)
                cost += 0.5 * ct.weight * u[cidx]^2
            end
        end
        cost
    end
end

# Helper: precompute analytical J for simple compartments
function _precompute_analytical(g::EpiGameNet, player::Symbol, T::Float64, Δt::Float64)
    n_steps = round(Int, T / Δt)
    ts = range(0.0, T, length=n_steps + 1)
    state_costs = Dict{Symbol, Float64}()
    for ct in player_costs(g, player)
        if ct.type == :linear_state
            state_costs[ct.target] = get(state_costs, ct.target, 0.0) + ct.weight
        end
    end
    analytical = Dict{Int, Vector{Float64}}()
    for (j, comp) in enumerate(g.compartments)
        out_tr = outgoing_transitions(g, comp)
        if length(out_tr) == 1
            tr = out_tr[1]
            ctrls = transition_controls(g, tr.name)
            if length(tr.inputs) == 1 && tr.inputs[1] == comp && isempty(ctrls)
                exit_rate = tr.rate
                cost = get(state_costs, comp, 0.0)
                if exit_rate > 0
                    analytical[j] = [cost / exit_rate * (1 - exp(-exit_rate * (T - ts[t]))) for t in 1:n_steps+1]
                end
            end
        elseif isempty(out_tr) && !haskey(state_costs, comp)
            analytical[j] = zeros(n_steps + 1)
        end
    end
    analytical
end

# --- High-level constructors ---

"""
    to_mfg_problem(game; T, Δt, type=:nash, player=nothing) -> MFGProblem

Generate an `MFGProblem` from the game schema.

- `type=:nash`: individual Nash MFG (requires `player`)
- `type=:social_optimum`: social planner's problem
"""
function to_mfg_problem(g::EpiGameNet; T::Float64, Δt::Float64,
                         type::Symbol=:nash, player::Union{Symbol,Nothing}=nothing)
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
        error("Unknown type: $type. Use :nash or :social_optimum")
    end

    n_steps = round(Int, T / Δt)
    m0 = [get(g.initial, s, 0.0) for s in g.compartments]
    # Fill in R if missing
    if sum(m0) < 1.0 - 1e-10
        for (j, s) in enumerate(g.compartments)
            if !haskey(g.initial, s)
                m0[j] = 1.0 - sum(m0) + m0[j]
            end
        end
    end
    J_terminal = zeros(ncompartments(g))

    # Control bounds (use first control's bounds for simplicity)
    lb = minimum(c.lb for c in g.controls)
    ub = maximum(c.ub for c in g.controls)

    MFGProblem(n_steps, Δt, m0, J_terminal, forward, backward, foc, cost, (lb, ub))
end

"""
    to_stackelberg(game; leader, T, Δt, follower_player=nothing) -> StackelbergMFG

Generate a `StackelbergMFG` from a game with multiple players.
The `leader` player's controls become the outer optimization variables;
the remaining player(s) play Nash MFG as followers.
"""
function to_stackelberg(g::EpiGameNet; leader::Symbol, T::Float64, Δt::Float64,
                         follower_player::Union{Symbol,Nothing}=nothing)
    follower = follower_player === nothing ?
        first(p for p in g.players if p != leader) : follower_player

    leader_ctrls = player_controls(g, leader)
    n_steps = round(Int, T / Δt)

    # make_follower: given leader's λ trajectory, build follower's Nash problem
    make_follower_fn = λ_traj -> begin
        # Create a modified game where leader's controls are fixed to λ
        g_fixed = deepcopy(g)
        # Remove leader's controls and bake them into rates
        # Actually: create an MFGProblem where the leader's controls are parameters
        forward = (m, u, t) -> begin
            # u has only follower controls; λ comes from λ_traj
            dm = zeros(ncompartments(g))
            for tr in g.transitions
                rate = tr.rate
                for ctrl in transition_controls(g, tr.name)
                    if ctrl.player == leader
                        lidx = findfirst(c -> c.name == ctrl.name, leader_ctrls)
                        rate *= (1 - λ_traj[t][lidx])
                    else
                        cidx = findfirst(c -> c.name == ctrl.name && c.player != leader, g.controls)
                        if cidx !== nothing
                            rate *= (1 - u[cidx])
                        end
                    end
                end
                for s in tr.inputs
                    rate *= m[_sidx(g, s)]
                end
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
        follower_ctrls = [c for c in g.controls if c.player == follower]
        n_fc = length(follower_ctrls)

        backward = generate_nash_backward_with_leader(g, follower, leader, λ_traj, T, Δt)
        foc = generate_nash_foc_with_leader(g, follower, leader, λ_traj, T, Δt)
        cost = generate_cost(g, follower)

        m0 = [get(g.initial, s, 0.0) for s in g.compartments]
        if sum(m0) < 1.0 - 1e-10
            for (j, s) in enumerate(g.compartments)
                if !haskey(g.initial, s)
                    m0[j] = 1.0 - sum(m0) + m0[j]
                end
            end
        end

        fb = minimum(c.lb for c in follower_ctrls)
        fu = maximum(c.ub for c in follower_ctrls)

        MFGProblem(n_steps, Δt, m0, zeros(ncompartments(g)),
                   forward, backward, foc, cost, (fb, fu))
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
                    lidx = findfirst(c -> c.name == ct.target, leader_ctrls)
                    cost += 0.5 * ct.weight * λ_traj[t][lidx]^2 * Δt_val
                end
            end
        end
        cost
    end

    λ_lb = minimum(c.lb for c in leader_ctrls)
    λ_ub = maximum(c.ub for c in leader_ctrls)

    StackelbergMFG(make_follower_fn, leader_cost_fn,
                   length(leader_ctrls), (λ_lb, λ_ub), n_steps, T / n_steps)
end

# Helpers for Stackelberg: backward/FOC with leader's controls baked in
function generate_nash_backward_with_leader(g, follower, leader, λ_traj, T, Δt)
    nc = ncompartments(g)
    n_steps = round(Int, T / Δt)
    leader_ctrls = player_controls(g, leader)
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

    (m, J_next, u, t) -> begin
        J = copy(J_next)
        for (j, comp) in enumerate(g.compartments)
            if haskey(analytical, j)
                J[j] = analytical[j][t]
                continue
            end
            driver = get(state_costs, comp, 0.0)
            for ctrl in player_controls(g, follower)
                cw = get(ctrl_costs, ctrl.name, 0.0)
                if cw > 0
                    fidx = findfirst(c -> c.name == ctrl.name && c.player == follower, g.controls)
                    fidx_u = findfirst(c -> c.name == ctrl.name, [c for c in g.controls if c.player == follower])
                    if fidx_u !== nothing
                        driver += 0.5 * cw * u[fidx_u]^2
                    end
                end
            end
            for tr in outgoing_transitions(g, comp)
                rate = tr.rate
                for ctrl in transition_controls(g, tr.name)
                    if ctrl.player == leader
                        lidx = findfirst(c -> c.name == ctrl.name, leader_ctrls)
                        rate *= (1 - λ_traj[t][lidx])
                    elseif ctrl.player == follower
                        fidx = findfirst(c -> c.name == ctrl.name, [c for c in g.controls if c.player == follower])
                        if fidx !== nothing
                            rate *= (1 - u[fidx])
                        end
                    end
                end
                for s in tr.inputs
                    if s != comp
                        rate *= m[_sidx(g, s)]
                    end
                end
                target_comp = nothing
                for s in tr.outputs
                    if s != comp; target_comp = s; break; end
                end
                target_comp === nothing && continue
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
    follower_ctrls = [c for c in g.controls if c.player == follower]
    ctrl_costs = Dict{Symbol, Float64}()
    for ct in player_costs(g, follower)
        if ct.type == :quadratic_control
            ctrl_costs[ct.target] = ct.weight
        end
    end
    analytical = _precompute_analytical(g, follower, T, Δt)

    (m, J_next, t) -> begin
        u_opt = zeros(length(follower_ctrls))
        for (fidx, ctrl) in enumerate(follower_ctrls)
            cw = get(ctrl_costs, ctrl.name, 0.0)
            cw <= 0 && continue
            tr = nothing
            for tr_c in g.transitions
                if tr_c.name == ctrl.transition; tr = tr_c; break; end
            end
            tr === nothing && continue

            rate = tr.rate
            for other_ctrl in transition_controls(g, tr.name)
                if other_ctrl.player == leader
                    lidx = findfirst(c -> c.name == other_ctrl.name, leader_ctrls)
                    rate *= (1 - λ_traj[t][lidx])
                end
            end
            for s in tr.inputs
                rate *= m[_sidx(g, s)]
            end
            source_comp = tr.inputs[1]
            if m[_sidx(g, source_comp)] > 1e-12
                indiv_rate = rate / m[_sidx(g, source_comp)]
            else
                indiv_rate = 0.0
            end
            target_comp = nothing
            for s in tr.outputs
                if s != source_comp; target_comp = s; break; end
            end
            target_comp === nothing && continue

            J_source = J_next[_sidx(g, source_comp)]
            J_target = haskey(analytical, _sidx(g, target_comp)) ?
                       analytical[_sidx(g, target_comp)][t+1] : J_next[_sidx(g, target_comp)]
            u_opt[fidx] = clamp(indiv_rate * (J_target - J_source) / cw, ctrl.lb, ctrl.ub)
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
function add_leader!(g::EpiGameNet, player::Symbol;
                     controls::Vector{<:NamedTuple}=NamedTuple[],
                     costs::Vector{<:NamedTuple}=NamedTuple[])
    add_player!(g, player)
    for c in controls
        add_control!(g, c.name, player, c.transition; lb=get(c, :lb, 0.0), ub=get(c, :ub, 1.0))
    end
    for c in costs
        add_cost!(g, c.name, player, c.type, c.target, c.weight)
    end
    g
end
