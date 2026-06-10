#=
Mean Field Games: forward-backward ODE framework for epidemic control.

The MFG structure maps to the lens/open game framework:
- Forward (Kolmogorov): population state m(t) flows forward  →
- Backward (HJB):       value function J(t) flows backward   ←
- FOC coupling:         u*(t) = h(m(t), J(t+1))

Nash MFG equilibrium = fixed point of the forward-backward sweep.
Social optimum = same structure with planner's costate equations.
Stackelberg = leader ; follower (sequential composition).
=#

"""
    MFGProblem

Defines a mean field game problem with forward-backward ODE structure.

The forward dynamics describe population evolution; the backward dynamics
describe the value function (Nash) or social costate (SO). The FOC couples them.
"""
struct MFGProblem
    n_steps::Int
    Δt::Float64
    m0::Vector{Float64}
    J_terminal::Vector{Float64}
    forward_dynamics::Function    # (m, u, t) -> Δm per unit time
    backward_dynamics::Function   # (m, J_next, u, t) -> J_t
    optimal_control::Function     # (m, J_next, t) -> u*
    running_cost::Function        # (m, u, t) -> scalar
    control_bounds::Tuple{Float64, Float64}
end

"""Solution returned by MFG solvers."""
struct MFGSolution
    m_traj::Vector{Vector{Float64}}
    J_traj::Vector{Vector{Float64}}
    u_traj::Vector{Vector{Float64}}
    cost::Float64
    converged::Bool
    iterations::Int
end

"""Stackelberg MFG: leader chooses λ, followers play Nash MFG under λ."""
struct StackelbergMFG
    make_follower::Function  # λ_traj -> MFGProblem (parameterized follower)
    leader_cost::Function    # (m_traj, λ_traj) -> scalar
    λ_dim::Int
    λ_bounds::Tuple{Float64, Float64}
    n_steps::Int
    Δt::Float64
end

# --- Core Sweeps ---

"""Forward sweep: simulate population dynamics given control trajectory."""
function forward_sweep(prob::MFGProblem, u_traj)
    m_traj = Vector{Vector{Float64}}(undef, prob.n_steps + 1)
    m_traj[1] = copy(prob.m0)
    for t in 1:prob.n_steps
        dm = prob.forward_dynamics(m_traj[t], u_traj[t], t)
        m_traj[t+1] = m_traj[t] .+ dm .* prob.Δt
    end
    m_traj
end

"""Backward sweep: compute value/costate trajectory given state and control."""
function backward_sweep(prob::MFGProblem, m_traj, u_traj)
    J_traj = Vector{Vector{Float64}}(undef, prob.n_steps + 1)
    J_traj[prob.n_steps + 1] = copy(prob.J_terminal)
    for t in prob.n_steps:-1:1
        J_traj[t] = prob.backward_dynamics(m_traj[t], J_traj[t+1], u_traj[t], t)
    end
    J_traj
end

"""Compute optimal control from FOC given state and value trajectories."""
function compute_control(prob::MFGProblem, m_traj, J_traj)
    u_traj = Vector{Vector{Float64}}(undef, prob.n_steps)
    for t in 1:prob.n_steps
        u_raw = prob.optimal_control(m_traj[t], J_traj[t+1], t)
        u_traj[t] = clamp.(u_raw, prob.control_bounds[1], prob.control_bounds[2])
    end
    u_traj
end

"""Compute total running cost along a trajectory."""
function total_cost(prob::MFGProblem, m_traj, u_traj)
    sum(prob.running_cost(m_traj[t], u_traj[t], t) * prob.Δt for t in 1:prob.n_steps)
end

# --- Solvers ---

"""
    solve_nash_mfg(prob; maxiter=200, tol=1e-4, damping=0.3) -> MFGSolution

Solve Nash MFG equilibrium via damped forward-backward sweep iteration.

At each iteration:
1. Forward sweep: compute m(t) from current control u(t)
2. Backward sweep: compute J(t) from m(t) and u(t)
3. Update u(t) via FOC: u*(t) = h(m(t), J(t+1))
4. Damped update: u ← (1-α)u + αu*
"""
function solve_nash_mfg(prob::MFGProblem; maxiter=200, tol=1e-4, damping=0.3, verbose=false)
    n = prob.n_steps
    cdim = length(prob.optimal_control(prob.m0, prob.J_terminal, 1))
    u_traj = [zeros(cdim) for _ in 1:n]

    local m_traj, J_traj
    for iter in 1:maxiter
        m_traj = forward_sweep(prob, u_traj)
        J_traj = backward_sweep(prob, m_traj, u_traj)
        u_new = compute_control(prob, m_traj, J_traj)

        diff = maximum(maximum(abs.(u_new[t] .- u_traj[t])) for t in 1:n)
        if verbose && (iter <= 5 || iter % 20 == 0)
            @printf("  Iter %4d: max|Δu| = %.4e\n", iter, diff)
        end

        u_traj = [(1 - damping) .* u_traj[t] .+ damping .* u_new[t] for t in 1:n]

        if diff < tol
            # Final sweep with converged control
            m_traj = forward_sweep(prob, u_traj)
            J_traj = backward_sweep(prob, m_traj, u_traj)
            cost = total_cost(prob, m_traj, u_traj)
            return MFGSolution(m_traj, J_traj, u_traj, cost, true, iter)
        end
    end

    m_traj = forward_sweep(prob, u_traj)
    J_traj = backward_sweep(prob, m_traj, u_traj)
    cost = total_cost(prob, m_traj, u_traj)
    MFGSolution(m_traj, J_traj, u_traj, cost, false, maxiter)
end

"""
    solve_social_optimum(prob; maxiter=200, tol=1e-4, damping=0.3) -> MFGSolution

Solve the social optimum using the same forward-backward sweep structure,
but with the planner's costate equations (provided in `prob.backward_dynamics`).

The caller should construct an MFGProblem with the social planner's backward
dynamics and FOC, which differ from the individual's by internalizing externalities.
"""
function solve_social_optimum(prob::MFGProblem; maxiter=200, tol=1e-4, damping=0.3, verbose=false)
    # Same algorithm — the difference is in the backward_dynamics and optimal_control
    solve_nash_mfg(prob; maxiter, tol, damping, verbose)
end

"""
    mean_field_trace(br, m0; damping=0.5, maxiter=200, tol=1e-8, verbose=false) -> NamedTuple

Mean-field feedback as an explicit **fixed-point** combinator. Given a
best-response map `br : m -> m′` — the realized population aggregate that results
when every agent best-responds to an assumed aggregate `m` — iterate the damped
Picard scheme `m ← (1-α)·m + α·br(m)` from `m0` until `m ≈ br(m)`. Returns
`(fixedpoint, residual, iterations, converged)`.

This is the self-referential coupling that `initial_plan.md` calls the
"mean field trace": the population distribution feeds back into itself, and the
equilibrium is the fixed point `BR(m*) = m*`.

# Why this is NOT advertised as a categorical trace
This is a **Banach/Picard fixed point**. It exists and is unique only when the
(damped) map is a contraction, and it does **not** in general satisfy the trace
axioms — yanking, superposing/strength, vanishing, and dinaturality — required of
the feedback operator `Tr` in a *traced* monoidal category. It is exposed as its
own named operator precisely so that "mean-field feedback" is a first-class,
honestly-labelled construct, kept distinct from the genuine symmetric-monoidal
structure on `Lens`/`OpenGame` (`⊗`, `braid`, associator/unitors), whose
coherence *is* proved (see `proofs/.../MonoidalLens.lean`). Promoting it to a
real categorical trace would require establishing those axioms for the feedback
wire, which the README flags as outstanding work.

`br` may return a scalar or an `AbstractArray`; convergence is measured in the
sup-norm of the update.
"""
function mean_field_trace(br::Function, m0; damping::Float64=0.5,
                          maxiter::Int=200, tol::Float64=1e-8, verbose::Bool=false)
    supnorm(x) = x isa AbstractArray ? maximum(abs.(x)) : abs(x)
    m = m0
    residual = Inf
    iter = 0
    for it in 1:maxiter
        iter = it
        m_br = br(m)
        m_new = (1 - damping) .* m .+ damping .* m_br
        residual = supnorm(m_new .- m)
        if verbose && (it <= 5 || it % 20 == 0)
            @printf("  MF trace iter %4d: residual = %.4e\n", it, residual)
        end
        m = m_new
        if residual < tol
            return (fixedpoint=m, residual=residual, iterations=iter, converged=true)
        end
    end
    (fixedpoint=m, residual=residual, iterations=iter, converged=false)
end

"""
    solve_stackelberg_mfg(stack; maxiter=100, tol=1e-3, lr=0.01, n_basis=20,
                          fd_step=1e-4, inner_tol=1e-9, inner_maxiter=300,
                          linesearch=true) -> NamedTuple

Solve Stackelberg MFG via projected gradient descent on the leader's policy λ(t).

The leader's policy is parameterized with `n_basis` piecewise-constant segments
(instead of one variable per time step), reducing the gradient dimension from
`n_steps` to `n_basis`. Each **central-difference** gradient component costs two
inner Nash solves, so a full gradient is `2·n_basis·λ_dim` inner solves.

# Numerical conditioning
The leader gradient is taken through the follower fixed point, so the finite
difference must sit *above* the inner solver's noise floor. With central
differences the truncation error is `O(fd_step²)` while the noise transmitted
from the inner solver is `O(inner_tol / fd_step)`. We therefore default to a
**tight inner tolerance** (`inner_tol = 1e-9`) and a **moderate step**
(`fd_step = 1e-4`), giving noise `~1e-5` and truncation `~1e-8` — a usable
gradient, unlike a one-sided `1e-5` step against a `1e-4` inner solve (where the
noise swamps the signal).

# Robustness
A backtracking line search (`linesearch=true`) halves the step until the leader
cost decreases (Armijo-style sufficient-decrease test), so a single fixed `lr`
need not be tuned per problem. Set `linesearch=false` to recover plain
fixed-step descent.

At each iteration:
1. Expand basis weights to a full λ trajectory.
2. Solve the follower Nash MFG given λ (to tolerance `inner_tol`).
3. Evaluate the leader's cost.
4. Take a projected central-difference gradient step (with optional line search).
"""
function solve_stackelberg_mfg(stack::StackelbergMFG;
                                maxiter=100, tol=1e-3, lr=0.01, verbose=false,
                                n_basis::Int=20, fd_step::Float64=1e-4,
                                inner_tol::Float64=1e-9, inner_maxiter::Int=300,
                                linesearch::Bool=true)
    n = stack.n_steps
    ε = fd_step

    # Piecewise-constant basis: n_basis segments over [1, n]
    K = min(n_basis, n)
    seg_size = n / K
    function expand_weights(w)
        # w is Vector of K vectors (each λ_dim), expand to n time steps
        [w[min(K, 1 + floor(Int, (t-1) / seg_size))] for t in 1:n]
    end

    project(w) = [clamp.(wk, stack.λ_bounds[1], stack.λ_bounds[2]) for wk in w]

    # Initialize basis weights at zero (= no lockdown)
    weights = [zeros(stack.λ_dim) for _ in 1:K]

    function eval_leader(w)
        λ_traj = expand_weights(w)
        prob = stack.make_follower(λ_traj)
        sol = solve_nash_mfg(prob; maxiter=inner_maxiter, tol=inner_tol)
        stack.leader_cost(sol.m_traj, λ_traj)
    end

    local best_cost, best_weights, converged, iterations
    best_cost = Inf
    best_weights = [copy(w) for w in weights]
    converged = false
    iterations = 0

    for iter in 1:maxiter
        iterations = iter
        cost = eval_leader(weights)
        if cost < best_cost
            best_cost = cost
            best_weights = [copy(w) for w in weights]
        end

        if verbose && (iter <= 5 || iter % 10 == 0)
            peak_w = maximum(maximum(abs.(w)) for w in weights)
            @printf("  Leader iter %4d: cost = %.4e, peak λ = %.4f\n", iter, cost, peak_w)
        end

        # Gradient via central differences over K basis weights
        grad = [zeros(stack.λ_dim) for _ in 1:K]
        for k in 1:K
            for d in 1:stack.λ_dim
                w_plus = [copy(weights[j]) for j in 1:K]
                w_minus = [copy(weights[j]) for j in 1:K]
                w_plus[k][d] += ε
                w_minus[k][d] -= ε
                grad[k][d] = (eval_leader(w_plus) - eval_leader(w_minus)) / (2ε)
            end
        end

        grad_norm = sqrt(sum(sum(g .^ 2) for g in grad))
        if verbose && (iter <= 5 || iter % 10 == 0)
            @printf("                   grad_norm = %.4e\n", grad_norm)
        end
        if grad_norm < tol
            converged = true
            break
        end

        # Projected (optionally line-searched) gradient step.
        if linesearch
            step = lr
            took_step = false
            # Armijo sufficient-decrease constant
            armijo = 1e-4
            for _ in 1:20
                trial = project([weights[k] .- step .* grad[k] for k in 1:K])
                if eval_leader(trial) <= cost - armijo * step * grad_norm^2
                    weights = trial
                    took_step = true
                    break
                end
                step /= 2
            end
            if !took_step
                # No decrease found; converged to a (projected) stationary point.
                converged = true
                break
            end
        else
            weights = project([weights[k] .- lr .* grad[k] for k in 1:K])
        end
    end

    # Final evaluation with best weights
    λ_traj = expand_weights(best_weights)
    prob = stack.make_follower(λ_traj)
    sol = solve_nash_mfg(prob; maxiter=inner_maxiter, tol=inner_tol)
    final_cost = stack.leader_cost(sol.m_traj, λ_traj)

    (follower=sol, λ_traj=λ_traj, leader_cost=final_cost,
     converged=converged, iterations=iterations)
end

# --- SIR NPI Problem Constructors ---

"""
    sir_npi_nash(; β, γ, c_I, c_u, T, Δt, S0, I0) -> MFGProblem

SIR model with voluntary NPI (distancing) as a Nash MFG.

Individual FOC: `c_u · u = β · m_I · (J_I - J_S)`, clamped to [0,1].
"""
function sir_npi_nash(; β=0.5, γ=0.25, c_I=1.0, c_u=2.0,
                        T=200.0, Δt=0.1, S0=0.99, I0=0.01)
    n_steps = round(Int, T / Δt)
    ts = range(0.0, T, length=n_steps + 1)
    JI = [(c_I / γ) * (1 - exp(-γ * (T - ts[t]))) for t in 1:n_steps+1]

    MFGProblem(
        n_steps, Δt,
        [S0, I0, 1 - S0 - I0],
        [0.0, 0.0, 0.0],
        # Forward SIR
        (m, u, t) -> begin
            S, I, R = m; uv = u[1]
            [-β * (1 - uv) * S * I, β * (1 - uv) * S * I - γ * I, γ * I]
        end,
        # Backward: individual J_S (J_I analytical, J_R = 0)
        (m, J_next, u, t) -> begin
            S, I, R = m; uv = u[1]; Js = J_next[1]
            Js_new = Js + (0.5 * c_u * uv^2 + β * (1 - uv) * I * (JI[t+1] - Js)) * Δt
            [Js_new, JI[t], 0.0]
        end,
        # FOC
        (m, J_next, t) -> begin
            S, I, R = m; Js = J_next[1]
            [clamp(β * I * (JI[t+1] - Js) / c_u, 0.0, 1.0)]
        end,
        # Running cost
        (m, u, t) -> c_I * m[2] + 0.5 * c_u * u[1]^2,
        (0.0, 1.0)
    )
end

"""
    sir_npi_social_optimum(; β, γ, c_I, c_u, T, Δt, S0, I0) -> MFGProblem

SIR model with NPI as a social optimum (planner's costate equations).

Planner FOC: `c_u · u = β · m_S · m_I · (λ_I - λ_S)`, clamped to [0,1].

The Nash↔SO gap has two distinct sources, both visible here:

1. **Costate vs. individual value (the genuine externality).** The Nash agent
   freezes the mean field and optimises an *individual* value function whose
   `J_I = (c_I/γ)(1 - e^{-γ(T-t)})` counts only the agent's *own* infection cost.
   It ignores that an infected agent infects others. The planner instead solves
   the coupled adjoint system, so `λ_I` carries the *marginal social* cost of an
   infection — including onward transmission, which enters via the
   `β(1-u)·m_S·(λ_I - λ_S)` term in the I-costate (`dI` below). This term is the
   externality the planner internalises and the Nash agent does not.

2. **Aggregate vs. per-capita control (a modelling artefact, not free-riding).**
   The Nash FOC carries `β·m_I` (the per-susceptible hazard) while the planner's
   FOC carries `β·m_S·m_I` (the derivative of the *aggregate* infection flux
   `β·m_S·m_I` through the single population-wide control `u`). The extra `m_S`
   is this aggregation Jacobian, not an internalised externality per se.
"""
function sir_npi_social_optimum(; β=0.5, γ=0.25, c_I=1.0, c_u=2.0,
                                   T=200.0, Δt=0.1, S0=0.99, I0=0.01)
    n_steps = round(Int, T / Δt)

    MFGProblem(
        n_steps, Δt,
        [S0, I0, 1 - S0 - I0],
        [0.0, 0.0, 0.0],
        # Forward SIR (same as Nash)
        (m, u, t) -> begin
            S, I, R = m; uv = u[1]
            [-β * (1 - uv) * S * I, β * (1 - uv) * S * I - γ * I, γ * I]
        end,
        # Backward: social planner's costate (λ_S, λ_I, λ_R)
        # Driver = -dλ/dt so that λ(t) = λ(t+1) + driver·Δt (backward Euler)
        (m, λ_next, u, t) -> begin
            S, I, R = m; uv = u[1]
            λS, λI, λR = λ_next
            dS = β * (1 - uv) * I * (λI - λS)
            dI = c_I + β * (1 - uv) * S * (λI - λS) + γ * (λR - λI)
            dR = 0.0
            [λS + dS * Δt, λI + dI * Δt, λR + dR * Δt]
        end,
        # FOC: ∂H/∂u = 0 with H carrying the aggregate flux β(1-u)·m_S·m_I.
        # The m_S factor is the aggregation Jacobian (population-wide control);
        # the internalised externality lives in the λ_I costate, not here.
        (m, λ_next, t) -> begin
            S, I, R = m; λS, λI, _ = λ_next
            [clamp(β * S * I * (λI - λS) / c_u, 0.0, 1.0)]
        end,
        (m, u, t) -> c_I * m[2] + 0.5 * c_u * u[1]^2,
        (0.0, 1.0)
    )
end

"""
    sir_vaccination_nash(; β, γ, c_I, c_v, v_max, T, Δt, S0, I0) -> MFGProblem

SIR model with voluntary vaccination as a Nash MFG.

Susceptible agents vaccinate at rate `v(t) ∈ [0, v_max]`, moving directly from
`S` to `R`. With linear vaccination cost, the optimal policy is bang-bang:
vaccinate at the maximum rate when the continuation cost of remaining
susceptible exceeds the instantaneous vaccination cost.
"""
function sir_vaccination_nash(; β=73.0, γ=36.5, c_I=36.5, c_v=0.5,
                                v_max=10.0, T=1.0, Δt=1e-4,
                                S0=0.99, I0=0.01)
    n_steps = round(Int, T / Δt)

    MFGProblem(
        n_steps, Δt,
        [S0, I0, 1 - S0 - I0],
        [0.0, 0.0, 0.0],
        (m, u, t) -> begin
            S, I, R = m
            vv = u[1]
            [-β * S * I - vv * S, β * S * I - γ * I, γ * I + vv * S]
        end,
        (m, J_next, u, t) -> begin
            _, I, _ = m
            vv = u[1]
            Js, Ji, _ = J_next
            dJs = β * I * (Ji - Js) + vv * (c_v - Js)
            dJi = c_I - γ * Ji
            [Js + dJs * Δt, Ji + dJi * Δt, 0.0]
        end,
        (m, J_next, t) -> [J_next[1] > c_v ? v_max : 0.0],
        (m, u, t) -> c_I * m[2] + c_v * m[1] * u[1],
        (0.0, v_max),
    )
end

"""
    sir_vaccination_social_optimum(; β, γ, c_I, c_v, v_max, T, Δt, S0, I0) -> MFGProblem

SIR mean field control problem with vaccination as a social optimum.

The planner minimizes the population-average infection and vaccination cost.
Because the running cost is linear in the vaccination rate, the planner's
optimal vaccination is also bang-bang.
"""
function sir_vaccination_social_optimum(; β=73.0, γ=36.5, c_I=36.5, c_v=0.5,
                                          v_max=10.0, T=1.0, Δt=1e-4,
                                          S0=0.99, I0=0.01)
    n_steps = round(Int, T / Δt)

    MFGProblem(
        n_steps, Δt,
        [S0, I0, 1 - S0 - I0],
        [0.0, 0.0, 0.0],
        (m, u, t) -> begin
            S, I, R = m
            vv = u[1]
            [-β * S * I - vv * S, β * S * I - γ * I, γ * I + vv * S]
        end,
        (m, λ_next, u, t) -> begin
            S, I, _ = m
            vv = u[1]
            λS, λI, λR = λ_next
            dS = c_v * vv + β * I * (λI - λS) + vv * (λR - λS)
            dI = c_I + β * S * (λI - λS) + γ * (λR - λI)
            [λS + dS * Δt, λI + dI * Δt, λR]
        end,
        (m, λ_next, t) -> begin
            S, _, _ = m
            λS, _, λR = λ_next
            [(S > 0.0 && λS > c_v + λR) ? v_max : 0.0]
        end,
        (m, u, t) -> c_I * m[2] + c_v * m[1] * u[1],
        (0.0, v_max),
    )
end

"""
    sir_vaccination_finite_n_best_response(mass_policy, N; β, γ, c_I, c_v, v_max, T, C)
        -> NamedTuple

Compute the representative player's best response in the finite-`N`
vaccination game from Doncel, Gast, and Gaujal.

`mass_policy[t, ms+1, mi+1]` is the vaccination rate used by the remaining
population when there are `ms` susceptible and `mi` infected individuals at
time index `t-1`. The returned policy is bang-bang, taking values in
`{0, v_max}`.
"""
function sir_vaccination_finite_n_best_response(mass_policy::AbstractArray{<:Real,3},
                                                N::Integer;
                                                β=73.0,
                                                γ=36.5,
                                                c_I=36.5,
                                                c_v=0.5,
                                                v_max=10.0,
                                                T=1.0,
                                                C::Union{Nothing,Int}=nothing)
    N > 0 || throw(ArgumentError("N must be positive"))
    C_val = something(C, round(Int, T * N * 100))
    size(mass_policy) == (C_val + 1, N + 1, N + 1) ||
        throw(DimensionMismatch("mass_policy must have size ($(C_val + 1), $(N + 1), $(N + 1))"))
    C_val >= ceil(Int, N * max(v_max, β, γ)) ||
        throw(ArgumentError("C must satisfy C >= N * max(v_max, β, γ)"))

    mass = Float64.(mass_policy)
    Js = zeros(Float64, C_val + 1, N + 1, N + 1)
    Ji = zeros(Float64, C_val + 1, N + 1, N + 1)
    policy = zeros(Float64, C_val + 1, N + 1, N + 1)

    for t in C_val:-1:1
        cur = t
        nxt = t + 1
        for ms in 0:N
            for mi in 0:(N - ms)
                policy[cur, ms + 1, mi + 1] = Js[nxt, ms + 1, mi + 1] > c_v ? v_max : 0.0
                m_pi = mass[cur, ms + 1, mi + 1]
                pl0_pi = policy[cur, ms + 1, mi + 1]

                p_x_infect = β / C_val * mi / N
                p_x_recover = γ / C_val
                p_x_vaccinate = pl0_pi / C_val

                p_m_infect_s = β / C_val * ms * mi / N
                p_m_recover = γ / C_val * mi
                p_m_vaccinate = m_pi / C_val * ms
                p_m_infect_i = β / C_val * ms * (mi + 1) / N

                Js[cur, ms + 1, mi + 1] =
                    c_v * pl0_pi / C_val +
                    (mi > 0 ? p_x_infect * Ji[nxt, ms + 1, mi + 1] : 0.0) +
                    (ms > 0 ? p_m_infect_s * Js[nxt, ms, mi + 2] : 0.0) +
                    (mi > 0 ? p_m_recover * Js[nxt, ms + 1, mi] : 0.0) +
                    (ms > 0 ? p_m_vaccinate * Js[nxt, ms, mi + 1] : 0.0) +
                    (1 - p_x_infect - p_x_vaccinate - p_m_infect_s - p_m_recover - p_m_vaccinate) *
                    Js[nxt, ms + 1, mi + 1]

                Ji[cur, ms + 1, mi + 1] =
                    c_I / C_val +
                    (ms > 0 ? p_m_infect_i * Ji[nxt, ms, mi + 2] : 0.0) +
                    (mi > 0 ? p_m_recover * Ji[nxt, ms + 1, mi] : 0.0) +
                    (ms > 0 ? p_m_vaccinate * Ji[nxt, ms, mi + 1] : 0.0) +
                    (1 - p_x_recover - p_m_infect_i - p_m_recover - p_m_vaccinate) *
                    Ji[nxt, ms + 1, mi + 1]
            end
        end
    end

    (; policy, susceptible_values=Js, infected_values=Ji, C=C_val)
end

function _vaccination_initial_policy(N::Int, C::Int, v_max::Float64)
    m_pol = zeros(Float64, C + 1, N + 1, N + 1)
    for ms in 0:N
        for mi in 0:(N - ms)
            if 2 * ms + mi >= 0.7 * N
                m_pol[:, ms + 1, mi + 1] .= v_max
            end
        end
    end
    m_pol
end

"""
    sir_vaccination_finite_n_equilibrium(N; β, γ, c_I, c_v, v_max, T, C, ...)
        -> NamedTuple

Compute a finite-`N` Nash equilibrium for the vaccination game by fixed-point
iteration on the mass policy. Set `damping > 0` to use a damped policy update.
"""
function sir_vaccination_finite_n_equilibrium(N::Integer;
                                              β=73.0,
                                              γ=36.5,
                                              c_I=36.5,
                                              c_v=0.5,
                                              v_max=10.0,
                                              T=1.0,
                                              C::Union{Nothing,Int}=nothing,
                                              initial_policy::Union{Nothing,AbstractArray{<:Real,3}}=nothing,
                                              damping=0.0,
                                              maxiter=1_000)
    N > 0 || throw(ArgumentError("N must be positive"))
    C_val = something(C, round(Int, T * N * 100))
    mass_policy = initial_policy === nothing ?
        _vaccination_initial_policy(N, C_val, v_max) :
        Float64.(initial_policy)
    size(mass_policy) == (C_val + 1, N + 1, N + 1) ||
        throw(DimensionMismatch("initial_policy must have size ($(C_val + 1), $(N + 1), $(N + 1))"))

    result = sir_vaccination_finite_n_best_response(
        mass_policy,
        N;
        β,
        γ,
        c_I,
        c_v,
        v_max,
        T,
        C=C_val,
    )
    policy = result.policy
    Js = result.susceptible_values
    Ji = result.infected_values
    previous_policy = similar(policy)
    fill!(previous_policy, NaN)

    converged = false
    iterations = 0
    for iter in 0:maxiter
        diff_count = count(identity, .!isapprox.(policy, previous_policy; atol=1e-10, rtol=0.0))
        if diff_count == 0
            converged = true
            iterations = iter
            break
        end
        iter == maxiter && break

        iterations = iter + 1
        previous_policy .= policy
        mass_policy = damping == 0.0 ?
            copy(policy) :
            (1 - damping) .* policy .+ damping .* mass_policy

        result = sir_vaccination_finite_n_best_response(
            mass_policy,
            N;
            β,
            γ,
            c_I,
            c_v,
            v_max,
            T,
            C=C_val,
        )
        policy = result.policy
        Js = result.susceptible_values
        Ji = result.infected_values
    end

    (; policy, mass_policy, susceptible_values=Js, infected_values=Ji,
       iterations, converged, C=C_val)
end

"""
    sir_vaccination_finite_n_social_optimum(N; β, γ, c_I, c_v, v_max, T, C)
        -> NamedTuple

Compute the finite-`N` social optimum for the vaccination game using backward
dynamic programming.
"""
function sir_vaccination_finite_n_social_optimum(N::Integer;
                                                 β=73.0,
                                                 γ=36.5,
                                                 c_I=36.5,
                                                 c_v=0.5,
                                                 v_max=10.0,
                                                 T=1.0,
                                                 C::Union{Nothing,Int}=nothing)
    N > 0 || throw(ArgumentError("N must be positive"))
    C_val = something(C, round(Int, T * N * 100))
    C_val >= ceil(Int, N * max(v_max, β, γ)) ||
        throw(ArgumentError("C must satisfy C >= N * max(v_max, β, γ)"))

    values = zeros(Float64, C_val + 1, N + 1, N + 1)
    policy = zeros(Float64, C_val + 1, N + 1, N + 1)

    for t in C_val:-1:1
        cur = t
        nxt = t + 1

        for mi in 1:N
            values[cur, 1, mi + 1] =
                c_I * mi / N / C_val +
                γ / C_val * mi * values[nxt, 1, mi] +
                (1 - γ / C_val * mi) * values[nxt, 1, mi + 1]
            policy[cur, 1, mi + 1] = 0.0
        end

        for ms in 1:N
            values[cur, ms + 1, 1] = 0.0
            policy[cur, ms + 1, 1] = 0.0
            for mi in 1:(N - ms)
                vaccinate =
                    c_v / N + values[nxt, ms, mi + 1] - values[nxt, ms + 1, mi + 1] < 0
                if vaccinate
                    values[cur, ms + 1, mi + 1] =
                        (c_v * v_max * ms / N + c_I * mi / N) / C_val +
                        v_max / C_val * ms * values[nxt, ms, mi + 1] +
                        γ / C_val * mi * values[nxt, ms + 1, mi] +
                        β / C_val * mi * ms / N * values[nxt, ms, mi + 2] +
                        (1 - v_max / C_val * ms - γ / C_val * mi - β / C_val * mi * ms / N) *
                        values[nxt, ms + 1, mi + 1]
                    policy[cur, ms + 1, mi + 1] = v_max
                else
                    values[cur, ms + 1, mi + 1] =
                        c_I * mi / N / C_val +
                        γ / C_val * mi * values[nxt, ms + 1, mi] +
                        β / C_val * mi * ms / N * values[nxt, ms, mi + 2] +
                        (1 - γ / C_val * mi - β / C_val * mi * ms / N) *
                        values[nxt, ms + 1, mi + 1]
                    policy[cur, ms + 1, mi + 1] = 0.0
                end
            end
        end
    end

    (; policy, values, C=C_val)
end

"""
    sir_contact_stackelberg(; β, γ, κ, c_I, c_λ, c_log, β_reg, λ_goal, T, Δt, S0, I0)
        -> StackelbergMFG

Port of the SIR Stackelberg contact-factor model from
`StackelbergMFG_epidemics/Epidemics_Stackelberg_MFG_SIR`.

The leader chooses two contact targets: a target susceptible contact factor
`λ₁(t)` and an infected-population contact factor `λ₂(t)`. Followers choose
their own susceptible contact factor `a_S(t)` in response.
"""
function sir_contact_stackelberg(; β=0.25,
                                   γ=1 / 10,
                                   κ=0.0,
                                   c_I=0.5,
                                   c_λ=10.0,
                                   c_log=1.0,
                                   β_reg=(0.2, 1.0),
                                   λ_goal=(1.0, 0.7),
                                   T=30.0,
                                   Δt=0.1,
                                   S0=0.9,
                                   I0=0.1,
                                   λ_bounds=(0.0, 1.0))
    β_reg_vals = Float64[β_reg...]
    λ_goal_vals = Float64[λ_goal...]
    length(β_reg_vals) == 2 || throw(ArgumentError("β_reg must have length 2"))
    length(λ_goal_vals) == 2 || throw(ArgumentError("λ_goal must have length 2"))

    n_steps = round(Int, T / Δt)
    m0 = [S0, I0, 1 - S0 - I0]

    StackelbergMFG(
        λ_traj -> MFGProblem(
            n_steps,
            Δt,
            m0,
            [0.0, 0.0, 0.0],
            (m, u, t) -> begin
                S, I, R = m
                aS = u[1]
                λS, αI = λ_traj[t]
                [
                    -β * I * aS * αI * S + κ * R,
                    β * I * aS * αI * S - γ * I,
                    γ * I - κ * R,
                ]
            end,
            (m, J_next, u, t) -> begin
                _, I, _ = m
                aS = u[1]
                λS, αI = λ_traj[t]
                JS, JI, JR = J_next
                [
                    JS + (0.5 * c_λ * (λS - aS)^2 + β * I * aS * αI * (JI - JS)) * Δt,
                    JI + (c_I + γ * (JR - JI)) * Δt,
                    JR + κ * (JS - JR) * Δt,
                ]
            end,
            (m, J_next, t) -> begin
                _, I, _ = m
                JS, JI, _ = J_next
                λS, αI = λ_traj[t]
                [clamp(λS + β * I * αI * (JS - JI) / c_λ, 0.0, 1.0)]
            end,
            (m, u, t) -> begin
                S, I, _ = m
                aS = u[1]
                λS = λ_traj[t][1]
                S * 0.5 * c_λ * (λS - aS)^2 + I * c_I
            end,
            (0.0, 1.0),
        ),
        (m_traj, λ_traj) -> begin
            sum(
                (
                    0.5 * c_log * m_traj[t][2]^2 +
                    0.5 * β_reg_vals[1] * (λ_traj[t][1] - λ_goal_vals[1])^2 +
                    0.5 * β_reg_vals[2] * (λ_traj[t][2] - λ_goal_vals[2])^2
                ) * Δt
                for t in 1:n_steps
            )
        end,
        2,
        λ_bounds,
        n_steps,
        Δt,
    )
end

"""
    seird_contact_stackelberg(; β, σ, γ, δ, η, c_I, c_λ, c_sq, minorcost_D,
                                regcost_D, β_reg, λ_goal, T, Δt, S0, E0, I0)
        -> StackelbergMFG

Port of the SEIRD Stackelberg contact-factor model from
`StackelbergMFG_epidemics/Epidemics_Stackelberg_MFG_SEIRD`.

As in the source, the leader has a 3-dimensional policy. The second leader
dimension is retained in the regulator penalty even though it does not feed
back into the follower dynamics.
"""
function seird_contact_stackelberg(; β=0.25,
                                     σ=2.0,
                                     γ=1 / 10,
                                     δ=1 / 100,
                                     η=1 / 100,
                                     c_I=1.0,
                                     c_λ=10.0,
                                     c_sq=1.0,
                                     minorcost_D=20.0,
                                     regcost_D=20.0,
                                     β_reg=(0.2, 0.2, 1.0),
                                     λ_goal=(1.0, 1.0, 0.7),
                                     T=30.0,
                                     Δt=0.1,
                                     S0=0.9,
                                     E0=0.0,
                                     I0=0.1,
                                     D0=0.0,
                                     R0=0.0,
                                     λ_bounds=(0.0, 1.0))
    β_reg_vals = Float64[β_reg...]
    λ_goal_vals = Float64[λ_goal...]
    length(β_reg_vals) == 3 || throw(ArgumentError("β_reg must have length 3"))
    length(λ_goal_vals) == 3 || throw(ArgumentError("λ_goal must have length 3"))

    n_steps = round(Int, T / Δt)
    m0 = [S0, E0, I0, D0, R0]

    StackelbergMFG(
        λ_traj -> MFGProblem(
            n_steps,
            Δt,
            m0,
            [0.0, 0.0, 0.0, 0.0, 0.0],
            (m, u, t) -> begin
                S, E, I, D, R = m
                aS = u[1]
                λS, λE, αI = λ_traj[t]
                [
                    -β * I * aS * αI * S + η * R,
                    β * I * aS * αI * S - σ * E,
                    σ * E - (γ + δ) * I,
                    δ * I,
                    γ * I - η * R,
                ]
            end,
            (m, J_next, u, t) -> begin
                _, _, I, _, _ = m
                aS = u[1]
                λS, λE, αI = λ_traj[t]
                JS, JE, JI, JD, JR = J_next
                [
                    JS + (0.5 * c_λ * (λS - aS)^2 + β * I * aS * αI * (JE - JS)) * Δt,
                    JE + σ * (JI - JE) * Δt,
                    JI + (c_I + γ * (JR - JI) + δ * (JD - JI)) * Δt,
                    JD + minorcost_D * Δt,
                    JR + η * (JS - JR) * Δt,
                ]
            end,
            (m, J_next, t) -> begin
                _, _, I, _, _ = m
                JS, JE, JI, _, _ = J_next
                λS, λE, αI = λ_traj[t]
                [clamp(λS + β * I * αI * (JS - JI) / c_λ, 0.0, 1.0)]
            end,
            (m, u, t) -> begin
                S, _, I, D, _ = m
                aS = u[1]
                λS = λ_traj[t][1]
                S * 0.5 * c_λ * (λS - aS)^2 + I * c_I + D * minorcost_D
            end,
            (0.0, 1.0),
        ),
        (m_traj, λ_traj) -> begin
            sum(
                (
                    0.5 * c_sq * m_traj[t][2]^2 +
                    0.5 * β_reg_vals[1] * (λ_traj[t][1] - λ_goal_vals[1])^2 +
                    0.5 * β_reg_vals[2] * (λ_traj[t][2] - λ_goal_vals[2])^2 +
                    0.5 * β_reg_vals[3] * (λ_traj[t][3] - λ_goal_vals[3])^2
                ) * Δt
                for t in 1:n_steps
            ) + regcost_D * m_traj[end][4]
        end,
        3,
        λ_bounds,
        n_steps,
        Δt,
    )
end

"""
    sir_npi_stackelberg(; β, γ, c_I, c_u, c_inf, c_lam, λ_max, T, Δt, S0, I0)

SIR model with NPI as a Stackelberg MFG: leader chooses lockdown λ(t),
followers respond with distancing u(t).

Composition: Leader ; MeanFieldTrace(Follower ⊗ SIR_dynamics)
"""
function sir_npi_stackelberg(; β=0.5, γ=0.25, c_I=1.0, c_u=2.0,
                               c_inf=5.0, c_lam=0.5, λ_max=0.5,
                               T=200.0, Δt=0.1, S0=0.99, I0=0.01)
    n_steps = round(Int, T / Δt)
    ts = range(0.0, T, length=n_steps + 1)
    JI = [(c_I / γ) * (1 - exp(-γ * (T - ts[t]))) for t in 1:n_steps+1]

    StackelbergMFG(
        # make_follower: given λ trajectory, return modified Nash problem
        λ_traj -> MFGProblem(
            n_steps, Δt,
            [S0, I0, 1 - S0 - I0],
            [0.0, 0.0, 0.0],
            (m, u, t) -> begin
                S, I, R = m; uv = u[1]; λv = λ_traj[t][1]
                [-β*(1-λv)*(1-uv)*S*I, β*(1-λv)*(1-uv)*S*I - γ*I, γ*I]
            end,
            (m, J_next, u, t) -> begin
                S, I, R = m; uv = u[1]; Js = J_next[1]; λv = λ_traj[t][1]
                Js_new = Js + (0.5*c_u*uv^2 + β*(1-λv)*(1-uv)*I*(JI[t+1] - Js)) * Δt
                [Js_new, JI[t], 0.0]
            end,
            (m, J_next, t) -> begin
                S, I, R = m; Js = J_next[1]; λv = λ_traj[t][1]
                [clamp(β*(1-λv)*I*(JI[t+1] - Js) / c_u, 0.0, 1.0)]
            end,
            (m, u, t) -> c_I * m[2] + 0.5 * c_u * u[1]^2,
            (0.0, 1.0)
        ),
        # leader cost
        (m_traj, λ_traj) -> sum(
            (0.5*c_inf*m_traj[t][2]^2 + 0.5*c_lam*λ_traj[t][1]^2) * Δt
            for t in 1:n_steps),
        1, (0.0, λ_max), n_steps, Δt
    )
end

# --- Welfare Metrics ---

"""
    welfare_metrics(; nash, social_optimum, stackelberg=nothing) -> NamedTuple

Compute welfare metrics from MFG solutions.

- **Price of Anarchy** (PoA) = W_Nash / W_SO  (cost of selfish behavior)
- **Value of Regulation** (VoR) = W_Nash / W_Stackelberg  (benefit of regulation)
- **Price of Stackelberg** (PoS) = W_Stackelberg / W_SO  (bilevel inefficiency)
"""
function welfare_metrics(; nash::MFGSolution, social_optimum::MFGSolution,
                           stackelberg::Union{MFGSolution,Nothing}=nothing)
    function safe_ratio(num, den, label)
        if abs(den) < 1e-12
            @warn "$label is ill-defined because the denominator is approximately zero"
            return copysign(Inf, num)
        end
        num / den
    end

    PoA = safe_ratio(nash.cost, social_optimum.cost, "PoA")
    result = (PoA=PoA,)
    if stackelberg !== nothing
        VoR = safe_ratio(nash.cost, stackelberg.cost, "VoR")
        PoS = safe_ratio(stackelberg.cost, social_optimum.cost, "PoS")
        result = (PoA=PoA, VoR=VoR, PoS=PoS)
    end
    result
end

# --- Lens Interpretation ---

"""
    mfg_as_lens(prob, u_traj) -> Lens

Interpret an MFG problem as a Lens:
- Forward: m(0) → m(T) (population trajectory)
- Backward: J(T) → J(0) (value function trajectory)

This makes explicit the categorical structure: the MFG is a morphism in the
category of lenses, and composition of MFG time steps is lens composition.
"""
function mfg_as_lens(prob::MFGProblem, u_traj)
    Lens(m0 -> begin
        # Forward sweep
        m_traj = Vector{Vector{Float64}}(undef, prob.n_steps + 1)
        m_traj[1] = copy(m0)
        for t in 1:prob.n_steps
            dm = prob.forward_dynamics(m_traj[t], u_traj[t], t)
            m_traj[t+1] = m_traj[t] .+ dm .* prob.Δt
        end
        # Return final state and backward function
        (m_traj[end], J_T -> begin
            J_traj = Vector{Vector{Float64}}(undef, prob.n_steps + 1)
            J_traj[prob.n_steps + 1] = copy(J_T)
            for t in prob.n_steps:-1:1
                J_traj[t] = prob.backward_dynamics(m_traj[t], J_traj[t+1], u_traj[t], t)
            end
            J_traj[1]
        end)
    end)
end

# ============================================================================
# Source-faithful stochastic FBSDE solver using Lux.jl neural networks.
#
# This is an exact port of the TensorFlow particle FBSDE solver from
# StackelbergMFG_epidemics. The source algorithm:
# 1. Represents each particle as a one-hot state vector
# 2. Steps forward via event-driven jumps (exponential holding times)
# 3. Learns Y₀(X), Z(X,t), and Λ(t) via neural networks
# 4. Trains by minimising the regulator loss through the FBSDE forward pass
# ============================================================================

using Lux
using Optimisers
using Statistics: mean
using Random
using Enzyme

"""
    FBSDEEquation

Abstract type for McKean-Vlasov FBSDE equation specifications.
Subtypes define the transition rates, Q-matrix, follower FOC, driver, and
regulator costs for a specific epidemic model.
"""
abstract type FBSDEEquation end

"""
    SIRContactEquation <: FBSDEEquation

Source-faithful SIR contact-factor Stackelberg FBSDE equation.
State ordering: S=1, I=2, R=3.
"""
struct SIRContactEquation <: FBSDEEquation
    β::Float64
    γ::Float64
    κ::Float64
    cost_I::Float64
    cost_lambda1::Float64
    clog::Float64
    beta_reg::Vector{Float64}
    lambda_goal::Vector{Float64}
end

"""
    SEIRDContactEquation <: FBSDEEquation

Source-faithful SEIRD contact-factor Stackelberg FBSDE equation.
State ordering: S=1, E=2, I=3, D=4, R=5.
"""
struct SEIRDContactEquation <: FBSDEEquation
    β::Float64
    γ::Float64
    LAM::Float64      # E→I rate (σ in epi notation)
    δ::Float64         # I→D rate
    η::Float64         # R→S rate
    cost_I::Float64
    cost_lambda1::Float64
    c_sq::Float64
    minorcost_D::Float64
    regcost_D::Float64
    beta_reg::Vector{Float64}
    lambda_goal::Vector{Float64}
end

nstates_eq(::SIRContactEquation) = 3
nstates_eq(::SEIRDContactEquation) = 5
nlambda(::SIRContactEquation) = 2
nlambda(::SEIRDContactEquation) = 3

# --- SIR equation methods ---

function qrates(eq::SIRContactEquation, states::Vector{Int}, P, aS, aI)
    Float64[s == 1 ? eq.β * P[2] * aS * aI :
            (s == 2 ? eq.γ : eq.κ) for s in states]
end

function qmatrix(eq::SIRContactEquation, P, aS, aI)
    r01 = eq.β * P[2] * aS * aI
    Float64[-r01 r01 0.0;
            0.0 -eq.γ eq.γ;
            eq.κ 0.0 -eq.κ]
end

function get_dZ(eq::SIRContactEquation, Z, X, states)
    idx = findfirst(==(1), states)
    idx === nothing && return 0.0
    Z[idx, 1] - Z[idx, 2]
end

function get_a_hat_S(eq::SIRContactEquation, P, Z, aI, X, Λ, states)
    Λ[1] + (1.0 / eq.cost_lambda1) * eq.β * P[2] * aI * get_dZ(eq, Z, X, states)
end

function driver_f(eq::SIRContactEquation, states, Z, P, aI, Λ, n)
    aS = get_a_hat_S(eq, P, Z, aI, nothing, Λ, states)
    Float64[(states[i] == 1 ? 0.5 * eq.cost_lambda1 * (Λ[1] - aS)^2 : 0.0) +
            (states[i] == 2 ? eq.cost_I : 0.0) for i in 1:n]
end

function reg_driver_f(eq::SIRContactEquation, Λ, P)
    0.5 * eq.clog * P[2]^2 +
    0.5 * eq.beta_reg[1] * (Λ[1] - eq.lambda_goal[1])^2 +
    0.5 * eq.beta_reg[2] * (Λ[2] - eq.lambda_goal[2])^2
end

reg_terminal_g(eq::SIRContactEquation, P) = 0.0

function next_state_sir(s::Int)
    s == 1 ? 2 : (s == 2 ? 3 : 1)
end

function step_X(eq::SIRContactEquation, states, T_sample, P, aS, aI, T_horizon)
    n = length(states)
    rates = qrates(eq, states, P, aS, aI)
    holding = Float64[rates[i] > 0 ? T_sample[i] / rates[i] : (T_horizon + 1.0) for i in 1:n]
    i_star = argmin(holding)
    states_next = [i == i_star ? next_state_sir(states[i]) : states[i] for i in 1:n]
    return states_next, holding[i_star], i_star
end

# --- SEIRD equation methods ---

function qrates(eq::SEIRDContactEquation, states::Vector{Int}, P, aS, aI)
    rateSE = eq.β * P[3] * aS * aI  # S→E uses P[I]
    rateEI = eq.LAM
    rateIR = eq.γ
    rateID = eq.δ
    rateRS = eq.η
    Float64[s == 1 ? rateSE :
            (s == 2 ? rateEI :
             (s == 3 ? (rateIR + rateID) :
              (s == 5 ? rateRS : 0.0))) for s in states]
end

function qmatrix(eq::SEIRDContactEquation, P, aS, aI)
    rateSE = eq.β * P[3] * aS * aI
    Float64[-rateSE rateSE 0.0 0.0 0.0;
            0.0 -eq.LAM eq.LAM 0.0 0.0;
            0.0 0.0 -(eq.γ+eq.δ) eq.γ eq.δ;
            0.0 0.0 0.0 0.0 0.0;
            eq.η 0.0 0.0 -eq.η 0.0]
end

function get_dZ(eq::SEIRDContactEquation, Z, X, states)
    idx = findfirst(==(1), states)
    idx === nothing && return 0.0
    Z[idx, 1] - Z[idx, 3]  # Z_S - Z_I (source quirk)
end

function get_a_hat_S(eq::SEIRDContactEquation, P, Z, aI, X, Λ, states)
    Λ[1] + (1.0 / eq.cost_lambda1) * eq.β * P[3] * aI * get_dZ(eq, Z, X, states)
end

function driver_f(eq::SEIRDContactEquation, states, Z, P, aI, Λ, n)
    aS = get_a_hat_S(eq, P, Z, aI, nothing, Λ, states)
    Float64[(states[i] == 1 ? 0.5 * eq.cost_lambda1 * (Λ[1] - aS)^2 : 0.0) +
            (states[i] == 3 ? eq.cost_I : 0.0) +
            (states[i] == 4 ? eq.minorcost_D : 0.0) for i in 1:n]
end

function reg_driver_f(eq::SEIRDContactEquation, Λ, P)
    0.5 * eq.c_sq * P[2]^2 +  # cost on E (source index 1 = E)
    0.5 * eq.beta_reg[1] * (Λ[1] - eq.lambda_goal[1])^2 +
    0.5 * eq.beta_reg[2] * (Λ[2] - eq.lambda_goal[2])^2 +
    0.5 * eq.beta_reg[3] * (Λ[3] - eq.lambda_goal[3])^2
end

reg_terminal_g(eq::SEIRDContactEquation, P) = eq.regcost_D * P[4]

function step_X_seird(eq::SEIRDContactEquation, states, T_sample, P, aS, aI, T_horizon)
    n = length(states)
    U_sample = rand(n)  # uniform for I→R vs I→D branching
    rateSE = eq.β * P[3] * aS * aI
    rateEI = eq.LAM
    rateIR = eq.γ
    rateID = eq.δ
    rateRS = eq.η

    rates = Float64[]
    branch = Int[]  # next state for each particle
    for i in 1:n
        s = states[i]
        if s == 1
            push!(rates, rateSE); push!(branch, 2)
        elseif s == 2
            push!(rates, rateEI); push!(branch, 3)
        elseif s == 3
            if U_sample[i] < rateIR / (rateIR + rateID)
                push!(rates, rateIR); push!(branch, 5)  # I→R (circular_shifts[-2])
            else
                push!(rates, rateID); push!(branch, 4)  # I→D (circular_shifts[-1])
            end
        elseif s == 5
            push!(rates, rateRS); push!(branch, 1)
        else
            push!(rates, 0.0); push!(branch, s)
        end
    end

    holding = Float64[rates[i] > 0 ? T_sample[i] / rates[i] : (T_horizon + 1.0) for i in 1:n]
    i_star = argmin(holding)
    states_next = [i == i_star ? branch[i] : states[i] for i in 1:n]
    return states_next, holding[i_star], i_star
end

# --- Neural network model ---

function make_fbsde_model(Nstates::Int, n_lambda::Int; n_hidden=100, extra_y0=true)
    # Source uses RandomNormal(0, 0.5) for hidden layers, default (glorot_uniform) for output
    init_h = (rng, dims...) -> randn(rng, Float32, dims...) .* 0.5f0
    init_out = Lux.glorot_uniform
    init_b = Lux.zeros32

    # SIR: 6 layers (extra_y0=true), SEIRD: 5 layers (extra_y0=false)
    y0_layers = if extra_y0
        Lux.Chain(
            Lux.Dense(Nstates => 4, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => 1, relu; init_weight=init_out, init_bias=init_b),
        )
    else
        Lux.Chain(
            Lux.Dense(Nstates => 4, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => 1, relu; init_weight=init_out, init_bias=init_b),
        )
    end

    z_net = if extra_y0
        Lux.Chain(
            Lux.Dense(Nstates + 1 => 4, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => Nstates; init_weight=init_out, init_bias=init_b),
        )
    else
        Lux.Chain(
            Lux.Dense(Nstates + 1 => 4, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => Nstates; init_weight=init_out, init_bias=init_b),
        )
    end

    lambda_layers = if extra_y0
        Lux.Chain(
            Lux.Dense(1 => 4, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_lambda, sigmoid; init_weight=init_out, init_bias=init_b),
        )
    else
        Lux.Chain(
            Lux.Dense(1 => 4, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(4 => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_hidden, sigmoid; init_weight=init_h, init_bias=init_b),
            Lux.Dense(n_hidden => n_lambda, sigmoid; init_weight=init_out, init_bias=init_b),
        )
    end

    @compact(y0_net = y0_layers, z_net = z_net, lambda_net = lambda_layers) do inputs
        x0, xz, xl = inputs
        @return (y0 = .-y0_net(x0), z = z_net(xz), lambda = lambda_net(xl))
    end
end

# --- Particle state helpers ---

function sample_x0_sir(n_samples::Int, m0::Vector{Float64})
    nS = round(Int, n_samples * m0[1])
    nI = n_samples - nS
    states = vcat(fill(1, nS), fill(2, nI))
    return states
end

function sample_x0_seird(n_samples::Int, m0::Vector{Float64})
    nS = round(Int, n_samples * m0[1])
    nI = round(Int, n_samples * m0[3])
    states = vcat(fill(1, nS), fill(3, nI))
    return states
end

function states_to_onehot(states::Vector{Int}, Ns::Int)
    basis = Matrix{Float32}(I(Ns))
    basis[states, :]
end

function empirical_dist(states::Vector{Int}, Ns::Int)
    P = zeros(Float64, Ns)
    for s in states
        P[s] += 1.0
    end
    P ./= length(states)
    return P
end

"""
    FBSDESolution

Result from `solve_fbsde_stackelberg`.
"""
struct FBSDESolution
    prop_paths::Dict{String, Vector{Float64}}
    t_path::Vector{Float64}
    lambda_path::Vector{Vector{Float64}}
    a_hat_S_path::Vector{Float64}
    loss_history::Vector{Float64}
    final_loss::Float64
end

"""
    solve_fbsde_stackelberg(eq::FBSDEEquation; T, m0, batch_size, valid_size,
                             n_maxstep, seed, verbose, n_hidden) -> FBSDESolution

Source-faithful stochastic particle FBSDE solver for Stackelberg epidemic MFGs.
Uses Lux.jl neural networks with Enzyme-based autodiff training, reproducing
the TensorFlow implementation from StackelbergMFG_epidemics.
"""
function solve_fbsde_stackelberg(eq::FBSDEEquation;
        T::Float64=30.0,
        m0::Vector{Float64}=[0.9, 0.1, 0.0],
        batch_size::Int=40,
        valid_size::Int=80,
        n_maxstep::Int=300,
        seed::Int=1,
        verbose::Bool=true,
        n_hidden::Int=100,
        lr_boundaries::Vector{Int}=[100, 200],
        lr_values::Vector{Float64}=[1e-4, 1e-6, 1e-6])

    Ns = nstates_eq(eq)
    Nl = nlambda(eq)
    rng = Random.MersenneTwister(seed)

    model = make_fbsde_model(Ns, Nl; n_hidden=n_hidden,
                              extra_y0=(Ns == 3))
    ps, st = Lux.setup(rng, model)

    function get_lr(step)
        for i in length(lr_boundaries):-1:1
            if step >= lr_boundaries[i]
                return lr_values[i + 1]
            end
        end
        return lr_values[1]
    end

    opt = Optimisers.Adam(lr_values[1])
    opt_state = Optimisers.setup(opt, ps)

    Nmax_iter = 100_000

    # --- Forward pass (non-differentiable version for validation) ---
    function forward_pass_eval(ps, st, n_samples)
        states = Ns == 3 ? sample_x0_sir(n_samples, m0) : sample_x0_seird(n_samples, m0)
        X = states_to_onehot(states, Ns)
        P = empirical_dist(states, Ns)

        # Initial NN outputs
        outs, _ = Lux.apply(model,
            (permutedims(X), vcat(permutedims(X), fill(Float32(0), 1, n_samples)),
             reshape(Float32[0], 1, 1)), ps, st)
        Y = permutedims(outs.y0)
        Z = permutedims(outs.z)
        Λ = vec(outs.lambda)

        aI = Ns == 3 ? Λ[2] : Λ[end]
        aS = get_a_hat_S(eq, P, Z, aI, X, Λ, states)

        # Storage
        prop_paths = Dict{String, Vector{Float64}}()
        for i in 1:Ns
            prop_paths["state_$i"] = Float64[P[i]]
        end
        t_path = Float64[0.0]
        lambda_path = [Float64.(Λ)]
        a_hat_path = Float64[aS]

        t = 0.0
        reg_cost = 0.0

        for it in 1:Nmax_iter
            # Early stop: infected proportion < 1e-6
            infected_idx = Ns == 3 ? 2 : 3
            if P[infected_idx] < 1e-6
                break
            end

            # Step X
            T_sample = -log.(rand(rng, n_samples))
            if Ns == 3
                states_next, Δt, _ = step_X(eq, states, T_sample, P, aS, aI, T)
            else
                states_next, Δt, _ = step_X_seird(eq, states, T_sample, P, aS, aI, T)
            end

            t += Δt
            if t >= T
                break
            end

            X_next = states_to_onehot(states_next, Ns)
            P_next = empirical_dist(states_next, Ns)
            Q = qmatrix(eq, P, aS, aI)
            ΔM = Float64.(X_next - X) - Float64.(X) * Q * Δt
            drv = driver_f(eq, states, Z, P, aI, Λ, n_samples)
            Y = Float64.(Y) .- reshape(drv, :, 1) .* Δt .+
                reshape(sum(Float64.(Z) .* ΔM, dims=2), :, 1)
            reg_cost += reg_driver_f(eq, Λ, P) * Δt

            states = states_next
            X = X_next
            P = P_next

            # Update NN evaluations
            t_f32 = Float32(t)
            outs2, _ = Lux.apply(model,
                (permutedims(X), vcat(permutedims(X), fill(t_f32, 1, n_samples)),
                 reshape(Float32[t_f32], 1, 1)), ps, st)
            Z = permutedims(outs2.z)
            Λ = vec(outs2.lambda)
            aI = Ns == 3 ? Λ[2] : Λ[end]
            aS = get_a_hat_S(eq, P, Z, aI, X, Λ, states)

            for i in 1:Ns
                push!(prop_paths["state_$i"], P[i])
            end
            push!(t_path, t)
            push!(lambda_path, Float64.(Λ))
            push!(a_hat_path, aS)
        end

        # Terminal loss
        reg_cost += reg_driver_f(eq, Λ, P) * (T - t) + reg_terminal_g(eq, P) - mean(Y)
        return FBSDESolution(prop_paths, t_path, lambda_path, a_hat_path, Float64[], reg_cost)
    end

    # --- Objective function for Lux.Training ---
    function obj_fn(model_inner, ps_inner, st_inner, data)
        local_rng = data
        n = batch_size

        states = Ns == 3 ? sample_x0_sir(n, m0) : sample_x0_seird(n, m0)
        X = states_to_onehot(states, Ns)
        P = empirical_dist(states, Ns)

        outs, st_out = Lux.apply(model_inner,
            (permutedims(X), vcat(permutedims(X), fill(Float32(0), 1, n)),
             reshape(Float32[0], 1, 1)), ps_inner, st_inner)
        Y = permutedims(outs.y0)
        Z = permutedims(outs.z)
        Λ = vec(outs.lambda)

        aI = Ns == 3 ? Λ[2] : Λ[end]
        aS = get_a_hat_S(eq, P, Float64.(Z), Float64(aI), X, Float64.(Λ), states)

        t = Float32(0)
        reg_cost = Float32(0)

        # First time step
        T_sample = -log.(rand(local_rng, n))
        if Ns == 3
            states_next, Δt, _ = step_X(eq, states, T_sample, P, Float64(aS), Float64(aI), T)
        else
            states_next, Δt, _ = step_X_seird(eq, states, T_sample, P, Float64(aS), Float64(aI), T)
        end
        X_next = states_to_onehot(states_next, Ns)
        Δt_f = Float32(Δt)
        Q = Float32.(qmatrix(eq, P, Float64(aS), Float64(aI)))
        ΔM = (X_next - X) - X * Q * Δt_f
        drv = Float32.(driver_f(eq, states, Float64.(Z), P, Float64(aI), Float64.(Λ), n))
        Y = Y .- reshape(drv, :, 1) .* Δt_f .+
            reshape(sum(Z .* Float32.(ΔM), dims=2), :, 1)
        reg_cost += Float32(reg_driver_f(eq, Float64.(Λ), P)) * Δt_f
        t += Δt_f

        states = states_next
        X = X_next
        P = empirical_dist(states, Ns)

        # Remaining time steps
        for it in 1:Nmax_iter
            infected_idx = Ns == 3 ? 2 : 3
            if P[infected_idx] < 1e-6
                break
            end

            t_stack = fill(Float32(t), 1, n)
            outs2, _ = Lux.apply(model_inner,
                (permutedims(X), vcat(permutedims(X), t_stack),
                 reshape(Float32[Float32(t)], 1, 1)), ps_inner, st_inner)
            Z = permutedims(outs2.z)
            Λ = vec(outs2.lambda)
            aI = Ns == 3 ? Λ[2] : Λ[end]
            aS = get_a_hat_S(eq, P, Float64.(Z), Float64(aI), X, Float64.(Λ), states)

            T_sample = -log.(rand(local_rng, n))
            if Ns == 3
                states_next, Δt, _ = step_X(eq, states, T_sample, P, Float64(aS), Float64(aI), T)
            else
                states_next, Δt, _ = step_X_seird(eq, states, T_sample, P, Float64(aS), Float64(aI), T)
            end

            Δt_f = Float32(Δt)
            t += Δt_f
            if Float64(t) >= T
                break
            end

            X_next = states_to_onehot(states_next, Ns)
            P_next = empirical_dist(states_next, Ns)
            Q = Float32.(qmatrix(eq, P, Float64(aS), Float64(aI)))
            ΔM = (X_next - X) - X * Q * Δt_f
            drv = Float32.(driver_f(eq, states, Float64.(Z), P, Float64(aI), Float64.(Λ), n))
            Y = Y .- reshape(drv, :, 1) .* Δt_f .+
                reshape(sum(Z .* Float32.(ΔM), dims=2), :, 1)
            reg_cost += Float32(reg_driver_f(eq, Float64.(Λ), P)) * Δt_f

            states = states_next
            X = X_next
            P = P_next
        end

        # Terminal
        reg_cost += Float32(reg_driver_f(eq, Float64.(Λ), P)) * (Float32(T) - t)
        reg_cost += Float32(reg_terminal_g(eq, P))
        loss = reg_cost - mean(Y)

        return loss, st_out, (;)
    end

    # --- Training loop ---
    loss_history = Float64[]
    ts = Lux.Training.TrainState(model, ps, st, opt)

    # Initial validation
    val_sol = forward_pass_eval(ps, st, valid_size)
    push!(loss_history, val_sol.final_loss)
    if verbose
        @printf("step: %5d, loss: %.4e\n", 0, val_sol.final_loss)
    end

    for step in 1:n_maxstep
        # Adjust learning rate
        new_lr = get_lr(step)
        Optimisers.adjust!(ts.optimizer_state, new_lr)

        # Training step
        data_rng = Random.MersenneTwister(seed + step)
        grads, train_loss, _, ts = Lux.Training.compute_gradients(
            AutoEnzyme(), obj_fn, data_rng, ts)
        ts = Lux.Training.apply_gradients!(ts, grads)

        if step == 1 || step % 5 == 0
            val_sol = forward_pass_eval(ts.parameters, ts.states, valid_size)
            push!(loss_history, val_sol.final_loss)
            if verbose
                @printf("step: %5d, loss: %.4e\n", step, val_sol.final_loss)
            end
        end
    end

    # Final evaluation
    final_sol = forward_pass_eval(ts.parameters, ts.states, valid_size)
    FBSDESolution(final_sol.prop_paths, final_sol.t_path, final_sol.lambda_path,
                  final_sol.a_hat_S_path, loss_history, final_sol.final_loss)
end

"""
    sir_fbsde_stackelberg(; kwargs...) -> FBSDESolution

Source-faithful SIR Stackelberg FBSDE solver with the source calibration defaults.
"""
function sir_fbsde_stackelberg(; β=0.25, γ=0.1, κ=0.0, cost_I=0.5,
        cost_lambda1=10.0, clog=1.0, beta_reg=[0.2, 1.0], lambda_goal=[1.0, 0.7],
        T=30.0, m0=[0.9, 0.1, 0.0], batch_size=40, valid_size=80,
        n_maxstep=300, seed=1, verbose=true, n_hidden=100,
        lr_boundaries=[100, 200], lr_values=[1e-4, 1e-6, 1e-6])
    eq = SIRContactEquation(β, γ, κ, cost_I, cost_lambda1, clog, beta_reg, lambda_goal)
    solve_fbsde_stackelberg(eq; T, m0, batch_size, valid_size,
        n_maxstep, seed, verbose, n_hidden, lr_boundaries, lr_values)
end

"""
    seird_fbsde_stackelberg(; kwargs...) -> FBSDESolution

Source-faithful SEIRD Stackelberg FBSDE solver with the source calibration defaults.
"""
function seird_fbsde_stackelberg(; β=0.25, γ=0.1, LAM=2.0, δ=0.01, η=0.01,
        cost_I=1.0, cost_lambda1=10.0, c_sq=1.0, minorcost_D=20.0, regcost_D=20.0,
        beta_reg=[0.2, 0.2, 1.0], lambda_goal=[1.0, 1.0, 0.7],
        T=30.0, m0=[0.9, 0.0, 0.1, 0.0, 0.0], batch_size=40, valid_size=80,
        n_maxstep=300, seed=1, verbose=true, n_hidden=100,
        lr_boundaries=[100, 200], lr_values=[1e-3, 1e-4, 1e-5])
    eq = SEIRDContactEquation(β, γ, LAM, δ, η, cost_I, cost_lambda1, c_sq,
                               minorcost_D, regcost_D, beta_reg, lambda_goal)
    solve_fbsde_stackelberg(eq; T, m0, batch_size, valid_size,
        n_maxstep, seed, verbose, n_hidden, lr_boundaries, lr_values)
end
