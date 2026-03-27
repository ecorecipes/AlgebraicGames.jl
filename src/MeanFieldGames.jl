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
    solve_stackelberg_mfg(stack; maxiter=100, tol=1e-3, lr=0.01, n_basis=20) -> NamedTuple

Solve Stackelberg MFG via gradient descent on the leader's policy λ(t).

The leader's policy is parameterized with `n_basis` piecewise-constant segments
(instead of one variable per time step), reducing the gradient dimension from
`n_steps` to `n_basis`. Each gradient evaluation requires only `n_basis + 1`
inner Nash solves instead of `n_steps + 1`.

At each iteration:
1. Expand basis weights to full λ trajectory
2. Solve Nash MFG for followers given λ
3. Evaluate leader's cost
4. Update basis weights via finite-difference gradient
"""
function solve_stackelberg_mfg(stack::StackelbergMFG;
                                maxiter=100, tol=1e-3, lr=0.01, verbose=false,
                                n_basis::Int=20)
    n = stack.n_steps
    ε = 1e-5

    # Piecewise-constant basis: n_basis segments over [1, n]
    K = min(n_basis, n)
    seg_size = n / K
    function expand_weights(w)
        # w is Vector of K vectors (each λ_dim), expand to n time steps
        [w[min(K, 1 + floor(Int, (t-1) / seg_size))] for t in 1:n]
    end

    # Initialize basis weights at zero (= no lockdown)
    weights = [zeros(stack.λ_dim) for _ in 1:K]

    function eval_leader(w)
        λ_traj = expand_weights(w)
        prob = stack.make_follower(λ_traj)
        sol = solve_nash_mfg(prob; maxiter=150, tol=1e-4)
        stack.leader_cost(sol.m_traj, λ_traj)
    end

    local best_cost, best_weights
    best_cost = Inf

    for iter in 1:maxiter
        cost = eval_leader(weights)
        if cost < best_cost
            best_cost = cost
            best_weights = [copy(w) for w in weights]
        end

        if verbose && (iter <= 5 || iter % 10 == 0)
            peak_w = maximum(maximum(abs.(w)) for w in weights)
            @printf("  Leader iter %4d: cost = %.4e, peak λ = %.4f\n", iter, cost, peak_w)
        end

        # Gradient via finite differences over K basis weights
        grad = [zeros(stack.λ_dim) for _ in 1:K]
        for k in 1:K
            for d in 1:stack.λ_dim
                w_plus = [copy(weights[j]) for j in 1:K]
                w_plus[k][d] += ε
                cost_plus = eval_leader(w_plus)
                grad[k][d] = (cost_plus - cost) / ε
            end
        end

        grad_norm = sqrt(sum(sum(g .^ 2) for g in grad))
        if verbose && (iter <= 5 || iter % 10 == 0)
            @printf("                   grad_norm = %.4e\n", grad_norm)
        end
        if grad_norm < tol
            break
        end

        # Gradient descent with clamping
        for k in 1:K
            weights[k] .-= lr .* grad[k]
            weights[k] .= clamp.(weights[k], stack.λ_bounds[1], stack.λ_bounds[2])
        end
    end

    # Final evaluation with best weights
    λ_traj = expand_weights(best_weights)
    prob = stack.make_follower(λ_traj)
    sol = solve_nash_mfg(prob; maxiter=150, tol=1e-4)
    final_cost = stack.leader_cost(sol.m_traj, λ_traj)

    (follower=sol, λ_traj=λ_traj, leader_cost=final_cost,
     converged=(best_cost < Inf), iterations=maxiter)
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
The extra `m_S` factor is the externality the planner internalizes.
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
        # FOC: planner internalizes externality (extra m_S factor)
        (m, λ_next, t) -> begin
            S, I, R = m; λS, λI, _ = λ_next
            [clamp(β * S * I * (λI - λS) / c_u, 0.0, 1.0)]
        end,
        (m, u, t) -> c_I * m[2] + 0.5 * c_u * u[1]^2,
        (0.0, 1.0)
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
    PoA = nash.cost / social_optimum.cost
    result = (PoA=PoA,)
    if stackelberg !== nothing
        VoR = nash.cost / stackelberg.cost
        PoS = stackelberg.cost / social_optimum.cost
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
