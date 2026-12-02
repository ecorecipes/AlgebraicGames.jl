#=
FixedPoint: local contraction diagnostics and Banach–Picard fixed-point iteration for
mean-field best-response maps.
=#

_fp_supnorm(x) = x isa AbstractArray ? (isempty(x) ? 0.0 : maximum(abs, x)) : abs(x)

"""
    contraction_modulus(br, m0; ε=1e-4) -> Float64

Estimate the local ∞-norm Lipschitz constant (maximum absolute row sum of the Jacobian)
of `br` at `m0` using finite differences with step `ε > 0`. A value `< 1` indicates a
local contraction around `m0`.
"""
function contraction_modulus(br, m0; ε::Real = 1.0e-4)
    eps_f = Float64(ε)
    eps_f > 0.0 || throw(ArgumentError("Finite-difference step ε must be > 0, got $ε"))
    if m0 isa Number
        return abs((br(m0 + eps_f) - br(m0)) / eps_f)
    end
    mvec = collect(float.(m0))
    isempty(mvec) && throw(ArgumentError("m0 must be non-empty"))
    f0 = br(mvec)
    isempty(f0) && return 0.0
    n = length(mvec)
    J = zeros(Float64, length(f0), n)
    for j in 1:n
        mp = copy(mvec)
        mp[j] += eps_f
        J[:, j] = (br(mp) .- f0) ./ eps_f
    end
    return maximum(sum(abs, @view J[i, :]) for i in 1:size(J, 1))
end

"""
    contraction_certificate(br, m0; ε=1e-4) -> NamedTuple

Estimate local contraction properties around `m0`:
`(modulus, is_contraction, unique, rate)`. Note that `modulus` is a local finite-difference
estimate at `m0`; global Banach uniqueness holds when the Lipschitz bound holds globally
on a complete invariant domain.
"""
function contraction_certificate(br, m0; ε::Real = 1.0e-4)
    q = contraction_modulus(br, m0; ε = ε)
    return (modulus = q, is_contraction = q < 1.0, unique = q < 1.0, rate = q)
end

"""
    picard(br, m0; damping=1.0, maxiter=1000, tol=1e-12) -> NamedTuple

Damped Picard iteration `m_{k+1} = (1 - damping) m_k + damping * br(m_k)` of `br` from `m0`.
Convergence is tested against the true fixed-point residual `‖br(m) - m‖_∞ < tol` (not
the damping-shrunk step size). Returns `(fixedpoint, history, iterations, converged, residual)`.
"""
function picard(br, m0; damping::Real = 1.0, maxiter::Int = 1000, tol::Real = 1.0e-12)
    α = Float64(damping)
    (0.0 < α <= 1.0) || throw(ArgumentError("damping must lie in (0, 1], got $damping"))
    maxiter >= 1 || throw(ArgumentError("maxiter must be >= 1, got $maxiter"))
    tol_f = Float64(tol)
    m = m0
    history = Any[m0]
    res = Inf
    for it in 1:maxiter
        m_br = br(m)
        res = _fp_supnorm(m_br .- m)
        mnew = (1.0 - α) .* m .+ α .* m_br
        push!(history, mnew)
        if res < tol_f
            return (
                fixedpoint = mnew, history = history, iterations = it, converged = true,
                residual = res,
            )
        end
        m = mnew
    end
    return (
        fixedpoint = m, history = history, iterations = maxiter, converged = false,
        residual = res,
    )
end

"""
    geometric_rate(history) -> Float64

Empirical geometric convergence rate from a Picard `history`: the geometric mean
of successive step-size ratios `‖m_{n+1} - m_n‖ / ‖m_n - m_{n-1}‖`. Returns `NaN` if
fewer than two nonzero steps are present.
"""
function geometric_rate(history)
    steps = Float64[
        _fp_supnorm(history[i + 1] .- history[i])
            for i in 1:(length(history) - 1)
    ]
    steps = filter(>(0.0), steps)
    length(steps) < 2 && return NaN
    ratios = Float64[steps[i + 1] / steps[i] for i in 1:(length(steps) - 1)]
    return isempty(ratios) ? NaN : exp(sum(log, ratios) / length(ratios))
end
