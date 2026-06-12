#=
FixedPoint: a convergence / equilibrium-selection layer for the mean-field
fixed point. The package's `mean_field_trace` finds `BR(m*) = m*` by damped
Picard iteration but offers no guarantee. Banach's theorem supplies one: if the
best-response map is a contraction, the fixed point exists, is **unique**, and
Picard converges geometrically. This module estimates the contraction modulus and
exposes a certificate; the Banach facts themselves are proved in
`proofs/.../FixedPoint.lean`.
=#

_fp_supnorm(x) = x isa AbstractArray ? maximum(abs, x) : abs(x)

"""
    contraction_modulus(br, m0; ε=1e-4) -> Float64

Estimate the Lipschitz constant (in the sup-norm) of the best-response map `br`
near `m0` by finite differences: the ∞-operator norm of the Jacobian (the maximum
absolute row sum). A value `< 1` indicates a local contraction. `m0` may be a
scalar or an `AbstractVector`.
"""
function contraction_modulus(br, m0; ε::Float64=1e-4)
    if m0 isa Number
        return abs((br(m0 + ε) - br(m0)) / ε)
    end
    m0 = collect(float.(m0))
    f0 = br(m0)
    n = length(m0)
    J = zeros(length(f0), n)
    for j in 1:n
        mp = copy(m0); mp[j] += ε
        J[:, j] = (br(mp) .- f0) ./ ε
    end
    maximum(sum(abs, @view J[i, :]) for i in 1:size(J, 1))
end

"""
    contraction_certificate(br, m0; ε=1e-4) -> NamedTuple

`(modulus, is_contraction, unique, rate)`. When `is_contraction` (modulus < 1)
Banach guarantees a unique fixed point and geometric convergence at rate `modulus`.
"""
function contraction_certificate(br, m0; ε::Float64=1e-4)
    q = contraction_modulus(br, m0; ε=ε)
    (modulus=q, is_contraction=q < 1, unique=q < 1, rate=q)
end

"""
    picard(br, m0; damping=1.0, maxiter=1000, tol=1e-12) -> NamedTuple

Plain (optionally damped) Picard iteration of `br` from `m0`, returning
`(fixedpoint, history, iterations, converged)`. `history` is the full iterate
sequence (for diagnosing the empirical rate via [`geometric_rate`](@ref)).
"""
function picard(br, m0; damping::Float64=1.0, maxiter::Int=1000, tol::Float64=1e-12)
    m = m0
    history = Any[m0]
    for it in 1:maxiter
        mnew = (1 - damping) .* m .+ damping .* br(m)
        push!(history, mnew)
        if _fp_supnorm(mnew .- m) < tol
            return (fixedpoint=mnew, history=history, iterations=it, converged=true)
        end
        m = mnew
    end
    (fixedpoint=m, history=history, iterations=maxiter, converged=false)
end

"""
    geometric_rate(history) -> Float64

Empirical geometric convergence rate from a Picard `history`: the geometric mean
of successive step-size ratios `‖mₙ₊₁ − mₙ‖ / ‖mₙ − mₙ₋₁‖`. Returns `NaN` if too
few nonzero steps.
"""
function geometric_rate(history)
    steps = [_fp_supnorm(history[i+1] .- history[i]) for i in 1:length(history)-1]
    steps = filter(>(0), steps)
    length(steps) < 2 && return NaN
    ratios = [steps[i+1] / steps[i] for i in 1:length(steps)-1]
    isempty(ratios) ? NaN : exp(sum(log, ratios) / length(ratios))
end
