#=
ProfunctorCoupling: the mean-field / graphon coupling as a **coend over a
profunctor**.

The infection pressure of the multi-population model,

    Zᵏ = Σ_l w(k,l) · ᾱ^l(I) · p^l(I) · m^l ,

is a *weighted colimit*: with the groups as a (discrete) category `K`, the contact
matrix `w : Kᵒᵖ × K → ℝ≥0` is a **profunctor**, the per-group infected mass
`F(l) = ᾱ^l(I)·p^l(I)` is a functor `K → Vec`, the group sizes `m` are the measure
(the coproduct weighting), and `Zᵏ` is the **coend**

    Zᵏ = ∫^l  w(k,l) · F(l) · m(l) .

For a discrete index category the coend is exactly this weighted sum. The point of
the coend framing is that it survives the **graphon limit**: when `K → ∞` and `w`
becomes a measurable kernel on `[0,1]²`, the sum becomes the integral coend
`Z(x) = ∫₀¹ w(x,y) F(y) dy`, and the finite model is its Riemann discretization.
This unifies the finite multi-population and continuum graphon mean-field games.

Coend algebra (bilinearity, cocontinuity in the index, and Riemann convergence) is
proved in `proofs/.../Coend.lean`.
=#

"""
    ProfunctorCoupling

A coupling presented by a profunctor `w` (a `K×K` nonnegative matrix on the group
category) and a measure `m` (group sizes / coproduct weights).
"""
struct ProfunctorCoupling
    K::Int
    w::Matrix{Float64}
    m::Vector{Float64}
end

"""
    coend(P::ProfunctorCoupling, feature) -> Vector

The coend `Zᵏ = ∫^l w(k,l)·F(l)·m(l) = Σ_l w(k,l)·feature[l]·m[l]` of the profunctor
`P.w` against the feature functor `feature : group → ℝ`.
"""
coend(P::ProfunctorCoupling, feature::AbstractVector) =
    [sum(P.w[k, l] * feature[l] * P.m[l] for l in 1:P.K) for k in 1:P.K]

"""
    mean_field_coend(gg::StrategicVaccinationGraphon, P) -> Vector

The strategic-vaccination infection pressure `Zᵏ` realized as a coend: the contact
matrix is the profunctor, `m` the group sizes, and the feature is `ᾱ^l(I)·p^l(I)`.
Equal to `graphon_pressure(gg, P)`.
"""
function mean_field_coend(gg::StrategicVaccinationGraphon, P::AbstractMatrix)
    feature = [gg.αbarI[l] * P[l, 2] for l in 1:gg.model.K]
    coend(ProfunctorCoupling(gg.model.K, gg.w, gg.m), feature)
end

"""
    graphon_coend(kernel, feature, x; n=2000) -> Float64

The **continuum** coend `Z(x) = ∫₀¹ kernel(x,y)·feature(y) dy`, evaluated by the
midpoint rule on `n` cells. This is the `K → ∞` graphon limit of `coend`.
"""
function graphon_coend(kernel::Function, feature::Function, x::Real; n::Int=2000)
    h = 1.0 / n
    h * sum(kernel(x, (l - 0.5) * h) * feature((l - 0.5) * h) for l in 1:n)
end

"""
    sample_graphon(kernel, K) -> ProfunctorCoupling

Discretize a continuum graphon `kernel : [0,1]² → ℝ≥0` at `K` midpoints with the
uniform measure `m = 1/K`, giving a finite `ProfunctorCoupling` whose coend is the
midpoint Riemann sum of the integral coend. As `K → ∞` the coend converges to
`graphon_coend(kernel, …)`.
"""
function sample_graphon(kernel::Function, K::Int)
    pts = [(l - 0.5) / K for l in 1:K]
    w = [kernel(pts[k], pts[l]) for k in 1:K, l in 1:K]
    ProfunctorCoupling(K, w, fill(1.0 / K, K))
end
