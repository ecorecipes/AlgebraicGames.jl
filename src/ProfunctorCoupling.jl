#=
ProfunctorCoupling: the mean-field / graphon coupling as a weighted coend over a
profunctor `w : Kᵒᵖ × K → ℝ≥0` against feature functor `F : K → ℝ` with measure `m`.
=#

"""
    ProfunctorCoupling(K, w, m)

A coupling presented by a profunctor `w` (a `K × K` matrix on the group category)
and a measure `m` (group sizes / coproduct weights of length `K`).
"""
struct ProfunctorCoupling
    K::Int
    w::Matrix{Float64}
    m::Vector{Float64}
    function ProfunctorCoupling(
            K::Int, w::AbstractMatrix{<:Real},
            m::AbstractVector{<:Real}
        )
        K >= 1 || throw(InvalidGameNetError("ProfunctorCoupling requires K >= 1, got $K"))
        size(w) == (K, K) ||
            throw(InvalidGameNetError("Profunctor matrix w must have size ($K, $K), got $(size(w))"))
        length(m) == K ||
            throw(InvalidGameNetError("Measure vector m must have length $K, got $(length(m))"))
        return new(K, Matrix{Float64}(w), Vector{Float64}(m))
    end
end

"""
    coend(P::ProfunctorCoupling, feature) -> Vector{Float64}

The coend `Zᵏ = ∫^l w(k,l)·F(l)·m(l) = Σ_l w(k,l)·feature[l]·m(l)` of the profunctor
`P.w` against the feature functor `feature : group → ℝ`.
"""
function coend(P::ProfunctorCoupling, feature::AbstractVector)
    length(feature) == P.K ||
        throw(DimensionMismatch("feature vector length $(length(feature)) != P.K = $(P.K)"))
    return [sum(P.w[k, l] * feature[l] * P.m[l] for l in 1:(P.K)) for k in 1:(P.K)]
end

"""
    mean_field_coend(gg::StrategicVaccinationGraphon, P) -> Vector{Float64}

The strategic-vaccination infection pressure `Zᵏ` realized as a coend: the contact
matrix is the profunctor, `m` the group sizes, and the feature is `ᾱ^l(I)·p^l(I)`.
Equal to `graphon_pressure(gg, P)`.
"""
function mean_field_coend(gg::StrategicVaccinationGraphon, P::AbstractMatrix)
    feature = [gg.αbarI[l] * P[l, 2] for l in 1:(gg.model.K)]
    return coend(ProfunctorCoupling(gg.model.K, gg.w, gg.m), feature)
end

"""
    graphon_coend(kernel, feature, x; n=2000) -> Float64

The continuum coend `Z(x) = ∫₀¹ kernel(x,y)·feature(y) dy`, evaluated by the
midpoint rule on `n` cells. This is the `K → ∞` graphon limit of [`coend`](@ref).
"""
function graphon_coend(kernel::Function, feature::Function, x::Real; n::Int = 2000)
    n >= 1 || throw(ArgumentError("Quadrature cells n must be >= 1, got $n"))
    h = 1.0 / n
    return h * sum(kernel(x, (l - 0.5) * h) * feature((l - 0.5) * h) for l in 1:n)
end

"""
    sample_graphon(kernel, K) -> ProfunctorCoupling

Discretize a continuum graphon `kernel : [0,1]² → ℝ≥0` at `K` midpoints with the
uniform measure `m = 1/K`, giving a finite [`ProfunctorCoupling`](@ref) whose coend is
the midpoint Riemann sum of the integral coend.
"""
function sample_graphon(kernel::Function, K::Int)
    K >= 1 || throw(ArgumentError("Graphon discretization K must be >= 1, got $K"))
    pts = [(l - 0.5) / K for l in 1:K]
    w = [Float64(kernel(pts[k], pts[l])) for k in 1:K, l in 1:K]
    return ProfunctorCoupling(K, w, fill(1.0 / K, K))
end
