#=
CoarseGrain: the REVERSE of `sample_graphon` — coarse-grain a fine network /
coupling to a coarser one by a **measure-weighted block average** (a left Kan
extension / quotient of the profunctor along a partition of the index category).

Given a `ProfunctorCoupling` on `K` groups and a partition into blocks, the coarse
measure of a block is `m_B = Σ_{l∈B} m_l` and the coarse profunctor is

    w_BC = (Σ_{k∈B} Σ_{l∈C} m_k·w(k,l)·m_l) / (m_B·m_C),

the interaction averaged over the blocks with the node measure as weight. This is
the construction that turns an explicit contact network into a graphon/stochastic-
block coupling while preserving the total weighted interaction. The block-constant
consistency (coarse-graining recovers block parameters and preserves block-summed
pressure exactly) is proved in `proofs/.../CoarseGrain.lean`.
=#

"""
    coarse_grain(P::ProfunctorCoupling, blocks::Vector{Vector{Int}}) -> ProfunctorCoupling

Measure-weighted block average of `P` over a partition `blocks` of `1:P.K`. The
coarse measure is the block mass `m_B = Σ_{l∈B} m_l`; the coarse profunctor is the
mass-weighted average interaction `w_BC = (Σ_{k∈B,l∈C} m_k w(k,l) m_l)/(m_B m_C)`.
"""
function coarse_grain(P::ProfunctorCoupling, blocks::Vector{Vector{Int}})
    K = length(blocks)
    mB = [sum(P.m[l] for l in B) for B in blocks]
    W = zeros(K, K)
    for a in 1:K, b in 1:K
        num = sum(P.m[k] * P.w[k, l] * P.m[l] for k in blocks[a], l in blocks[b])
        W[a, b] = num / (mB[a] * mB[b])
    end
    ProfunctorCoupling(K, W, mB)
end

"""
    block_feature(feature, blocks, m) -> Vector

The measure-weighted block averages `c_B = (Σ_{l∈B} feature[l]·m_l)/m_B` of a
per-group feature — the corresponding coarse-grained feature functor.
"""
function block_feature(feature::AbstractVector, blocks::Vector{Vector{Int}}, m::AbstractVector)
    [sum(feature[l] * m[l] for l in B) / sum(m[l] for l in B) for B in blocks]
end

"""
    network_to_graphon(A, blocks) -> ProfunctorCoupling

Treat a weighted contact/adjacency matrix `A` (uniform node measure `1/n`) as a
fine coupling and coarse-grain it to `blocks` — an explicit network turned into a
stochastic-block / graphon coupling.
"""
function network_to_graphon(A::AbstractMatrix, blocks::Vector{Vector{Int}})
    n = size(A, 1)
    coarse_grain(ProfunctorCoupling(n, Matrix{Float64}(A), fill(1.0 / n, n)), blocks)
end
