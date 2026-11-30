#=
CoarseGrain: measure-weighted block-average coarse-graining of a `ProfunctorCoupling`
along a partition of `1:P.K`, together with exact lumping-defect computation.
=#

function _validate_blocks(K_fine::Int, blocks::AbstractVector{<:AbstractVector{<:Integer}},
                          m::AbstractVector{<:Real})
    isempty(blocks) && throw(InvalidGameNetError("Partition `blocks` must be non-empty"))
    seen = falses(K_fine)
    for (bi, B) in enumerate(blocks)
        isempty(B) && throw(InvalidGameNetError("Block $bi in `blocks` is empty"))
        for idx in B
            (1 <= idx <= K_fine) ||
                throw(InvalidGameNetError("Block $bi index $idx out of bounds 1:$K_fine"))
            seen[idx] && throw(InvalidGameNetError("Index $idx appears in multiple blocks"))
            seen[idx] = true
        end
        mb = sum(m[l] for l in B)
        mb > 0 || throw(InvalidGameNetError("Block $bi has non-positive total mass $mb"))
    end
    all(seen) ||
        throw(InvalidGameNetError("Partition `blocks` does not cover all fine indices 1:$K_fine"))
    return nothing
end

"""
    coarse_grain(P::ProfunctorCoupling, blocks) -> ProfunctorCoupling

Measure-weighted block average of `P` over a valid partition `blocks` of `1:P.K`.
The coarse measure is the block mass `m_B = Σ_{l∈B} m_l`; the coarse profunctor is
the mass-weighted average interaction `w_BC = (Σ_{k∈B,l∈C} m_k w(k,l) m_l) / (m_B m_C)`.
"""
function coarse_grain(P::ProfunctorCoupling,
                      blocks::AbstractVector{<:AbstractVector{<:Integer}})
    _validate_blocks(P.K, blocks, P.m)
    K = length(blocks)
    mB = Float64[sum(P.m[l] for l in B) for B in blocks]
    W = zeros(Float64, K, K)
    for a in 1:K, b in 1:K
        num = sum(P.m[k] * P.w[k, l] * P.m[l] for k in blocks[a], l in blocks[b])
        W[a, b] = num / (mB[a] * mB[b])
    end
    return ProfunctorCoupling(K, W, mB)
end

"""
    block_feature(feature, blocks, m) -> Vector{Float64}

The measure-weighted block averages `c_B = (Σ_{l∈B} feature[l]·m_l) / m_B` of a
per-group feature — the corresponding coarse-grained feature functor.
"""
function block_feature(feature::AbstractVector,
                       blocks::AbstractVector{<:AbstractVector{<:Integer}},
                       m::AbstractVector)
    length(feature) == length(m) ||
        throw(DimensionMismatch("feature length $(length(feature)) != measure length $(length(m))"))
    _validate_blocks(length(m), blocks, m)
    return Float64[sum(feature[l] * m[l] for l in B) / sum(m[l] for l in B) for B in blocks]
end

"""
    coarsening_defect(P::ProfunctorCoupling, blocks) -> Float64

Exact measure-weighted block-coarsening defect:

    max_{a, b, k ∈ B_a, l ∈ B_b} |w(k, l) - w_coarse(a, b)| · (Σ_j m_j)

Returns `0.0` if and only if `P.w` is block-constant on `blocks`, in which case
[`coend`](@ref) commutes exactly with [`coarse_grain`](@ref) and [`block_feature`](@ref).
When `ResilienceCore` is loaded, `coarsening_bound(P, blocks)` wraps this defect in a
`ResilienceCore.CoarseningBound`.
"""
function coarsening_defect(P::ProfunctorCoupling,
                           blocks::AbstractVector{<:AbstractVector{<:Integer}})
    Pc = coarse_grain(P, blocks)
    max_dev = 0.0
    for (a, Ba) in enumerate(blocks), (b, Bb) in enumerate(blocks)
        wab = Pc.w[a, b]
        for k in Ba, l in Bb
            d = abs(P.w[k, l] - wab)
            d > max_dev && (max_dev = d)
        end
    end
    return max_dev * sum(abs, P.m)
end

"""
    network_to_graphon(A, blocks) -> ProfunctorCoupling

Treat a square weighted contact/adjacency matrix `A` (uniform node measure `1/n`) as a
fine coupling and coarse-grain it to `blocks` — an explicit network turned into a
stochastic-block / graphon coupling.
"""
function network_to_graphon(A::AbstractMatrix,
                            blocks::AbstractVector{<:AbstractVector{<:Integer}})
    n, nc = size(A)
    n == nc ||
        throw(InvalidGameNetError("Adjacency matrix A must be square, got $(size(A))"))
    return coarse_grain(ProfunctorCoupling(n, Matrix{Float64}(A), fill(1.0 / n, n)), blocks)
end
