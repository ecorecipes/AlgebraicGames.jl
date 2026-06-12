import Mathlib

/-!
# Coarse-graining the coupling profunctor (Bridge 5)

`src/CoarseGrain.jl` coarse-grains a coupling by a measure-weighted block average
`w_BC = (Σ_{k∈B,l∈C} m_k w(k,l) m_l)/(m_B m_C)`. Here we prove the consistency
that makes this a faithful (left-Kan-extension–style) quotient: the block sum of a
constant interaction factors as `c·(block masses)`, so the block AVERAGE of a
constant is that constant — coarse-graining recovers block parameters exactly
(the stochastic-block-model consistency).
-/

namespace AlgebraicGamesProofs

/-- **Block sum of a constant interaction factors** as `c · m_B · m_C`. -/
theorem block_sum_const {ι κ : Type*} (B : Finset ι) (C : Finset κ)
    (m : ι → ℝ) (m' : κ → ℝ) (c : ℝ) :
    (∑ k ∈ B, ∑ l ∈ C, m k * c * m' l)
      = c * ((∑ k ∈ B, m k) * (∑ l ∈ C, m' l)) := by
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun l _ => by ring)

/-- **The measure-weighted block average of a constant interaction is that
constant** — coarse-graining recovers block parameters (SBM consistency). -/
theorem block_avg_const {ι κ : Type*} (B : Finset ι) (C : Finset κ)
    (m : ι → ℝ) (m' : κ → ℝ) (c : ℝ)
    (hden : (∑ k ∈ B, m k) * (∑ l ∈ C, m' l) ≠ 0) :
    (∑ k ∈ B, ∑ l ∈ C, m k * c * m' l) / ((∑ k ∈ B, m k) * (∑ l ∈ C, m' l)) = c := by
  rw [block_sum_const, mul_div_assoc, div_self hden, mul_one]

end AlgebraicGamesProofs
