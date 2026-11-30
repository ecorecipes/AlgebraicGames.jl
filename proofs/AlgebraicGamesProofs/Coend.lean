import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Mean-field coupling as a profunctor coend (Item 3)

The infection pressure `Zᵏ = Σ_l w(k,l)·F(l)·m(l)` of `src/ProfunctorCoupling.jl`
is the **coend** of the contact profunctor `w` against the feature functor `F`,
weighted by the measure `m`. We prove the coend's defining algebra — it is
bilinear (a colimit, hence linear in the feature and additive in the profunctor),
nonnegative and monotone for nonnegative data — and the **graphon-limit anchor**:
the midpoint quadrature that turns the finite coend into the continuum integral
coend is *exact on affine integrands*, so the finite multi-population coupling is a
consistent discretization of the graphon coupling `Z(x) = ∫₀¹ w(x,y)F(y) dy`.
-/

namespace AlgebraicGamesProofs

open Finset

/-! ## The coend and its colimit algebra -/

variable {K : ℕ}

/-- The coend `Zᵏ = Σ_l w(k,l)·feat(l)·m(l)`. -/
def coend (w : Fin K → Fin K → ℝ) (feat : Fin K → ℝ) (m : Fin K → ℝ) (k : Fin K) : ℝ :=
  ∑ l, w k l * feat l * m l

/-- **Additive in the feature** (the coend is a colimit). -/
theorem coend_add_feature (w : Fin K → Fin K → ℝ) (f₁ f₂ m : Fin K → ℝ) (k : Fin K) :
    coend w (fun l => f₁ l + f₂ l) m k = coend w f₁ m k + coend w f₂ m k := by
  simp only [coend, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro l _; ring

/-- **Homogeneous in the feature.** -/
theorem coend_smul_feature (w : Fin K → Fin K → ℝ) (c : ℝ) (f m : Fin K → ℝ) (k : Fin K) :
    coend w (fun l => c * f l) m k = c * coend w f m k := by
  simp only [coend, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro l _; ring

/-- **Additive in the profunctor** (coends preserve colimits of profunctors). -/
theorem coend_add_w (w₁ w₂ : Fin K → Fin K → ℝ) (f m : Fin K → ℝ) (k : Fin K) :
    coend (fun a b => w₁ a b + w₂ a b) f m k = coend w₁ f m k + coend w₂ f m k := by
  simp only [coend, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro l _; ring

/-- **Nonnegativity** for a nonnegative profunctor, feature and measure. -/
theorem coend_nonneg {w : Fin K → Fin K → ℝ} {feat m : Fin K → ℝ} {k : Fin K}
    (hw : ∀ a b, 0 ≤ w a b) (hf : ∀ l, 0 ≤ feat l) (hm : ∀ l, 0 ≤ m l) :
    0 ≤ coend w feat m k := by
  apply Finset.sum_nonneg; intro l _
  exact mul_nonneg (mul_nonneg (hw k l) (hf l)) (hm l)

/-- **Monotone in the feature** (more infected mass ⇒ more pressure). -/
theorem coend_mono {w : Fin K → Fin K → ℝ} {f₁ f₂ m : Fin K → ℝ} {k : Fin K}
    (hw : ∀ a b, 0 ≤ w a b) (hm : ∀ l, 0 ≤ m l) (hle : ∀ l, f₁ l ≤ f₂ l) :
    coend w f₁ m k ≤ coend w f₂ m k := by
  apply Finset.sum_le_sum; intro l _
  have hwm : 0 ≤ w k l * m l := mul_nonneg (hw k l) (hm l)
  nlinarith [hle l, hwm]

/-! ## Graphon limit: the midpoint rule is exact on affine integrands

The finite coend on `n` uniform groups with measure `1/n` is the midpoint Riemann
sum of the integral coend. We show this quadrature is exact for affine integrands,
so the discretization introduces no first-order error — the finite coupling is a
consistent approximation of the continuum graphon coupling. -/

/-- The midpoints `(l + 1/2)/n` of a uniform partition of `[0,1]` average to `1/2`:
`Σ_{l<n} (l+1/2)/n = n/2`. (Proof by the reflection symmetry `l ↦ n-1-l`.) -/
theorem midpoint_sum (n : ℕ) (hn : 0 < n) :
    ∑ l ∈ Finset.range n, (((l : ℝ) + 1 / 2) / n) = (n : ℝ) / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrefl := Finset.sum_range_reflect (fun l => (((l : ℝ) + 1 / 2) / n)) n
  have h2 : (2 : ℝ) * (∑ l ∈ Finset.range n, (((l : ℝ) + 1 / 2) / n)) = n := by
    calc (2 : ℝ) * (∑ l ∈ Finset.range n, (((l : ℝ) + 1 / 2) / n))
        = (∑ l ∈ Finset.range n, (((l : ℝ) + 1 / 2) / n))
          + (∑ l ∈ Finset.range n, (((l : ℝ) + 1 / 2) / n)) := by ring
      _ = (∑ l ∈ Finset.range n, ((((n - 1 - l : ℕ) : ℝ) + 1 / 2) / n))
          + (∑ l ∈ Finset.range n, (((l : ℝ) + 1 / 2) / n)) := by rw [← hrefl]
      _ = ∑ l ∈ Finset.range n,
            (((((n - 1 - l : ℕ) : ℝ) + 1 / 2) / n) + (((l : ℝ) + 1 / 2) / n)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ l ∈ Finset.range n, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro l hl
            have hln : l ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hl)
            have hcast : ((n - 1 - l : ℕ) : ℝ) = (n : ℝ) - 1 - l := by
              rw [Nat.cast_sub hln, Nat.cast_sub hn, Nat.cast_one]
            rw [hcast]; field_simp; ring
      _ = n := by rw [Finset.sum_const, Finset.card_range]; simp
  linarith [h2]

/-- **Midpoint quadrature is exact for affine integrands.** For `φ(y) = a·y + b`,
the `n`-cell midpoint sum equals `∫₀¹ φ = a/2 + b` exactly — the consistency of the
graphon-limit discretization of the coend. -/
theorem midpoint_exact_affine (a b : ℝ) {n : ℕ} (hn : 0 < n) :
    (1 / (n : ℝ)) * ∑ l ∈ Finset.range n, (a * (((l : ℝ) + 1 / 2) / n) + b) = a / 2 + b := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, midpoint_sum n hn]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

end AlgebraicGamesProofs
