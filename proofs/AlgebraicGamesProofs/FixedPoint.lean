import Mathlib

/-!
# Banach fixed-point facts for the mean-field equilibrium (Bridge 8)

`src/FixedPoint.jl` certifies the mean-field Picard iteration via the contraction
modulus. Here we prove the Banach guarantees it relies on, for a `q`-contraction
`f : ℝ → ℝ` (`|f x − f y| ≤ q·|x − y|`, `q < 1`):

* **uniqueness** of fixed points, and
* **geometric contraction of the Picard steps**: `|fⁿ⁺¹x − fⁿx| ≤ qⁿ·|fx − x|`,

so the iterates form a Cauchy sequence and converge at rate `q`.
-/

namespace AlgebraicGamesProofs

/-- **A contraction has at most one fixed point.** -/
theorem contraction_unique_fixed_point {f : ℝ → ℝ} {q : ℝ} (hq : q < 1)
    (hf : ∀ x y, |f x - f y| ≤ q * |x - y|) {a b : ℝ}
    (ha : f a = a) (hb : f b = b) : a = b := by
  have h := hf a b
  rw [ha, hb] at h
  have hnn : (0 : ℝ) ≤ |a - b| := abs_nonneg _
  have hle : |a - b| ≤ 0 := by
    by_contra hpos
    push_neg at hpos
    nlinarith [h, mul_pos (show (0 : ℝ) < 1 - q by linarith) hpos]
  have : a - b = 0 := abs_eq_zero.mp (le_antisymm hle hnn)
  linarith

/-- `n`-fold iteration of `f`. -/
def iter (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-- **The Picard steps contract geometrically**: `|fⁿ⁺¹x − fⁿx| ≤ qⁿ·|fx − x|`.
Hence the iterates are Cauchy and converge to the (unique) fixed point. -/
theorem iter_step_contract {f : ℝ → ℝ} {q : ℝ} (hq0 : 0 ≤ q)
    (hf : ∀ x y, |f x - f y| ≤ q * |x - y|) (x : ℝ) :
    ∀ n, |iter f (n + 1) x - iter f n x| ≤ q ^ n * |f x - x| := by
  intro n
  induction n with
  | zero => simpa only [iter, pow_zero, one_mul] using le_refl (|f x - x|)
  | succ k ih =>
    calc |iter f (k + 2) x - iter f (k + 1) x|
        = |f (iter f (k + 1) x) - f (iter f k x)| := rfl
      _ ≤ q * |iter f (k + 1) x - iter f k x| := hf _ _
      _ ≤ q * (q ^ k * |f x - x|) := by
            exact mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (k + 1) * |f x - x| := by ring

end AlgebraicGamesProofs
