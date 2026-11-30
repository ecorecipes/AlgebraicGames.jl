import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Banach Fixed-Point Theory for Mean-Field Equilibrium Iteration

Formalises the fixed-point guarantees behind `src/FixedPoint.jl` (`contraction_certificate`,
`picard`, `geometric_rate`) and `src/MeanFieldGames.jl` (`mean_field_trace`):

For any `q`-contraction `f : ℝ → ℝ` (`0 ≤ q < 1`, `∀ x y, |f x - f y| ≤ q · |x - y|`):

* **`contraction_unique_fixed_point`**: at most one fixed point.
* **`iter_step_contract`**: geometric contraction of successive Picard steps
  `|fⁿ⁺¹ x - fⁿ x| ≤ qⁿ · |f x - x|`.
* **`contraction_exists_unique_fixed_point`**: **Banach existence + uniqueness** — there
  exists a unique `x* : ℝ` such that `f x* = x*`, proved via Mathlib's `ContractingWith`
  on the complete metric space `ℝ`.
* **`iter_dist_fixed_point_le`**: exact geometric convergence bound
  `|iter f n x - x*| ≤ qⁿ · |x - x*|`.
* **`iter_apriori_error_bound`**: Banach a-priori error bound
  `|iter f n x - x*| ≤ qⁿ / (1 - q) · |f x - x|`.
* **`iter_aposteriori_error_bound`**: Banach a-posteriori residual bound
  `|iter f n x - x*| ≤ |iter f (n + 1) x - iter f n x| / (1 - q)` (certifying the
  true fixed-point stopping criterion `‖br(m) - m‖_∞` in `mean_field_trace` and `picard`).
-/

namespace AlgebraicGamesProofs

/-- `n`-fold Picard iteration of `f`. -/
def iter (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => f (iter f n x)

/-- Equivalence between `iter f n x` and Mathlib's `f^[n] x`. -/
theorem iter_eq_iterate (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    iter f n x = f^[n] x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [iter, ih, Function.iterate_succ_apply']

/-- **A contraction has at most one fixed point.** -/
theorem contraction_unique_fixed_point {f : ℝ → ℝ} {q : ℝ} (hq : q < 1)
    (hf : ∀ x y, |f x - f y| ≤ q * |x - y|) {a b : ℝ}
    (ha : f a = a) (hb : f b = b) : a = b := by
  have h := hf a b
  rw [ha, hb] at h
  have hnn : (0 : ℝ) ≤ |a - b| := abs_nonneg _
  have hle : |a - b| ≤ 0 := by
    by_contra hpos
    push Not at hpos
    nlinarith [h, mul_pos (show (0 : ℝ) < 1 - q by linarith) hpos]
  have : a - b = 0 := abs_eq_zero.mp (le_antisymm hle hnn)
  linarith

/-- **The Picard steps contract geometrically**: `|fⁿ⁺¹ x - fⁿ x| ≤ qⁿ · |f x - x|`. -/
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
      _ ≤ q * (q ^ k * |f x - x|) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (k + 1) * |f x - x| := by ring

/-- Lifting a real contraction `|f x - f y| ≤ q · |x - y|` (`0 ≤ q < 1`) to Mathlib's
`ContractingWith ⟨q, hq0⟩ f` on `ℝ`. -/
private theorem toContractingWith {f : ℝ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hf : ∀ x y, |f x - f y| ≤ q * |x - y|) :
    ContractingWith (⟨q, hq0⟩ : NNReal) f := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast hq1
  · rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simpa [Real.dist_eq] using hf x y

/-- **Banach Fixed-Point Existence and Uniqueness**: every `q`-contraction `f : ℝ → ℝ`
(`0 ≤ q < 1`) has a unique fixed point `x*` (`f x* = x*`). -/
theorem contraction_exists_unique_fixed_point {f : ℝ → ℝ} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hf : ∀ x y, |f x - f y| ≤ q * |x - y|) :
    ∃! xstar : ℝ, f xstar = xstar := by
  have hcw := toContractingWith hq0 hq1 hf
  refine ⟨hcw.fixedPoint f, hcw.fixedPoint_isFixedPt, fun y hy => ?_⟩
  exact hcw.fixedPoint_unique hy

/-- **Geometric distance decay to the fixed point**:
`|iter f n x - x*| ≤ qⁿ · |x - x*|`. -/
theorem iter_dist_fixed_point_le {f : ℝ → ℝ} {q : ℝ} (hq0 : 0 ≤ q)
    (hf : ∀ x y, |f x - f y| ≤ q * |x - y|) {xstar : ℝ} (hfp : f xstar = xstar)
    (x : ℝ) : ∀ n : ℕ, |iter f n x - xstar| ≤ q ^ n * |x - xstar| := by
  intro n
  induction n with
  | zero => simp [iter]
  | succ k ih =>
    calc |iter f (k + 1) x - xstar|
        = |f (iter f k x) - f xstar| := by rw [iter, hfp]
      _ ≤ q * |iter f k x - xstar| := hf _ _
      _ ≤ q * (q ^ k * |x - xstar|) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (k + 1) * |x - xstar| := by ring

/-- **Banach a-posteriori residual bound**: the distance from any iterate `iter f n x`
to the fixed point `x*` is bounded by `|f(xₙ) - xₙ| / (1 - q)`. This directly certifies
the fixed-point residual stopping criterion `‖br(m) - m‖_∞` in `src/FixedPoint.jl`. -/
theorem iter_aposteriori_error_bound {f : ℝ → ℝ} {q : ℝ} (_hq0 : 0 ≤ q) (hq1 : q < 1)
    (hf : ∀ x y, |f x - f y| ≤ q * |x - y|) {xstar : ℝ} (hfp : f xstar = xstar)
    (x : ℝ) (n : ℕ) :
    |iter f n x - xstar| ≤ |iter f (n + 1) x - iter f n x| / (1 - q) := by
  have h1mq : 0 < 1 - q := by linarith
  rw [le_div_iff₀ h1mq]
  have htri : |iter f n x - xstar| ≤
      |iter f n x - iter f (n + 1) x| + |iter f (n + 1) x - xstar| := by
    have hsplit : iter f n x - xstar =
        (iter f n x - iter f (n + 1) x) + (iter f (n + 1) x - xstar) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  have hstep : |iter f (n + 1) x - xstar| ≤ q * |iter f n x - xstar| := by
    have heq : iter f (n + 1) x - xstar = f (iter f n x) - f xstar := by rw [iter, hfp]
    rw [heq]
    exact hf (iter f n x) xstar
  have hsym : |iter f n x - iter f (n + 1) x| = |iter f (n + 1) x - iter f n x| :=
    abs_sub_comm _ _
  nlinarith

/-- **Banach a-priori error bound**: `|iter f n x - x*| ≤ qⁿ · |f x - x| / (1 - q)`. -/
theorem iter_apriori_error_bound {f : ℝ → ℝ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hf : ∀ x y, |f x - f y| ≤ q * |x - y|) {xstar : ℝ} (hfp : f xstar = xstar)
    (x : ℝ) (n : ℕ) :
    |iter f n x - xstar| ≤ q ^ n * |f x - x| / (1 - q) := by
  have h1mq : 0 < 1 - q := by linarith
  have hpost := iter_aposteriori_error_bound hq0 hq1 hf hfp x n
  have hstep := iter_step_contract hq0 hf x n
  exact le_trans hpost (div_le_div_of_nonneg_right hstep (le_of_lt h1mq))

end AlgebraicGamesProofs
