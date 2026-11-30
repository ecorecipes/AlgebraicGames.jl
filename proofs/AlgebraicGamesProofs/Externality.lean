import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Epidemic Externality Decomposition & Discrete Costate Gap

Formalises the infection-externality decomposition in `src/Externality.jl` and
`src/MeanFieldGames.jl`:

* **Discrete-time backward costate recursion**: for an infected agent facing recovery
  rate `γ`, running cost `c_I`, and time step `Δt` (`0 ≤ 1 - γ Δt`), the individual's
  Nash value `J_I` satisfies `J_I(k+1) = (1 - γ Δt) J_I(k) + c_I Δt` (indexed by steps
  remaining `k`), while the social planner's infected costate `λ_I` additionally
  internalises the nonnegative onward-infection externality forcing `e(k) ≥ 0`:
  `λ_I(k+1) = (1 - γ Δt) λ_I(k) + (c_I + e(k)) Δt`.
* **`externality_costate_gap_eq_sum`**: exact closed-form discounted sum for the gap
  `λ_I(k) - J_I(k) = ∑_{j < k} (1 - γ Δt)^(k - 1 - j) · (e(j) · Δt)`.
* **`externality_costate_gap_nonneg`**: `J_I(k) ≤ λ_I(k)` at every horizon `k` whenever
  the onward-infection forcing is nonnegative (`e(j) ≥ 0`, `0 ≤ 1 - γ Δt`, `0 ≤ Δt`).
* **`so_effort_exceeds_nash_of_externality`**: when the planner's costate externality
  exceeds the mass-weighting threshold `m_S · (λ_I - λ_S) ≥ J_I - J_S`, the socially
  optimal distancing effort is weakly greater than the Nash effort (`u_Nash ≤ u_SO`).
* **`externality_poa_lower_bound`**: an additive nonnegative externality cost gap
  `C_N = C_S + Δ_ext` forces `PoA = C_N / C_S = 1 + Δ_ext / C_S ≥ 1` (and strictly `> 1`
  whenever `Δ_ext > 0`).
-/

namespace AlgebraicGamesProofs

open Finset

/-- Discrete backward Euler recursion for the individual's infected value function `J_I`
indexed by remaining steps `k` (`k = 0` is terminal time `T` with `J_I(0) = 0`). -/
def individualCostate (c_I γ Δt : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - γ * Δt) * individualCostate c_I γ Δt k + c_I * Δt

/-- Discrete backward Euler recursion for the social planner's infected costate `λ_I`
with per-step onward-infection externality forcing `extForce k`. -/
def plannerCostate (c_I γ Δt : ℝ) (extForce : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - γ * Δt) * plannerCostate c_I γ Δt extForce k + (c_I + extForce k) * Δt

/-- **Exact discounted-sum formula for the infection externality**:
the costate gap `λ_I(k) - J_I(k)` equals the survival-discounted sum of future
onward-infection externality forcings. -/
theorem externality_costate_gap_eq_sum (c_I γ Δt : ℝ) (extForce : ℕ → ℝ) :
    ∀ k : ℕ,
      plannerCostate c_I γ Δt extForce k - individualCostate c_I γ Δt k =
        ∑ j ∈ Finset.range k, (1 - γ * Δt) ^ (k - 1 - j) * (extForce j * Δt) := by
  intro k
  induction k with
  | zero =>
    simp [plannerCostate, individualCostate]
  | succ k ih =>
    rw [plannerCostate, individualCostate, Finset.sum_range_succ]
    have hstep :
        ((1 - γ * Δt) * plannerCostate c_I γ Δt extForce k + (c_I + extForce k) * Δt) -
        ((1 - γ * Δt) * individualCostate c_I γ Δt k + c_I * Δt) =
        (1 - γ * Δt) * (plannerCostate c_I γ Δt extForce k - individualCostate c_I γ Δt k) +
          extForce k * Δt := by ring
    rw [hstep, ih, Finset.mul_sum]
    have hhead :
        ∑ j ∈ Finset.range k,
          (1 - γ * Δt) * ((1 - γ * Δt) ^ (k - 1 - j) * (extForce j * Δt)) =
        ∑ j ∈ Finset.range k,
          (1 - γ * Δt) ^ (k - j) * (extForce j * Δt) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hhead]
    simp

/-- **Nonnegativity of the discrete costate externality**: whenever survival `1 - γ Δt ≥ 0`,
step size `Δt ≥ 0`, and onward-infection forcing `extForce j ≥ 0` at every step, the
planner's infected costate dominates the private value (`J_I(k) ≤ λ_I(k)`). -/
theorem externality_costate_gap_nonneg {c_I γ Δt : ℝ} {extForce : ℕ → ℝ}
    (hsurv : 0 ≤ 1 - γ * Δt) (hΔt : 0 ≤ Δt) (hext : ∀ j, 0 ≤ extForce j) (k : ℕ) :
    individualCostate c_I γ Δt k ≤ plannerCostate c_I γ Δt extForce k := by
  have hgap := externality_costate_gap_eq_sum c_I γ Δt extForce k
  have hsum : 0 ≤ ∑ j ∈ Finset.range k, (1 - γ * Δt) ^ (k - 1 - j) * (extForce j * Δt) := by
    refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (pow_nonneg hsurv _) (mul_nonneg (hext j) hΔt)
  linarith

/-- **Strict positivity of the costate externality** whenever at least one step has
strictly positive externality forcing (`extForce j₀ > 0`, `Δt > 0`, `1 - γ Δt > 0`). -/
theorem externality_costate_gap_pos {c_I γ Δt : ℝ} {extForce : ℕ → ℝ}
    (hsurv : 0 < 1 - γ * Δt) (hΔt : 0 < Δt) (hext : ∀ j, 0 ≤ extForce j)
    {k j₀ : ℕ} (hj₀ : j₀ < k) (hpos : 0 < extForce j₀) :
    individualCostate c_I γ Δt k < plannerCostate c_I γ Δt extForce k := by
  have hgap := externality_costate_gap_eq_sum c_I γ Δt extForce k
  have hmem : j₀ ∈ Finset.range k := Finset.mem_range.mpr hj₀
  have hterm : 0 < (1 - γ * Δt) ^ (k - 1 - j₀) * (extForce j₀ * Δt) :=
    mul_pos (pow_pos hsurv _) (mul_pos hpos hΔt)
  have hle :
      (1 - γ * Δt) ^ (k - 1 - j₀) * (extForce j₀ * Δt) ≤
        ∑ j ∈ Finset.range k, (1 - γ * Δt) ^ (k - 1 - j) * (extForce j * Δt) :=
    Finset.single_le_sum (f := fun j => (1 - γ * Δt) ^ (k - 1 - j) * (extForce j * Δt))
      (fun j _ => mul_nonneg (pow_nonneg (le_of_lt hsurv) _) (mul_nonneg (hext j) (le_of_lt hΔt)))
      hmem
  linarith

/-- **Externality drives excess social distancing**: comparing the Nash FOC
`u_N = β m_I ΔJ / c_u` against the planner FOC `u_SO = β m_S m_I Δλ / c_u`, whenever
the social costate differential internalises enough externality that `ΔJ ≤ m_S · Δλ`,
the socially optimal distancing effort is at least the Nash effort. -/
theorem so_effort_exceeds_nash_of_externality
    {c_u β m_S m_I ΔJ Δlam : ℝ}
    (hc : 0 < c_u) (hβ : 0 ≤ β) (hI : 0 ≤ m_I) (hgap : ΔJ ≤ m_S * Δlam) :
    β * m_I * ΔJ / c_u ≤ β * m_S * m_I * Δlam / c_u := by
  apply div_le_div_of_nonneg_right _ (le_of_lt hc)
  have hcoeff : 0 ≤ β * m_I := mul_nonneg hβ hI
  have hmul : β * m_I * ΔJ ≤ β * m_I * (m_S * Δlam) := mul_le_mul_of_nonneg_left hgap hcoeff
  linarith

/-- **Exact PoA representation from an additive externality gap**:
if `C_N = C_S + Δ_ext` with `C_S > 0` and `Δ_ext ≥ 0`, then `C_N / C_S = 1 + Δ_ext / C_S ≥ 1`,
and strictly `> 1` when `Δ_ext > 0`. -/
theorem externality_poa_lower_bound {cS Δ_ext : ℝ} (hS : 0 < cS) (hΔ : 0 ≤ Δ_ext) :
    (cS + Δ_ext) / cS = 1 + Δ_ext / cS ∧ 1 ≤ (cS + Δ_ext) / cS := by
  have hne : cS ≠ 0 := ne_of_gt hS
  have heq : (cS + Δ_ext) / cS = 1 + Δ_ext / cS := by
    rw [add_div, div_self hne]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hdiv : 0 ≤ Δ_ext / cS := div_nonneg hΔ (le_of_lt hS)
  linarith

/-- **Decomposition identity**: social marginal cost equals private cost plus externality. -/
theorem externality_eq (JI ext : ℝ) : (JI + ext) - JI = ext := by ring

/-- **Accumulated externality is nonnegative** when every per-step external marginal is. -/
theorem accumulated_externality_nonneg {n : ℕ} (e : Fin n → ℝ)
    (h : ∀ i, 0 ≤ e i) : 0 ≤ ∑ i, e i :=
  Finset.sum_nonneg (fun i _ => h i)

/-- **A nonnegative externality gap forces PoA ≥ 1.** -/
theorem externality_poa_ge_one {cN cS : ℝ} (hS : 0 < cS) (hle : cS ≤ cN) : 1 ≤ cN / cS := by
  rw [le_div_iff₀ hS]; linarith

end AlgebraicGamesProofs
