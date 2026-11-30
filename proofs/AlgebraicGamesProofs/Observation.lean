import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import AlgebraicGamesProofs.LensCategory

set_option autoImplicit false

/-!
# Reporting Channels as Composable Observation Lenses & Convex Belief Updates

Formalises `src/Observation.jl` and `ext/AlgebraicGamesEcologicalMonitoringExt.jl`:

* **`reportingChannelLens a`**: scalar surveillance channel `Lens ℝ ℝ ℝ ℝ` with
  forward under-ascertainment `x ↦ a · x` and adjoint backward sensitivity `r ↦ a · r`.
* **`reportingChannelLens_comp`** & **`reportingChannelLens_one`**: lens composition of
  reporting channels multiplies ascertainment rates (`a; b = b · a`), with the perfect
  channel `a = 1` equal to `Lens.id`.
* **`linearObsLens H`**: general linear observation channel `Lens (Fin n → ℝ) (Fin n → ℝ)
  (Fin m → ℝ) (Fin m → ℝ)` with forward matrix action `(H x)_i = ∑_j H_{ij} x_j` and
  adjoint backward transpose `(Hᵀ r)_j = ∑_i H_{ij} r_i` (matching `observation_lens` in
  `AlgebraicGamesEcologicalMonitoringExt`).
* **`linearObsLens_comp`**: `Lens.comp (linearObsLens H₁) (linearObsLens H₂) =
  linearObsLens (matMul H₂ H₁)` — functoriality of both forward matrix multiplication and
  contravariant transpose adjoints.
* **`beliefUpdate_between`** & **`beliefUpdate_error_shrinks`**: two-sided convex
  invariance `min prior obs ≤ post ≤ max prior obs` (without ordering assumptions on
  `prior` vs `obs`) and exact innovation-error contraction `|post - obs| = (1 - t) |prior - obs|`.
-/

namespace AlgebraicGamesProofs

open Finset

/-- Scalar surveillance / reporting channel as a `Lens ℝ ℝ ℝ ℝ`:
forward maps true prevalence `x ↦ a * x`, backward maps shadow price `r ↦ a * r`. -/
def reportingChannelLens (a : ℝ) : Lens ℝ ℝ ℝ ℝ where
  view x := a * x
  update _ r := a * r

/-- **Reporting channel lenses compose by multiplying ascertainments** (both forward and backward). -/
theorem reportingChannelLens_comp (a b : ℝ) :
    Lens.comp (reportingChannelLens a) (reportingChannelLens b) =
      reportingChannelLens (b * a) := by
  unfold Lens.comp reportingChannelLens
  congr 1
  · funext x; dsimp only [Function.comp]; ring
  · funext _ r; ring

/-- **The perfect reporting channel `a = 1` is the identity lens.** -/
theorem reportingChannelLens_one :
    reportingChannelLens 1 = Lens.id ℝ ℝ := by
  unfold reportingChannelLens Lens.id
  congr 1
  · funext x; exact one_mul x
  · funext _ r; exact one_mul r

/-- Matrix multiplication `(A · B)_{i k} = ∑_j A_{i j} B_{j k}`. -/
def obsMatMul {p m n : ℕ} (A : Fin p → Fin m → ℝ) (B : Fin m → Fin n → ℝ) :
    Fin p → Fin n → ℝ :=
  fun i k => ∑ j : Fin m, A i j * B j k

/-- General linear observation lens `(H x, Hᵀ r)` matching `observation_lens` for finite
surveillance matrices `H : ℝ^{m × n}`. -/
def linearObsLens {m n : ℕ} (H : Fin m → Fin n → ℝ) :
    Lens (Fin n → ℝ) (Fin n → ℝ) (Fin m → ℝ) (Fin m → ℝ) where
  view x i := ∑ j : Fin n, H i j * x j
  update _ r j := ∑ i : Fin m, H i j * r i

/-- **Functoriality of linear observation lenses**: sequential composition of two matrix
observation lenses `H₁ : ℝ^{m × n}` and `H₂ : ℝ^{p × m}` equals the observation lens of
their matrix product `H₂ H₁` (forward `H₂ (H₁ x) = (H₂ H₁) x` and contravariant backward
`H₁ᵀ (H₂ᵀ r) = (H₂ H₁)ᵀ r`). -/
theorem linearObsLens_comp {n m p : ℕ}
    (H₁ : Fin m → Fin n → ℝ) (H₂ : Fin p → Fin m → ℝ) :
    Lens.comp (linearObsLens H₁) (linearObsLens H₂) =
      linearObsLens (obsMatMul H₂ H₁) := by
  unfold Lens.comp linearObsLens obsMatMul
  congr 1
  · funext x i
    dsimp only [Function.comp]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  · funext _ r k
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Precision-weighted convex belief update `post = (1 - t) * prior + t * obs`. -/
def beliefUpdate (prior obs t : ℝ) : ℝ :=
  (1 - t) * prior + t * obs

/-- **Two-sided convex invariance of belief updates**: for any `prior`, `obs`, and
`t ∈ [0, 1]` (regardless of whether `prior ≤ obs` or `obs ≤ prior`), `beliefUpdate`
lies in `[min prior obs, max prior obs]`. -/
theorem beliefUpdate_between {prior obs t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min prior obs ≤ beliefUpdate prior obs t ∧
      beliefUpdate prior obs t ≤ max prior obs := by
  unfold beliefUpdate
  rcases le_total prior obs with hle | hge
  · rw [min_eq_left hle, max_eq_right hle]
    constructor
    · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hle)]
    · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith) (sub_nonneg.mpr hle)]
  · rw [min_eq_right hge, max_eq_left hge]
    constructor
    · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - t by linarith) (sub_nonneg.mpr hge)]
    · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hge)]

/-- **Innovation error contraction**: updating towards `obs` with gain `t ∈ [0, 1]`
scales the distance to `obs` by exactly `(1 - t) ≤ 1`. -/
theorem beliefUpdate_error_shrinks {prior obs t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    |beliefUpdate prior obs t - obs| = (1 - t) * |prior - obs| ∧
      |beliefUpdate prior obs t - obs| ≤ |prior - obs| := by
  unfold beliefUpdate
  have hdiff : (1 - t) * prior + t * obs - obs = (1 - t) * (prior - obs) := by ring
  have h1mt : 0 ≤ 1 - t := by linarith
  have heq : |(1 - t) * prior + t * obs - obs| = (1 - t) * |prior - obs| := by
    rw [hdiff, abs_mul, abs_of_nonneg h1mt]
  refine ⟨heq, ?_⟩
  rw [heq]
  nlinarith [abs_nonneg (prior - obs)]

/-- Backward-compatible scalar composition identity. -/
theorem channel_compose (a b x : ℝ) : a * (b * x) = (a * b) * x := by ring

/-- Backward-compatible perfect channel identity. -/
theorem channel_perfect (x : ℝ) : (1 : ℝ) * x = x := one_mul x

/-- Backward-compatible ordered belief-update enclosure. -/
theorem belief_between {prior obs t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hle : prior ≤ obs) :
    prior ≤ (1 - t) * prior + t * obs ∧ (1 - t) * prior + t * obs ≤ obs := by
  have h := beliefUpdate_between (prior := prior) (obs := obs) h0 h1
  rwa [beliefUpdate, min_eq_left hle, max_eq_right hle] at h

end AlgebraicGamesProofs
