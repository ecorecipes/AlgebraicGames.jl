import Mathlib

/-!
# Reporting / observation channels (Bridge 6)

`src/Observation.jl` models surveillance as a lens that under-ascertains
prevalence (`x ↦ a·x`) and a precision-weighted belief update. Here we prove the
two laws those rely on: composing reporting channels multiplies ascertainments
(with the perfect channel `a = 1` as a unit), and the belief update is a genuine
convex combination lying between the prior and the observation.
-/

namespace AlgebraicGamesProofs

/-- **Reporting channels compose by multiplying ascertainments.** -/
theorem channel_compose (a b x : ℝ) : a * (b * x) = (a * b) * x := by ring

/-- **The perfect channel `a = 1` is a unit.** -/
theorem channel_perfect (x : ℝ) : (1 : ℝ) * x = x := one_mul x

/-- **The belief update is a convex combination** of prior and observation:
`post = (1−t)·prior + t·obs` lies in `[min, max]` for `t ∈ [0,1]`. -/
theorem belief_between {prior obs t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hle : prior ≤ obs) :
    prior ≤ (1 - t) * prior + t * obs ∧ (1 - t) * prior + t * obs ≤ obs := by
  constructor
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr hle)]
  · nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - t by linarith) (sub_nonneg.mpr hle)]

end AlgebraicGamesProofs
