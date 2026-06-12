import Mathlib

/-!
# Compositional policy institutions (Bridge 4)

`src/Institutions.jl` models a public-health lever as a model endomorphism and
composes levers by function composition. Here we record that this makes
institutions a monoid acting on models — composition is associative with the
identity institution as a unit — and that a vaccination subsidy is a genuine
*reduction* of the cost it targets.
-/

namespace AlgebraicGamesProofs

variable {M : Type*}

/-- **Institution composition is associative** (it is function composition). -/
theorem institution_comp_assoc (i j k : M → M) : (k ∘ j) ∘ i = k ∘ (j ∘ i) := rfl

/-- **The identity institution is a left unit.** -/
theorem institution_id_left (i : M → M) : id ∘ i = i := rfl

/-- **The identity institution is a right unit.** -/
theorem institution_id_right (i : M → M) : i ∘ id = i := rfl

/-- **A subsidy reduces the cost it targets**: scaling a nonnegative cost by a
factor `q ∈ [0,1]` (here `q = 1 − rate`) cannot increase it. -/
theorem subsidy_reduces {c q : ℝ} (hc : 0 ≤ c) (hq1 : q ≤ 1) : q * c ≤ c := by
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - q by linarith) hc]

end AlgebraicGamesProofs
