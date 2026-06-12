import Mathlib

/-!
# Epidemic externality decomposition (Bridge 9)

`src/Externality.jl` splits the marginal social cost of an infection (the planner
costate `λ_I`) into the private cost the individual internalises (the Nash value
`J_I`) plus the externality `ext = λ_I − J_I` they ignore. Here we record the
clean algebra: the decomposition identity, nonnegativity of the accumulated
externality from nonnegative per-step marginals, and that a nonnegative
externality forces the Price of Anarchy to be ≥ 1.
-/

namespace AlgebraicGamesProofs

/-- **Decomposition identity**: the social marginal cost is the private cost plus
the externality, so the externality is exactly their difference. -/
theorem externality_eq (JI ext : ℝ) : (JI + ext) - JI = ext := by ring

/-- **The accumulated externality is nonnegative** when every per-step external
marginal is. -/
theorem accumulated_externality_nonneg {n : ℕ} (e : Fin n → ℝ)
    (h : ∀ i, 0 ≤ e i) : 0 ≤ ∑ i, e i :=
  Finset.sum_nonneg (fun i _ => h i)

/-- **A nonnegative externality forces PoA ≥ 1.** If the social cost is positive
and the Nash cost is at least the social cost, the Price of Anarchy `cN / cS ≥ 1`. -/
theorem externality_poa_ge_one {cN cS : ℝ} (hS : 0 < cS) (hle : cS ≤ cN) : 1 ≤ cN / cS := by
  rw [le_div_iff₀ hS]; linarith

end AlgebraicGamesProofs
