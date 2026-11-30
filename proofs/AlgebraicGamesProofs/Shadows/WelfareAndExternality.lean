import AlgebraicGamesProofs.WelfareOrdering
import AlgebraicGamesProofs.Externality

/-!
# SA-PASS shadow module: Stackelberg Welfare Ordering & Discrete Costate Externality

Claim `ag.welfare-externality`, from `WelfareOrdering.lean` and `Externality.lean`:
game-theoretic welfare hierarchy `C_SO ≤ C_Stack ≤ C_Nash`, exact `PoA = PoS · VoR`
factorisation, exact survival-discounted costate externality gap `λ_I(k) - J_I(k) ≥ 0`,
and excess social distancing when the costate externality exceeds mass-weighting.
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs.Shadows.WelfareAndExternality

open Finset AlgebraicGamesProofs

abbrev Candidate : Prop :=
  (∀ {L F : Type} (G : StackelbergGame L F) {l_so l_st : L} {u_so u_st u_n : F},
      IsSocialOptimum G l_so u_so →
      IsStackelbergOutcome G l_st u_st →
      IsNashOutcome G u_n →
      G.C l_so u_so ≤ G.C l_st u_st ∧ G.C l_st u_st ≤ G.C G.lam₀ u_n) ∧
  (∀ {C_so C_stack C_nash : ℝ},
      C_so ≠ 0 → C_stack ≠ 0 →
      C_nash / C_so = (C_stack / C_so) * (C_nash / C_stack)) ∧
  (∀ (c_I γ Δt : ℝ) (extForce : ℕ → ℝ) (k : ℕ),
      plannerCostate c_I γ Δt extForce k - individualCostate c_I γ Δt k =
        ∑ j ∈ Finset.range k, (1 - γ * Δt) ^ (k - 1 - j) * (extForce j * Δt) ∧
      (0 ≤ 1 - γ * Δt → 0 ≤ Δt → (∀ j, 0 ≤ extForce j) →
        individualCostate c_I γ Δt k ≤ plannerCostate c_I γ Δt extForce k)) ∧
  (∀ {c_u β m_S m_I ΔJ Δlam : ℝ},
      0 < c_u → 0 ≤ β → 0 ≤ m_I → ΔJ ≤ m_S * Δlam →
      β * m_I * ΔJ / c_u ≤ β * m_S * m_I * Δlam / c_u)

/-- Game-theoretic welfare hierarchy `C_SO ≤ C_Stack ≤ C_Nash` derived from follower BR. -/
abbrev Shadow1 : Prop :=
  ∀ {L F : Type} (G : StackelbergGame L F) {l_so l_st : L} {u_so u_st u_n : F},
    IsSocialOptimum G l_so u_so →
    IsStackelbergOutcome G l_st u_st →
    IsNashOutcome G u_n →
    G.C l_so u_so ≤ G.C l_st u_st ∧ G.C l_st u_st ≤ G.C G.lam₀ u_n

/-- Exact Price of Anarchy factorisation `PoA = PoS · VoR`. -/
abbrev Shadow2 : Prop :=
  ∀ {C_so C_stack C_nash : ℝ},
    C_so ≠ 0 → C_stack ≠ 0 →
    C_nash / C_so = (C_stack / C_so) * (C_nash / C_stack)

/-- Exact discounted sum and nonnegativity of the discrete planner–individual costate gap. -/
abbrev Shadow3 : Prop :=
  ∀ (c_I γ Δt : ℝ) (extForce : ℕ → ℝ) (k : ℕ),
    plannerCostate c_I γ Δt extForce k - individualCostate c_I γ Δt k =
      ∑ j ∈ Finset.range k, (1 - γ * Δt) ^ (k - 1 - j) * (extForce j * Δt) ∧
    (0 ≤ 1 - γ * Δt → 0 ≤ Δt → (∀ j, 0 ≤ extForce j) →
      individualCostate c_I γ Δt k ≤ plannerCostate c_I γ Δt extForce k)

/-- Social distancing exceeds Nash distancing whenever `ΔJ ≤ m_S · Δlam`. -/
abbrev Shadow4 : Prop :=
  ∀ {c_u β m_S m_I ΔJ Δlam : ℝ},
    0 < c_u → 0 ≤ β → 0 ≤ m_I → ΔJ ≤ m_S * Δlam →
    β * m_I * ΔJ / c_u ≤ β * m_S * m_I * Δlam / c_u

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ G _ _ _ _ _ hso hst hn
    exact game_welfare_ordering G hso hst hn
  · intro _ _ _ hso hst
    exact poa_eq_pos_mul_vor hso hst
  · intro c_I γ Δt extForce k
    exact ⟨externality_costate_gap_eq_sum c_I γ Δt extForce k,
           fun hsurv hΔt hext => externality_costate_gap_nonneg hsurv hΔt hext k⟩
  · intro _ _ _ _ _ _ hc hβ hI hgap
    exact so_effort_exceeds_nash_of_externality hc hβ hI hgap

end AlgebraicGamesProofs.Shadows.WelfareAndExternality
