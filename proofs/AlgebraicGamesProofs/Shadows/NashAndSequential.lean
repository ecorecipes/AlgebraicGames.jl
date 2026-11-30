import AlgebraicGamesProofs.NashEquilibrium
import AlgebraicGamesProofs.DiscreteTimeOpenGames

/-!
# SA-PASS shadow module: Nash Equilibria, Dominance Uniqueness & Discrete-Time Open Games

Claim `ag.nash-spe`, from `NashEquilibrium.lean` and `DiscreteTimeOpenGames.lean`:
classic 2-player equilibria (PD and Coordination), uniqueness of strict dominant-strategy
equilibria, and Bellman greedy equivalence for discrete-time open-game stages.
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs.Shadows.NashAndSequential

open AlgebraicGamesProofs

abbrev Candidate : Prop :=
  (IsNashEquilibrium prisonersDilemma .D .D ∧
   ¬ IsNashEquilibrium prisonersDilemma .C .C ∧
   IsNashEquilibrium coordinationGame .A .A ∧
   IsNashEquilibrium coordinationGame .B .B ∧
   ¬ IsNashEquilibrium coordinationGame .A .B) ∧
  (∀ {A₁ A₂ : Type} (G : TwoPlayerGame A₁ A₂) (a₁ : A₁) (a₂ : A₂),
      IsStrictDominantStrategy₁ G a₁ → IsStrictDominantStrategy₂ G a₂ →
      IsNashEquilibrium G a₁ a₂ ∧
      (∀ b₁ b₂, IsNashEquilibrium G b₁ b₂ → b₁ = a₁ ∧ b₂ = a₂)) ∧
  (∀ {State Action Value : Type} [Preorder Value]
      (stage : DeterministicStage State Action Value)
      (policy : State → Action) (k : State → Value),
      (stageOpenGame stage).isEquilibrium policy k ↔
        ∀ s alt, stage.stepValue k s alt ≤ stage.stepValue k s (policy s))

/-- Benchmark 2-player equilibria: PD `(D, D)` vs `(C, C)`, Coordination `(A, A)`, `(B, B)` vs `(A, B)`. -/
abbrev Shadow1 : Prop :=
  IsNashEquilibrium prisonersDilemma .D .D ∧
  ¬ IsNashEquilibrium prisonersDilemma .C .C ∧
  IsNashEquilibrium coordinationGame .A .A ∧
  IsNashEquilibrium coordinationGame .B .B ∧
  ¬ IsNashEquilibrium coordinationGame .A .B

/-- Strict dominant strategies for both players determine a unique Nash equilibrium. -/
abbrev Shadow2 : Prop :=
  ∀ {A₁ A₂ : Type} (G : TwoPlayerGame A₁ A₂) (a₁ : A₁) (a₂ : A₂),
    IsStrictDominantStrategy₁ G a₁ → IsStrictDominantStrategy₂ G a₂ →
    IsNashEquilibrium G a₁ a₂ ∧
    (∀ b₁ b₂, IsNashEquilibrium G b₁ b₂ → b₁ = a₁ ∧ b₂ = a₂)

/-- Open-game equilibrium of a deterministic stage is equivalent to pointwise Bellman optimality. -/
abbrev Shadow3 : Prop :=
  ∀ {State Action Value : Type} [Preorder Value]
    (stage : DeterministicStage State Action Value)
    (policy : State → Action) (k : State → Value),
    (stageOpenGame stage).isEquilibrium policy k ↔
      ∀ s alt, stage.stepValue k s alt ≤ stage.stepValue k s (policy s)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate :=
  fun s1 s2 s3 => ⟨s1, s2, s3⟩

theorem anchor : Candidate := by
  refine ⟨⟨pd_DD_is_NE, pd_CC_not_NE, coord_AA_is_NE, coord_BB_is_NE, coord_AB_not_NE⟩, ?_, ?_⟩
  · intro _ _ G a₁ a₂ h₁ h₂
    exact dominant_dominant_unique_ne G a₁ a₂ h₁ h₂
  · intro _ _ _ _ stage policy k
    exact (stageOpenGame_equilibrium_iff stage policy k).trans
      (stage.policyBestResponse_iff policy k)

end AlgebraicGamesProofs.Shadows.NashAndSequential
