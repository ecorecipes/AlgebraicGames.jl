import AlgebraicGamesProofs.Stratification
import AlgebraicGamesProofs.Rewiring

/-!
# SA-PASS shadow module: Typed-Pullback Stratification & State-Labelled Net Rewiring

Claim `ag.strat-rewire`, from `Stratification.lean` and `Rewiring.lean`:
pullback universal property and identity-leg equivalence, stratified conservation,
state-labelled Petri transition relabelling preserving balance and zero total
stoichiometric flow, and mass conservation of the `sir_to_seir` refinement.
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs.Shadows.StratificationAndRewiring

open Finset AlgebraicGamesProofs

abbrev Candidate : Prop :=
  (∀ {A B T C : Type} (f : A → T) (g : B → T) (m₁ m₂ : C → Pullback f g),
      (∀ x : Pullback f g, f (Pullback.fst x) = g (Pullback.snd x)) ∧
      ((∀ c, Pullback.fst (m₁ c) = Pullback.fst (m₂ c)) →
       (∀ c, Pullback.snd (m₁ c) = Pullback.snd (m₂ c)) →
       ∀ c, m₁ c = m₂ c) ∧
      Nonempty (Pullback (_root_.id : T → T) g ≃ B)) ∧
  (∀ {S T : Type} [Fintype T] [DecidableEq T]
      (σ : S → T) (net : List (Rewiring.PetriTrans S)) (rate : Rewiring.PetriTrans T → ℝ),
      (∀ t ∈ net, t.balanced) →
      (∀ t' ∈ Rewiring.relabelNet σ net, t'.balanced) ∧
      ((Rewiring.relabelNet σ net).map
        (fun t' => rate t' * ∑ s : T, Rewiring.stoichNetFlow t' s)).sum = 0) ∧
  ((∀ t ∈ Rewiring.sirNet, t.balanced) ∧ (∀ t ∈ Rewiring.seirNet, t.balanced))

/-- Pullback square commutativity, uniqueness of mediating maps, and identity-leg iso. -/
abbrev Shadow1 : Prop :=
  ∀ {A B T C : Type} (f : A → T) (g : B → T) (m₁ m₂ : C → Pullback f g),
    (∀ x : Pullback f g, f (Pullback.fst x) = g (Pullback.snd x)) ∧
    ((∀ c, Pullback.fst (m₁ c) = Pullback.fst (m₂ c)) →
     (∀ c, Pullback.snd (m₁ c) = Pullback.snd (m₂ c)) →
     ∀ c, m₁ c = m₂ c) ∧
    Nonempty (Pullback (_root_.id : T → T) g ≃ B)

/-- Relabelling a balanced Petri net preserves balance and yields zero total stoichiometric drift. -/
abbrev Shadow2 : Prop :=
  ∀ {S T : Type} [Fintype T] [DecidableEq T]
    (σ : S → T) (net : List (Rewiring.PetriTrans S)) (rate : Rewiring.PetriTrans T → ℝ),
    (∀ t ∈ net, t.balanced) →
    (∀ t' ∈ Rewiring.relabelNet σ net, t'.balanced) ∧
    ((Rewiring.relabelNet σ net).map
      (fun t' => rate t' * ∑ s : T, Rewiring.stoichNetFlow t' s)).sum = 0

/-- Both concrete mass-action SIR and refined SEIR Petri nets conserve mass. -/
abbrev Shadow3 : Prop :=
  (∀ t ∈ Rewiring.sirNet, t.balanced) ∧ (∀ t ∈ Rewiring.seirNet, t.balanced)

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Candidate :=
  fun s1 s2 s3 => ⟨s1, s2, s3⟩

theorem anchor : Candidate := by
  refine ⟨?_, ?_, ⟨Rewiring.sirNet_balanced, Rewiring.seirNet_balanced⟩⟩
  · intro _ _ _ _ f g m₁ m₂
    exact ⟨Pullback.comm f g, fun hf hs => Pullback.hom_ext f g m₁ m₂ hf hs,
           ⟨Pullback.unitId g⟩⟩
  · intro _ _ _ _ σ net rate hbal
    have hrel := Rewiring.relabelNet_preserves_balanced σ net hbal
    exact ⟨hrel, Rewiring.net_total_drift_zero (Rewiring.relabelNet σ net) rate hrel⟩

end AlgebraicGamesProofs.Shadows.StratificationAndRewiring
