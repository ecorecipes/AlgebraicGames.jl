import AlgebraicGamesProofs.OpenGameCospan
import AlgebraicGamesProofs.MixedGames

/-!
# SA-PASS shadow module: Pushout Open Game Cospans & Decorated Open Morphisms

Claim `ag.cospan-mixed`, from `OpenGameCospan.lean` and `MixedGames.lean`:
pushout commutativity & uniqueness, compositional mass conservation and zero total drift,
decorated open-morphism horizontal semantics functoriality & unit/associativity state
equivalences, and double-category interchange.
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs.Shadows.OpenCospanAndMixed

open AlgebraicGamesProofs

abbrev Candidate : Prop :=
  (∀ {I A B C : Type} (f : I → A) (g : I → B) (m₁ m₂ : Pushout f g → C),
      (∀ i, Pushout.inl f g (f i) = Pushout.inr f g (g i)) ∧
      ((∀ a, m₁ (Pushout.inl f g a) = m₂ (Pushout.inl f g a)) →
       (∀ b, m₁ (Pushout.inr f g b) = m₂ (Pushout.inr f g b)) →
       ∀ x, m₁ x = m₂ x)) ∧
  (∀ (l₁ l₂ : List Trans) (rate : Trans → ℝ),
      (∀ t ∈ l₁, t.conserves) → (∀ t ∈ l₂, t.conserves) →
      (∀ t ∈ l₁ ++ l₂, t.conserves) ∧
      ((l₁ ++ l₂).map (fun t => rate t * ((t.nOut : ℝ) - t.nIn))).sum = 0) ∧
  (∀ {Lf Lb Mf Mb Nf Nb Rf Rb : Type}
      (g : DecoratedOpenMorphism Lf Lb Mf Mb)
      (h : DecoratedOpenMorphism Mf Mb Nf Nb)
      (k : DecoratedOpenMorphism Nf Nb Rf Rb),
      (DecoratedOpenMorphism.hcomp g h).sem = Lens.comp g.sem h.sem ∧
      (g.conserves → h.conserves → (DecoratedOpenMorphism.hcomp g h).conserves) ∧
      Nonempty ((DecoratedOpenMorphism.hcomp (DecoratedOpenMorphism.hcomp g h) k).State ≃
        (DecoratedOpenMorphism.hcomp g (DecoratedOpenMorphism.hcomp h k)).State)) ∧
  (∀ {Lf Lb Mf Mb Rf Rb Lf' Lb' Mf' Mb' Rf' Rb' : Type}
      (g₁ : DecoratedOpenMorphism Lf Lb Mf Mb) (g₂ : DecoratedOpenMorphism Mf Mb Rf Rb)
      (h₁ : DecoratedOpenMorphism Lf' Lb' Mf' Mb') (h₂ : DecoratedOpenMorphism Mf' Mb' Rf' Rb'),
      (DecoratedOpenMorphism.tensor
        (DecoratedOpenMorphism.hcomp g₁ g₂)
        (DecoratedOpenMorphism.hcomp h₁ h₂)).sem =
      (DecoratedOpenMorphism.hcomp
        (DecoratedOpenMorphism.tensor g₁ h₁)
        (DecoratedOpenMorphism.tensor g₂ h₂)).sem)

/-- Pushout square commutativity and uniqueness of mediating maps. -/
abbrev Shadow1 : Prop :=
  ∀ {I A B C : Type} (f : I → A) (g : I → B) (m₁ m₂ : Pushout f g → C),
    (∀ i, Pushout.inl f g (f i) = Pushout.inr f g (g i)) ∧
    ((∀ a, m₁ (Pushout.inl f g a) = m₂ (Pushout.inl f g a)) →
     (∀ b, m₁ (Pushout.inr f g b) = m₂ (Pushout.inr f g b)) →
     ∀ x, m₁ x = m₂ x)

/-- Mass conservation composes across glued cospans and yields zero net stoichiometric change. -/
abbrev Shadow2 : Prop :=
  ∀ (l₁ l₂ : List Trans) (rate : Trans → ℝ),
    (∀ t ∈ l₁, t.conserves) → (∀ t ∈ l₂, t.conserves) →
    (∀ t ∈ l₁ ++ l₂, t.conserves) ∧
    ((l₁ ++ l₂).map (fun t => rate t * ((t.nOut : ℝ) - t.nIn))).sum = 0

/-- Decorated open morphisms: semantics functoriality, conservation, and pushout associativity iso. -/
abbrev Shadow3 : Prop :=
  ∀ {Lf Lb Mf Mb Nf Nb Rf Rb : Type}
    (g : DecoratedOpenMorphism Lf Lb Mf Mb)
    (h : DecoratedOpenMorphism Mf Mb Nf Nb)
    (k : DecoratedOpenMorphism Nf Nb Rf Rb),
    (DecoratedOpenMorphism.hcomp g h).sem = Lens.comp g.sem h.sem ∧
    (g.conserves → h.conserves → (DecoratedOpenMorphism.hcomp g h).conserves) ∧
    Nonempty ((DecoratedOpenMorphism.hcomp (DecoratedOpenMorphism.hcomp g h) k).State ≃
      (DecoratedOpenMorphism.hcomp g (DecoratedOpenMorphism.hcomp h k)).State)

/-- Double-category interchange law on executable lens semantics of decorated morphisms. -/
abbrev Shadow4 : Prop :=
  ∀ {Lf Lb Mf Mb Rf Rb Lf' Lb' Mf' Mb' Rf' Rb' : Type}
    (g₁ : DecoratedOpenMorphism Lf Lb Mf Mb) (g₂ : DecoratedOpenMorphism Mf Mb Rf Rb)
    (h₁ : DecoratedOpenMorphism Lf' Lb' Mf' Mb') (h₂ : DecoratedOpenMorphism Mf' Mb' Rf' Rb'),
    (DecoratedOpenMorphism.tensor
      (DecoratedOpenMorphism.hcomp g₁ g₂)
      (DecoratedOpenMorphism.hcomp h₁ h₂)).sem =
    (DecoratedOpenMorphism.hcomp
      (DecoratedOpenMorphism.tensor g₁ h₁)
      (DecoratedOpenMorphism.tensor g₂ h₂)).sem

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ f g m₁ m₂
    exact ⟨Pushout.comm f g, fun hl hr => Pushout.hom_ext f g m₁ m₂ hl hr⟩
  · intro l₁ l₂ rate h₁ h₂
    have hcomp := conservation_compose l₁ l₂ h₁ h₂
    exact ⟨hcomp, total_change_zero (l₁ ++ l₂) rate hcomp⟩
  · intro _ _ _ _ _ _ _ _ g h k
    exact ⟨decorated_semantics_hcomp g h,
           fun hg hh => decorated_hcomp_conserves g h hg hh,
           ⟨decorated_hcomp_assoc_state_iso g h k⟩⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ g₁ g₂ h₁ h₂
    exact decorated_interchange_sem g₁ g₂ h₁ h₂

end AlgebraicGamesProofs.Shadows.OpenCospanAndMixed
