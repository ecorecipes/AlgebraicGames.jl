import AlgebraicGamesProofs.LensCategory
import AlgebraicGamesProofs.MonoidalLens

/-!
# SA-PASS shadow module: Symmetric Monoidal Category of Lenses

Claim `ag.lens-smc`, from `LensCategory.lean` and `MonoidalLens.lean`:
category laws (identity, associativity, pure-lens functoriality), bifunctorial interchange,
unitors and associator isomorphisms, natural braiding symmetry, and Mac Lane coherence
(triangle, pentagon, and hexagon).
-/

set_option autoImplicit false

namespace AlgebraicGamesProofs.Shadows.LensAndMonoidal

open AlgebraicGamesProofs

abbrev Candidate : Prop :=
  (∀ {X S Y R Z Q W P : Type}
      (l₁ : Lens X S Y R) (l₂ : Lens Y R Z Q) (l₃ : Lens Z Q W P),
      Lens.comp (Lens.id X S) l₁ = l₁ ∧
      Lens.comp l₁ (Lens.id Y R) = l₁ ∧
      Lens.comp (Lens.comp l₁ l₂) l₃ = Lens.comp l₁ (Lens.comp l₂ l₃)) ∧
  (∀ {X₁ S₁ Y₁ R₁ Z₁ Q₁ X₂ S₂ Y₂ R₂ Z₂ Q₂ : Type}
      (l₁ : Lens X₁ S₁ Y₁ R₁) (l₂ : Lens Y₁ R₁ Z₁ Q₁)
      (l₃ : Lens X₂ S₂ Y₂ R₂) (l₄ : Lens Y₂ R₂ Z₂ Q₂),
      Lens.par (Lens.comp l₁ l₂) (Lens.comp l₃ l₄) =
        Lens.comp (Lens.par l₁ l₃) (Lens.par l₂ l₄) ∧
      Lens.par (Lens.id X₁ S₁) (Lens.id X₂ S₂) = Lens.id (X₁ × X₂) (S₁ × S₂)) ∧
  (∀ {X₁ S₁ Y₁ R₁ X₂ S₂ Y₂ R₂ X₃ S₃ : Type}
      (l₁ : Lens X₁ S₁ Y₁ R₁) (l₂ : Lens X₂ S₂ Y₂ R₂),
      Lens.comp (Lens.swap X₁ S₁ X₂ S₂) (Lens.swap X₂ S₂ X₁ S₁) = Lens.id (X₁ × X₂) (S₁ × S₂) ∧
      Lens.comp (Lens.par l₁ l₂) (Lens.swap Y₁ R₁ Y₂ R₂) =
        Lens.comp (Lens.swap X₁ S₁ X₂ S₂) (Lens.par l₂ l₁) ∧
      Lens.comp (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃) (Lens.assocInv X₁ S₁ X₂ S₂ X₃ S₃) =
        Lens.id ((X₁ × X₂) × X₃) ((S₁ × S₂) × S₃) ∧
      Lens.comp (Lens.assocInv X₁ S₁ X₂ S₂ X₃ S₃) (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃) =
        Lens.id (X₁ × X₂ × X₃) (S₁ × S₂ × S₃)) ∧
  (∀ (X₁ S₁ X₂ S₂ X₃ S₃ X₄ S₄ : Type),
      Lens.comp (Lens.assoc X₁ S₁ PUnit PUnit X₂ S₂)
        (Lens.par (Lens.id X₁ S₁) (Lens.leftUnitor X₂ S₂)) =
        Lens.par (Lens.rightUnitor X₁ S₁) (Lens.id X₂ S₂) ∧
      Lens.comp
        (Lens.comp
          (Lens.par (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃) (Lens.id X₄ S₄))
          (Lens.assoc X₁ S₁ (X₂ × X₃) (S₂ × S₃) X₄ S₄))
        (Lens.par (Lens.id X₁ S₁) (Lens.assoc X₂ S₂ X₃ S₃ X₄ S₄)) =
        Lens.comp
          (Lens.assoc (X₁ × X₂) (S₁ × S₂) X₃ S₃ X₄ S₄)
          (Lens.assoc X₁ S₁ X₂ S₂ (X₃ × X₄) (S₃ × S₄)) ∧
      Lens.comp (Lens.comp (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃)
        (Lens.swap X₁ S₁ (X₂ × X₃) (S₂ × S₃)))
        (Lens.assoc X₂ S₂ X₃ S₃ X₁ S₁) =
        Lens.comp (Lens.comp (Lens.par (Lens.swap X₁ S₁ X₂ S₂) (Lens.id X₃ S₃))
          (Lens.assoc X₂ S₂ X₁ S₁ X₃ S₃))
          (Lens.par (Lens.id X₂ S₂) (Lens.swap X₁ S₁ X₃ S₃)))

/-- Category laws for sequential lens composition (left/right unit and associativity). -/
abbrev Shadow1 : Prop :=
  ∀ {X S Y R Z Q W P : Type}
    (l₁ : Lens X S Y R) (l₂ : Lens Y R Z Q) (l₃ : Lens Z Q W P),
    Lens.comp (Lens.id X S) l₁ = l₁ ∧
    Lens.comp l₁ (Lens.id Y R) = l₁ ∧
    Lens.comp (Lens.comp l₁ l₂) l₃ = Lens.comp l₁ (Lens.comp l₂ l₃)

/-- Bifunctoriality of parallel lens composition (interchange and identity preservation). -/
abbrev Shadow2 : Prop :=
  ∀ {X₁ S₁ Y₁ R₁ Z₁ Q₁ X₂ S₂ Y₂ R₂ Z₂ Q₂ : Type}
    (l₁ : Lens X₁ S₁ Y₁ R₁) (l₂ : Lens Y₁ R₁ Z₁ Q₁)
    (l₃ : Lens X₂ S₂ Y₂ R₂) (l₄ : Lens Y₂ R₂ Z₂ Q₂),
    Lens.par (Lens.comp l₁ l₂) (Lens.comp l₃ l₄) =
      Lens.comp (Lens.par l₁ l₃) (Lens.par l₂ l₄) ∧
    Lens.par (Lens.id X₁ S₁) (Lens.id X₂ S₂) = Lens.id (X₁ × X₂) (S₁ × S₂)

/-- Symmetry involution, braiding naturality, and associator isomorphism. -/
abbrev Shadow3 : Prop :=
  ∀ {X₁ S₁ Y₁ R₁ X₂ S₂ Y₂ R₂ X₃ S₃ : Type}
    (l₁ : Lens X₁ S₁ Y₁ R₁) (l₂ : Lens X₂ S₂ Y₂ R₂),
    Lens.comp (Lens.swap X₁ S₁ X₂ S₂) (Lens.swap X₂ S₂ X₁ S₁) = Lens.id (X₁ × X₂) (S₁ × S₂) ∧
    Lens.comp (Lens.par l₁ l₂) (Lens.swap Y₁ R₁ Y₂ R₂) =
      Lens.comp (Lens.swap X₁ S₁ X₂ S₂) (Lens.par l₂ l₁) ∧
    Lens.comp (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃) (Lens.assocInv X₁ S₁ X₂ S₂ X₃ S₃) =
      Lens.id ((X₁ × X₂) × X₃) ((S₁ × S₂) × S₃) ∧
    Lens.comp (Lens.assocInv X₁ S₁ X₂ S₂ X₃ S₃) (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃) =
      Lens.id (X₁ × X₂ × X₃) (S₁ × S₂ × S₃)

/-- Mac Lane coherence: triangle, pentagon, and hexagon identities for lenses. -/
abbrev Shadow4 : Prop :=
  ∀ (X₁ S₁ X₂ S₂ X₃ S₃ X₄ S₄ : Type),
    Lens.comp (Lens.assoc X₁ S₁ PUnit PUnit X₂ S₂)
      (Lens.par (Lens.id X₁ S₁) (Lens.leftUnitor X₂ S₂)) =
      Lens.par (Lens.rightUnitor X₁ S₁) (Lens.id X₂ S₂) ∧
    Lens.comp
      (Lens.comp
        (Lens.par (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃) (Lens.id X₄ S₄))
        (Lens.assoc X₁ S₁ (X₂ × X₃) (S₂ × S₃) X₄ S₄))
      (Lens.par (Lens.id X₁ S₁) (Lens.assoc X₂ S₂ X₃ S₃ X₄ S₄)) =
      Lens.comp
        (Lens.assoc (X₁ × X₂) (S₁ × S₂) X₃ S₃ X₄ S₄)
        (Lens.assoc X₁ S₁ X₂ S₂ (X₃ × X₄) (S₃ × S₄)) ∧
    Lens.comp (Lens.comp (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃)
      (Lens.swap X₁ S₁ (X₂ × X₃) (S₂ × S₃)))
      (Lens.assoc X₂ S₂ X₃ S₃ X₁ S₁) =
      Lens.comp (Lens.comp (Lens.par (Lens.swap X₁ S₁ X₂ S₂) (Lens.id X₃ S₃))
        (Lens.assoc X₂ S₂ X₁ S₁ X₃ S₃))
        (Lens.par (Lens.id X₂ S₂) (Lens.swap X₁ S₁ X₃ S₃))

theorem forward1 : Candidate → Shadow1 := fun hc => hc.1
theorem forward2 : Candidate → Shadow2 := fun hc => hc.2.1
theorem forward3 : Candidate → Shadow3 := fun hc => hc.2.2.1
theorem forward4 : Candidate → Shadow4 := fun hc => hc.2.2.2

theorem backward : Shadow1 → Shadow2 → Shadow3 → Shadow4 → Candidate :=
  fun s1 s2 s3 s4 => ⟨s1, s2, s3, s4⟩

theorem anchor : Candidate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ l₁ l₂ l₃
    exact ⟨Lens.id_comp l₁, Lens.comp_id l₁, Lens.comp_assoc l₁ l₂ l₃⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ l₁ l₂ l₃ l₄
    exact ⟨Lens.interchange l₁ l₂ l₃ l₄, Lens.par_id⟩
  · intro X₁ S₁ _ _ X₂ S₂ _ _ X₃ S₃ l₁ l₂
    exact ⟨Lens.swap_swap, Lens.swap_natural l₁ l₂,
           Lens.assoc_iso X₁ S₁ X₂ S₂ X₃ S₃, Lens.assocInv_iso X₁ S₁ X₂ S₂ X₃ S₃⟩
  · intro X₁ S₁ X₂ S₂ X₃ S₃ X₄ S₄
    exact ⟨Lens.triangle X₁ S₁ X₂ S₂,
           Lens.pentagon X₁ S₁ X₂ S₂ X₃ S₃ X₄ S₄,
           Lens.hexagon X₁ S₁ X₂ S₂ X₃ S₃⟩

end AlgebraicGamesProofs.Shadows.LensAndMonoidal
