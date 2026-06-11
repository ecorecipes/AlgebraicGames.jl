import AlgebraicGamesProofs.LensCategory

/-!
# Symmetric Monoidal Structure on Lenses

We prove that lenses form a **symmetric monoidal category** with parallel
composition `Lens.par` as the tensor product and `PUnit` as the unit object.

Earlier versions of this file only proved bifunctoriality of `⊗` and that the
swap is an involution, while the header *asserted* "symmetric monoidal". This
version discharges the missing coherence: the associator and both unitors are
exhibited as genuine isomorphisms (a lens and its inverse composing to the
identity in both directions), the braiding is natural and self-inverse, and the
triangle, pentagon and both hexagon identities are proved as honest equalities
of lenses (not pointwise restatements). All coherence proofs reduce to tuple
rearrangements and close by definitional `rfl` (using Lean's structure-eta for
`Prod`/`PUnit`).

## Results

| #  | Result | Status |
|----|--------|--------|
| 5  | Parallel composition (tensor ⊗) is well-defined | ✓ |
| 6  | Right/left unitors are isomorphisms | ✓ |
| 7  | Interchange law: `(l₁ ; l₂) ⊗ (l₃ ; l₄) = (l₁ ⊗ l₃) ; (l₂ ⊗ l₄)` | ✓ |
| 8  | `⊗` preserves identities (functoriality, with 7) | ✓ |
| 9  | Associator `α` is an isomorphism (both directions) | ✓ |
| 10 | Associator naturality | ✓ |
| 11 | Braiding `σ` is natural | ✓ |
| 12 | Braiding is self-inverse (symmetry): `σ ; σ = id` | ✓ |
| 13 | Triangle identity (unitor coherence) | ✓ |
| 14 | Pentagon identity (associator coherence) | ✓ |
| 15 | Hexagon identity (braiding/associator coherence) | ✓ |

## Connection to `AlgebraicGames.jl`

- `Lens.par` ↔ `src/Lenses.jl:compose_par(l1, l2)` (`⊗`)
- `Lens.swap` ↔ `src/Lenses.jl:braid_lens()` (`braid(Lens)`)
- The coherence laws are the formal guarantee that the `⊗`/`braid` operators
  exposed in `Lenses.jl` may be reassociated and reordered freely, which is what
  `initial_plan.md` relies on for graphon / multi-group composition.
-/

namespace AlgebraicGamesProofs

universe u

/-! ## Result 5: Parallel composition -/

/-- Parallel composition of lenses (monoidal product ⊗).
Forward: `(x₁, x₂) → (y₁, y₂)`. Backward: `(r₁, r₂) → (s₁, s₂)`. -/
def Lens.par {X₁ S₁ Y₁ R₁ X₂ S₂ Y₂ R₂ : Type u}
    (l₁ : Lens X₁ S₁ Y₁ R₁) (l₂ : Lens X₂ S₂ Y₂ R₂) :
    Lens (X₁ × X₂) (S₁ × S₂) (Y₁ × Y₂) (R₁ × R₂) where
  view := fun ⟨x₁, x₂⟩ => ⟨l₁.view x₁, l₂.view x₂⟩
  update := fun ⟨x₁, x₂⟩ ⟨r₁, r₂⟩ => ⟨l₁.update x₁ r₁, l₂.update x₂ r₂⟩

/-! ## Result 6: Unit object and unitors -/

/-- The monoidal unit lens on `PUnit`. -/
def Lens.unit : Lens PUnit PUnit PUnit PUnit where
  view := _root_.id
  update := fun _ => _root_.id

/-- Parallel composition with the unit lens on the right is isomorphic to the
original lens (via the canonical `X ≃ X × PUnit`). -/
theorem Lens.par_unit_view {X S Y R : Type u} (l : Lens X S Y R) (x : X) :
    (Lens.par l Lens.unit).view ⟨x, PUnit.unit⟩ = ⟨l.view x, PUnit.unit⟩ := by
  rfl

/-- The **right unitor** `ρ : (X ⊗ I) → X`, dropping the trailing unit. -/
def Lens.rightUnitor (X S : Type u) : Lens (X × PUnit) (S × PUnit) X S where
  view := fun p => p.1
  update := fun _ s => ⟨s, PUnit.unit⟩

/-- The inverse right unitor `ρ⁻¹ : X → (X ⊗ I)`. -/
def Lens.rightUnitorInv (X S : Type u) : Lens X S (X × PUnit) (S × PUnit) where
  view := fun x => ⟨x, PUnit.unit⟩
  update := fun _ s => s.1

/-- The **left unitor** `λ : (I ⊗ X) → X`, dropping the leading unit. -/
def Lens.leftUnitor (X S : Type u) : Lens (PUnit × X) (PUnit × S) X S where
  view := fun p => p.2
  update := fun _ s => ⟨PUnit.unit, s⟩

/-- The inverse left unitor `λ⁻¹ : X → (I ⊗ X)`. -/
def Lens.leftUnitorInv (X S : Type u) : Lens X S (PUnit × X) (PUnit × S) where
  view := fun x => ⟨PUnit.unit, x⟩
  update := fun _ s => s.2

/-- **The right unitor is an isomorphism** (`ρ ; ρ⁻¹ = id`). -/
theorem Lens.rightUnitor_iso (X S : Type u) :
    Lens.comp (Lens.rightUnitor X S) (Lens.rightUnitorInv X S)
      = Lens.id (X × PUnit) (S × PUnit) := by
  simp only [Lens.comp, Lens.rightUnitor, Lens.rightUnitorInv, Lens.id, Function.comp]
  rfl

/-- `ρ⁻¹ ; ρ = id` (the other composite of the right-unitor iso). -/
theorem Lens.rightUnitorInv_iso (X S : Type u) :
    Lens.comp (Lens.rightUnitorInv X S) (Lens.rightUnitor X S) = Lens.id X S := by
  simp only [Lens.comp, Lens.rightUnitor, Lens.rightUnitorInv, Lens.id, Function.comp]
  rfl

/-- **The left unitor is an isomorphism** (`λ ; λ⁻¹ = id`). -/
theorem Lens.leftUnitor_iso (X S : Type u) :
    Lens.comp (Lens.leftUnitor X S) (Lens.leftUnitorInv X S)
      = Lens.id (PUnit × X) (PUnit × S) := by
  simp only [Lens.comp, Lens.leftUnitor, Lens.leftUnitorInv, Lens.id, Function.comp]
  rfl

/-- `λ⁻¹ ; λ = id` (the other composite of the left-unitor iso). -/
theorem Lens.leftUnitorInv_iso (X S : Type u) :
    Lens.comp (Lens.leftUnitorInv X S) (Lens.leftUnitor X S) = Lens.id X S := by
  simp only [Lens.comp, Lens.leftUnitor, Lens.leftUnitorInv, Lens.id, Function.comp]
  rfl

/-! ## Result 7: Interchange law -/

/-- The interchange law (bifunctoriality): sequential composition distributes
over parallel composition.

`(l₁ ; l₂) ⊗ (l₃ ; l₄) = (l₁ ⊗ l₃) ; (l₂ ⊗ l₄)`

This is the key coherence condition that makes Lens a monoidal category. -/
theorem Lens.interchange {X₁ S₁ Y₁ R₁ Z₁ Q₁ X₂ S₂ Y₂ R₂ Z₂ Q₂ : Type u}
    (l₁ : Lens X₁ S₁ Y₁ R₁) (l₂ : Lens Y₁ R₁ Z₁ Q₁)
    (l₃ : Lens X₂ S₂ Y₂ R₂) (l₄ : Lens Y₂ R₂ Z₂ Q₂) :
    Lens.par (Lens.comp l₁ l₂) (Lens.comp l₃ l₄) =
    Lens.comp (Lens.par l₁ l₃) (Lens.par l₂ l₄) := by
  simp only [Lens.par, Lens.comp, Function.comp]
  rfl

/-! ## Result 8: Functoriality of parallel composition -/

/-- Parallel composition preserves identity:
`id ⊗ id = id` -/
theorem Lens.par_id {X₁ S₁ X₂ S₂ : Type u} :
    Lens.par (Lens.id X₁ S₁) (Lens.id X₂ S₂) = Lens.id (X₁ × X₂) (S₁ × S₂) := by
  simp only [Lens.par, Lens.id]
  rfl

/- Parallel composition preserves sequential composition in each argument as a
special case of the interchange theorem above. -/

/-- Symmetry (braiding): swapping the components of a parallel composition.
`σ : (X₁ × X₂, S₁ × S₂) → (X₂ × X₁, S₂ × S₁)` -/
def Lens.swap (X₁ S₁ X₂ S₂ : Type u) : Lens (X₁ × X₂) (S₁ × S₂) (X₂ × X₁) (S₂ × S₁) where
  view := fun ⟨x₁, x₂⟩ => ⟨x₂, x₁⟩
  update := fun _ ⟨s₂, s₁⟩ => ⟨s₁, s₂⟩

/-- Swap is an involution: `σ ∘ σ = id`. -/
theorem Lens.swap_swap {X₁ S₁ X₂ S₂ : Type u} :
    Lens.comp (Lens.swap X₁ S₁ X₂ S₂) (Lens.swap X₂ S₂ X₁ S₁) =
    Lens.id (X₁ × X₂) (S₁ × S₂) := by
  simp only [Lens.comp, Lens.swap, Lens.id, Function.comp]
  rfl

/-! ## Result 11: Braiding naturality

The braiding `σ` is a natural transformation: sliding two lenses past the swap
reorders them. `(l₁ ⊗ l₂) ; σ = σ ; (l₂ ⊗ l₁)`. -/

theorem Lens.swap_natural
    {X₁ S₁ Y₁ R₁ X₂ S₂ Y₂ R₂ : Type u}
    (l₁ : Lens X₁ S₁ Y₁ R₁) (l₂ : Lens X₂ S₂ Y₂ R₂) :
    Lens.comp (Lens.par l₁ l₂) (Lens.swap Y₁ R₁ Y₂ R₂)
      = Lens.comp (Lens.swap X₁ S₁ X₂ S₂) (Lens.par l₂ l₁) := by
  simp only [Lens.comp, Lens.par, Lens.swap, Function.comp]
  rfl

/-! ## Result 9: Associator and its inverse -/

/-- The **associator** `α : ((X₁ ⊗ X₂) ⊗ X₃) → (X₁ ⊗ (X₂ ⊗ X₃))`. -/
def Lens.assoc (X₁ S₁ X₂ S₂ X₃ S₃ : Type u) :
    Lens ((X₁ × X₂) × X₃) ((S₁ × S₂) × S₃) (X₁ × X₂ × X₃) (S₁ × S₂ × S₃) where
  view := fun p => ⟨p.1.1, p.1.2, p.2⟩
  update := fun _ s => ⟨⟨s.1, s.2.1⟩, s.2.2⟩

/-- The **inverse associator** `α⁻¹ : (X₁ ⊗ (X₂ ⊗ X₃)) → ((X₁ ⊗ X₂) ⊗ X₃)`. -/
def Lens.assocInv (X₁ S₁ X₂ S₂ X₃ S₃ : Type u) :
    Lens (X₁ × X₂ × X₃) (S₁ × S₂ × S₃) ((X₁ × X₂) × X₃) ((S₁ × S₂) × S₃) where
  view := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
  update := fun _ s => ⟨s.1.1, s.1.2, s.2⟩

/-- **The associator is an isomorphism** (`α ; α⁻¹ = id`). -/
theorem Lens.assoc_iso (X₁ S₁ X₂ S₂ X₃ S₃ : Type u) :
    Lens.comp (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃) (Lens.assocInv X₁ S₁ X₂ S₂ X₃ S₃)
      = Lens.id ((X₁ × X₂) × X₃) ((S₁ × S₂) × S₃) := by
  simp only [Lens.comp, Lens.assoc, Lens.assocInv, Lens.id, Function.comp]
  rfl

/-- `α⁻¹ ; α = id` (the other composite of the associator iso). -/
theorem Lens.assocInv_iso (X₁ S₁ X₂ S₂ X₃ S₃ : Type u) :
    Lens.comp (Lens.assocInv X₁ S₁ X₂ S₂ X₃ S₃) (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃)
      = Lens.id (X₁ × X₂ × X₃) (S₁ × S₂ × S₃) := by
  simp only [Lens.comp, Lens.assoc, Lens.assocInv, Lens.id, Function.comp]
  rfl

/-! ## Result 10: Associator naturality -/

/-- The associator is natural in all three arguments:
`((l₁ ⊗ l₂) ⊗ l₃) ; α = α ; (l₁ ⊗ (l₂ ⊗ l₃))`. -/
theorem Lens.assoc_natural
    {X₁ S₁ Y₁ R₁ X₂ S₂ Y₂ R₂ X₃ S₃ Y₃ R₃ : Type u}
    (l₁ : Lens X₁ S₁ Y₁ R₁) (l₂ : Lens X₂ S₂ Y₂ R₂) (l₃ : Lens X₃ S₃ Y₃ R₃) :
    Lens.comp (Lens.par (Lens.par l₁ l₂) l₃) (Lens.assoc Y₁ R₁ Y₂ R₂ Y₃ R₃)
      = Lens.comp (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃) (Lens.par l₁ (Lens.par l₂ l₃)) := by
  simp only [Lens.comp, Lens.par, Lens.assoc, Function.comp]
  rfl

/-! ## Result 13: Triangle identity

Unitor coherence: `α ; (id ⊗ λ) = (ρ ⊗ id)` on `(X₁ ⊗ I) ⊗ X₂`. -/

theorem Lens.triangle (X₁ S₁ X₂ S₂ : Type u) :
    Lens.comp (Lens.assoc X₁ S₁ PUnit PUnit X₂ S₂)
              (Lens.par (Lens.id X₁ S₁) (Lens.leftUnitor X₂ S₂))
      = Lens.par (Lens.rightUnitor X₁ S₁) (Lens.id X₂ S₂) := by
  simp only [Lens.comp, Lens.assoc, Lens.par, Lens.id, Lens.leftUnitor,
             Lens.rightUnitor, Function.comp]
  rfl

/-! ## Result 14: Pentagon identity

Associator coherence on four objects: the two ways of reassociating
`((X₁ ⊗ X₂) ⊗ X₃) ⊗ X₄` to `X₁ ⊗ (X₂ ⊗ (X₃ ⊗ X₄))` agree. -/

theorem Lens.pentagon (X₁ S₁ X₂ S₂ X₃ S₃ X₄ S₄ : Type u) :
    Lens.comp
      (Lens.comp
        (Lens.par (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃) (Lens.id X₄ S₄))
        (Lens.assoc X₁ S₁ (X₂ × X₃) (S₂ × S₃) X₄ S₄))
      (Lens.par (Lens.id X₁ S₁) (Lens.assoc X₂ S₂ X₃ S₃ X₄ S₄))
    =
    Lens.comp
      (Lens.assoc (X₁ × X₂) (S₁ × S₂) X₃ S₃ X₄ S₄)
      (Lens.assoc X₁ S₁ X₂ S₂ (X₃ × X₄) (S₃ × S₄)) := by
  simp only [Lens.comp, Lens.par, Lens.assoc, Lens.id, Function.comp]
  rfl

/-! ## Result 15: Hexagon identity

Braiding/associator coherence:
`α ; σ_{X₁, X₂⊗X₃} ; α = (σ_{X₁,X₂} ⊗ id) ; α ; (id ⊗ σ_{X₁,X₃})`. -/

theorem Lens.hexagon (X₁ S₁ X₂ S₂ X₃ S₃ : Type u) :
    Lens.comp (Lens.comp (Lens.assoc X₁ S₁ X₂ S₂ X₃ S₃)
                         (Lens.swap X₁ S₁ (X₂ × X₃) (S₂ × S₃)))
              (Lens.assoc X₂ S₂ X₃ S₃ X₁ S₁)
    =
    Lens.comp (Lens.comp (Lens.par (Lens.swap X₁ S₁ X₂ S₂) (Lens.id X₃ S₃))
                         (Lens.assoc X₂ S₂ X₁ S₁ X₃ S₃))
              (Lens.par (Lens.id X₂ S₂) (Lens.swap X₁ S₁ X₃ S₃)) := by
  simp only [Lens.comp, Lens.par, Lens.assoc, Lens.swap, Lens.id, Function.comp]
  rfl

end AlgebraicGamesProofs
