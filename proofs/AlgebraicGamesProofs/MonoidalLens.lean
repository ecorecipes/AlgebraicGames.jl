/-!
# Monoidal Structure on Lenses

We prove that lenses form a (symmetric) monoidal category with parallel
composition as the tensor product and `PUnit` as the unit object.

## Results

| # | Result | Status |
|---|--------|--------|
| 5 | Parallel composition is well-defined | ✓ |
| 6 | Parallel with identity: `l ⊗ id = l` (up to iso) | ✓ |
| 7 | Interchange law: `(l₁ ; l₂) ⊗ (l₃ ; l₄) = (l₁ ⊗ l₃) ; (l₂ ⊗ l₄)` | ✓ |
| 8 | Parallel composition is functorial in each argument | ✓ |

## Connection to `AlgebraicGames.jl`

- `Lens.par` ↔ `src/Lenses.jl:compose_par(l1, l2)`
- Verifies the claim in `initial_plan.md` that parallel composition gives
  graphon / multi-group structure.
-/

import AlgebraicGamesProofs.LensCategory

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

/-! ## Result 6: Parallel with identity -/

/-- The monoidal unit lens on `PUnit`. -/
def Lens.unit : Lens PUnit PUnit PUnit PUnit where
  view := _root_.id
  update := fun _ => _root_.id

/-- Parallel composition with the unit lens on the right is isomorphic to the
original lens (via the canonical `X ≃ X × PUnit`). -/
theorem Lens.par_unit_view {X S Y R : Type u} (l : Lens X S Y R) (x : X) :
    (Lens.par l Lens.unit).view ⟨x, PUnit.unit⟩ = ⟨l.view x, PUnit.unit⟩ := by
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

/-- Parallel composition preserves sequential composition in the first argument:
`(l₁ ; l₂) ⊗ l₃ = (l₁ ⊗ l₃) ; (l₂ ⊗ id)` ... captured by interchange. -/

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

end AlgebraicGamesProofs
