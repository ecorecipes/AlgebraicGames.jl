/-!
# Lenses Form a Category

We prove that lenses — the bidirectional transformations underlying open games —
form a category with sequential composition and identity.

## Definitions

A **Lens** `(X, S) → (Y, R)` consists of:
- `view : X → Y` (forward / covariant)
- `update : X → R → S` (backward / contravariant, depends on forward input)

## Results

| # | Result | Status |
|---|--------|--------|
| 1 | `Lens.comp` is well-defined | ✓ |
| 2 | Left identity: `id ∘ l = l` | ✓ |
| 3 | Right identity: `l ∘ id = l` | ✓ |
| 4 | Associativity: `(l₃ ∘ l₂) ∘ l₁ = l₃ ∘ (l₂ ∘ l₁)` | ✓ |

## Connection to `AlgebraicGames.jl`

- `Lens` ↔ `src/Lenses.jl:Lens`
- `Lens.id` ↔ `src/Lenses.jl:identity_lens()`
- `Lens.comp` ↔ `src/Lenses.jl:compose_seq(l1, l2)`
- Results 2–4 verify the implicit claim in `Lenses.jl` line 25 that lenses
  have "categorical structure" with "identity" and "sequential composition".
-/

namespace AlgebraicGamesProofs

universe u

/-! ## Definition: Lens -/

/-- A lens from `(X, S)` to `(Y, R)`: forward map `view` and backward map `update`.
The backward map depends on the forward input (the "residual"). -/
structure Lens (X : Type u) (S : Type u) (Y : Type u) (R : Type u) where
  view : X → Y
  update : X → R → S

/-! ## Result 1: Identity lens -/

/-- The identity lens: passes input through unchanged in both directions. -/
def Lens.id (X S : Type u) : Lens X S X S where
  view := _root_.id
  update := fun _ => _root_.id

/-! ## Result 2: Sequential composition -/

/-- Sequential composition of lenses. Forward: `x →[l₁]→ y →[l₂]→ z`.
Backward: `s ←[l₁]← r ←[l₂]← q`. The backward of `l₁` receives the result of
running `l₂`'s backward on `q`, with the residual from `l₁`'s forward pass. -/
def Lens.comp {X S Y R Z Q : Type u}
    (l₁ : Lens X S Y R) (l₂ : Lens Y R Z Q) : Lens X S Z Q where
  view := l₂.view ∘ l₁.view
  update := fun x q => l₁.update x (l₂.update (l₁.view x) q)

/-! ## Result 3: Left identity law -/

/-- Left identity: composing the identity lens on the left is a no-op.
    `id ∘ l = l` -/
@[simp]
theorem Lens.id_comp {X S Y R : Type u} (l : Lens X S Y R) :
    Lens.comp (Lens.id X S) l = l := by
  simp only [Lens.comp, Lens.id, Function.comp_id]
  rfl

/-! ## Result 4: Right identity law -/

/-- Right identity: composing the identity lens on the right is a no-op.
    `l ∘ id = l` -/
@[simp]
theorem Lens.comp_id {X S Y R : Type u} (l : Lens X S Y R) :
    Lens.comp l (Lens.id Y R) = l := by
  simp only [Lens.comp, Lens.id, Function.id_comp]
  rfl

/-! ## Result 5: Associativity -/

/-- Associativity of lens composition.
    `(l₁ ∘ l₂) ∘ l₃ = l₁ ∘ (l₂ ∘ l₃)` -/
theorem Lens.comp_assoc {X S Y R Z Q W P : Type u}
    (l₁ : Lens X S Y R) (l₂ : Lens Y R Z Q) (l₃ : Lens Z Q W P) :
    Lens.comp (Lens.comp l₁ l₂) l₃ = Lens.comp l₁ (Lens.comp l₂ l₃) := by
  simp only [Lens.comp, Function.comp]
  rfl

/-! ## Result 6: Pure lens -/

/-- A **pure lens** has a backward function independent of the forward input.
This is a morphism in the subcategory of "cartesian" lenses. -/
def Lens.pure (f : X → Y) (g : R → S) : Lens X S Y R where
  view := f
  update := fun _ => g

/-! ## Result 7: Pure lenses compose purely -/

/-- **Pure lenses compose to pure lenses**: the forward functions compose
covariantly and the backward functions compose contravariantly.
`pure(f₁,g₁) ; pure(f₂,g₂) = pure(f₂∘f₁, g₁∘g₂)` -/
theorem Lens.pure_comp {X S Y R Z Q : Type u}
    (f₁ : X → Y) (g₁ : R → S) (f₂ : Y → Z) (g₂ : Q → R) :
    Lens.comp (Lens.pure f₁ g₁) (Lens.pure f₂ g₂) =
    Lens.pure (f₂ ∘ f₁) (g₁ ∘ g₂) := by
  simp only [Lens.comp, Lens.pure, Function.comp]
  rfl

/-! ## Result 8: Identity is pure -/

/-- The identity lens is a pure lens with both components `id`. -/
theorem Lens.id_eq_pure (X S : Type u) :
    Lens.id X S = Lens.pure _root_.id _root_.id := by
  simp only [Lens.id, Lens.pure]

/-! ## Result 9: Payoff lens (counit) -/

/-- A **payoff lens** maps forward to the terminal type and backward returns
`f(x)`. It "bends" the forward wire into the backward channel. -/
def Lens.payoff {X S : Type u} (f : X → S) : Lens X S PUnit PUnit where
  view := fun _ => PUnit.unit
  update := fun x _ => f x

/-! ## Result 10: Composing with payoff closes the computation -/

/-- Composing any lens with a payoff lens: the backward output is
`f` applied to the forward output of `l`.
`(l ; payoff(f)).update x _ = l.update x (f(l.view x))` -/
theorem Lens.comp_payoff_update {X S Y R : Type u}
    (l : Lens X S Y R) (f : Y → R) (x : X) :
    (Lens.comp l (Lens.payoff f)).update x PUnit.unit = l.update x (f (l.view x)) := by
  simp [Lens.comp, Lens.payoff]

end AlgebraicGamesProofs
