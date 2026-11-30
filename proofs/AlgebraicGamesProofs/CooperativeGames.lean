import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Cooperative TU Games, Shapley Value Axioms, and the Core

Formalises the finite transferable-utility (TU) cooperative game model of
`SocioEcologicalGames.jl/src/cooperative.jl` (`CooperativeGame`, `shapley_value`,
`in_core`, `is_superadditive`, `is_convex_game`).

## Headline results

* **Shapley Efficiency** (`shapley_efficiency`): `∑ i, shapleyValue g i = g.v Finset.univ`.
* **Shapley Symmetry** (`shapley_symmetry`): symmetric players receive identical Shapley values.
* **Shapley Null-Player** (`shapley_null_player`): a dummy player with zero marginal contribution
  receives `0`.
* **Shapley Linearity** (`shapley_add`, `shapley_smul`, `shapley_linear`): the Shapley value is a
  linear valuation functor on TU games.
* **Core Geometry** (`inCore_efficient`, `inCore_individually_rational`, `inCore_convex`,
  `grandCoalition_ge_sum_singletons_of_superadditive`): Core allocations form a convex set.
* **Shapley 1971 Convex-Game Theorem** (`shapley_mem_core_of_convex`): for every convex
  (supermodular) TU game `g`, `shapleyValue g` lies in the Core of `g`.

These are exact finite-model results over `ℝ`, not a verification of floating-point arithmetic.
-/

namespace AlgebraicGamesProofs

open Finset

/-- A finite transferable-utility cooperative game on `n` players with `v(∅) = 0`.
Models `SocioEcologicalGames.CooperativeGame`. -/
structure TUGame (n : ℕ) where
  v : Finset (Fin n) → ℝ
  v_empty : v ∅ = 0

/-- Marginal contribution of player `i` to coalition `S`. -/
def marginalContribution {n : ℕ} (g : TUGame n) (i : Fin n) (S : Finset (Fin n)) : ℝ :=
  g.v (insert i S) - g.v S

/-- Predecessors of player `i` in arrival order `σ : Equiv.Perm (Fin n)`:
those players `j` arriving strictly before `i` (`σ j < σ i`). -/
def predecessors {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => σ j < σ i)

/-- Predecessors of `i` restricted to a coalition `T`. -/
def restrictedPredecessors {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n))
    (i : Fin n) : Finset (Fin n) :=
  T.filter (fun j => σ j < σ i)

/-- The Shapley value of player `i` in `g`, expressed as the average marginal contribution
over all `n!` arrival orders (`SocioEcologicalGames.shapley_value`). -/
noncomputable def shapleyValue {n : ℕ} (g : TUGame n) (i : Fin n) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), marginalContribution g i (predecessors σ i)) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- Pointwise sum of two TU games. -/
def TUGame.add {n : ℕ} (g₁ g₂ : TUGame n) : TUGame n where
  v S := g₁.v S + g₂.v S
  v_empty := by simp [g₁.v_empty, g₂.v_empty]

/-- Scalar multiple of a TU game. -/
def TUGame.smul {n : ℕ} (c : ℝ) (g : TUGame n) : TUGame n where
  v S := c * g.v S
  v_empty := by simp [g.v_empty]

/-- Players `i` and `j` are symmetric in `g` if they contribute identically to every coalition
containing neither. -/
def IsSymmetric {n : ℕ} (g : TUGame n) (i j : Fin n) : Prop :=
  ∀ S : Finset (Fin n), i ∉ S → j ∉ S → g.v (insert i S) = g.v (insert j S)

/-- Player `i` is a null player in `g` if adding `i` never changes coalition value. -/
def IsNullPlayer {n : ℕ} (g : TUGame n) (i : Fin n) : Prop :=
  ∀ S : Finset (Fin n), i ∉ S → g.v (insert i S) = g.v S

/-- Superadditivity of a TU game (`SocioEcologicalGames.is_superadditive`). -/
def IsSuperadditive {n : ℕ} (g : TUGame n) : Prop :=
  ∀ S T : Finset (Fin n), Disjoint S T → g.v S + g.v T ≤ g.v (S ∪ T)

/-- Convexity (monotone marginal contributions) of a TU game (`SocioEcologicalGames.is_convex_game`). -/
def IsConvexGame {n : ℕ} (g : TUGame n) : Prop :=
  ∀ (S T : Finset (Fin n)) (i : Fin n),
    S ⊆ T → i ∉ T → marginalContribution g i S ≤ marginalContribution g i T

/-- Core membership (`SocioEcologicalGames.in_core`): efficiency plus coalitional rationality. -/
def InCore {n : ℕ} (g : TUGame n) (x : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, x i = g.v Finset.univ) ∧
  (∀ S : Finset (Fin n), g.v S ≤ ∑ i ∈ S, x i)

theorem not_mem_predecessors {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∉ predecessors σ i := by
  simp [predecessors]

theorem restrictedPredecessors_subset {n : ℕ} (σ : Equiv.Perm (Fin n))
    (T : Finset (Fin n)) (i : Fin n) :
    restrictedPredecessors σ T i ⊆ predecessors σ i := by
  intro j hj
  simp only [restrictedPredecessors, predecessors, mem_filter, mem_univ, true_and] at hj ⊢
  exact hj.2

/-- Telescoping sum of restricted marginal contributions over any coalition `T`
equals `g.v T` for every permutation `σ`. -/
theorem sum_restricted_marginal {n : ℕ} (g : TUGame n) (σ : Equiv.Perm (Fin n))
    (T : Finset (Fin n)) :
    ∑ i ∈ T, marginalContribution g i (restrictedPredecessors σ T i) = g.v T := by
  induction hcard : T.card generalizing T with
  | zero =>
    have hT : T = ∅ := Finset.card_eq_zero.mp hcard
    subst hT
    simp [g.v_empty]
  | succ k ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hmT, hmmax⟩ := Finset.exists_max_image T (fun j => σ j) hne
    set T' := T.erase m with hT'def
    have hT'card : T'.card = k := by
      have h1 : T'.card = T.card - 1 := Finset.card_erase_of_mem hmT
      omega
    have hm_not : m ∉ T' := Finset.notMem_erase m T
    have hinsert : insert m T' = T := Finset.insert_erase hmT
    have hpred_m : restrictedPredecessors σ T m = T' := by
      ext j
      simp only [restrictedPredecessors, mem_filter, hT'def, mem_erase]
      constructor
      · rintro ⟨hjT, hlt⟩
        exact ⟨fun heq => by subst heq; exact lt_irrefl _ hlt, hjT⟩
      · rintro ⟨hne_jm, hjT⟩
        refine ⟨hjT, lt_of_le_of_ne (hmmax j hjT) ?_⟩
        intro heq
        exact hne_jm (σ.injective heq)
    have hpred_other : ∀ i ∈ T',
        restrictedPredecessors σ T i = restrictedPredecessors σ T' i := by
      intro i hiT'
      have hiT : i ∈ T := Finset.mem_of_mem_erase hiT'
      ext j
      simp only [restrictedPredecessors, mem_filter, hT'def, mem_erase]
      constructor
      · rintro ⟨hjT, hlt⟩
        refine ⟨⟨?_, hjT⟩, hlt⟩
        intro hjm
        subst hjm
        have hle := hmmax i hiT
        exact not_lt_of_ge hle hlt
      · rintro ⟨⟨_, hjT⟩, hlt⟩
        exact ⟨hjT, hlt⟩
    rw [← hinsert, Finset.sum_insert hm_not]
    have hsum_rest :
        ∑ i ∈ T', marginalContribution g i (restrictedPredecessors σ (insert m T') i) =
        ∑ i ∈ T', marginalContribution g i (restrictedPredecessors σ T' i) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hinsert, hpred_other i hi]
    rw [hsum_rest, ih T' hT'card, hinsert, hpred_m, marginalContribution, hinsert]
    ring

/-- For every permutation `σ`, the marginal contributions of all players sum to `g.v univ`. -/
theorem sum_marginal_perm {n : ℕ} (g : TUGame n) (σ : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, marginalContribution g i (predecessors σ i) = g.v Finset.univ := by
  have h := sum_restricted_marginal g σ Finset.univ
  simpa [restrictedPredecessors, predecessors] using h

theorem card_perm_pos (n : ℕ) : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))

/-- **Shapley Axiom 1 (Efficiency)**: the Shapley values sum to the grand coalition worth. -/
theorem shapley_efficiency {n : ℕ} (g : TUGame n) :
    ∑ i : Fin n, shapleyValue g i = g.v Finset.univ := by
  unfold shapleyValue
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∑ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, marginalContribution g i (predecessors σ i) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * g.v Finset.univ := by
    simp [sum_marginal_perm]
  rw [hinner]
  have hpos : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) ≠ 0 := ne_of_gt (card_perm_pos n)
  field_simp [hpos]

/-- **Shapley Axiom 2 (Null Player)**: a player with zero marginal contribution receives `0`. -/
theorem shapley_null_player {n : ℕ} (g : TUGame n) (i : Fin n) (hnull : IsNullPlayer g i) :
    shapleyValue g i = 0 := by
  unfold shapleyValue
  have hzero : ∀ σ : Equiv.Perm (Fin n), marginalContribution g i (predecessors σ i) = 0 := by
    intro σ
    unfold marginalContribution
    rw [hnull (predecessors σ i) (not_mem_predecessors σ i), sub_self]
  simp [hzero]

/-- **Shapley Axiom 3 (Additivity)**: `φ(g₁ + g₂) = φ(g₁) + φ(g₂)`. -/
theorem shapley_add {n : ℕ} (g₁ g₂ : TUGame n) (i : Fin n) :
    shapleyValue (g₁.add g₂) i = shapleyValue g₁ i + shapleyValue g₂ i := by
  unfold shapleyValue marginalContribution TUGame.add
  have hsplit : ∀ σ : Equiv.Perm (Fin n),
      (g₁.v (insert i (predecessors σ i)) + g₂.v (insert i (predecessors σ i))) -
      (g₁.v (predecessors σ i) + g₂.v (predecessors σ i)) =
      (g₁.v (insert i (predecessors σ i)) - g₁.v (predecessors σ i)) +
      (g₂.v (insert i (predecessors σ i)) - g₂.v (predecessors σ i)) := by
    intro σ; ring
  simp only [hsplit, Finset.sum_add_distrib, add_div]

/-- **Shapley Scalar Homogeneity**: `φ(c ⋅ g) = c ⋅ φ(g)`. -/
theorem shapley_smul {n : ℕ} (c : ℝ) (g : TUGame n) (i : Fin n) :
    shapleyValue (g.smul c) i = c * shapleyValue g i := by
  unfold shapleyValue marginalContribution TUGame.smul
  have hfac : ∀ σ : Equiv.Perm (Fin n),
      c * g.v (insert i (predecessors σ i)) - c * g.v (predecessors σ i) =
      c * (g.v (insert i (predecessors σ i)) - g.v (predecessors σ i)) := by
    intro σ; ring
  simp only [hfac, ← Finset.mul_sum, mul_div_assoc]

/-- **Shapley Axiom 3b (Linearity)**: `φ(a g₁ + b g₂) = a φ(g₁) + b φ(g₂)`. -/
theorem shapley_linear {n : ℕ} (a b : ℝ) (g₁ g₂ : TUGame n) (i : Fin n) :
    shapleyValue ((g₁.smul a).add (g₂.smul b)) i =
      a * shapleyValue g₁ i + b * shapleyValue g₂ i := by
  rw [shapley_add, shapley_smul, shapley_smul]

/-- **Shapley Axiom 4 (Symmetry)**: symmetric players receive equal Shapley values. -/
theorem shapley_symmetry {n : ℕ} (g : TUGame n) (i j : Fin n) (hsym : IsSymmetric g i j) :
    shapleyValue g i = shapleyValue g j := by
  by_cases hij : i = j
  · subst hij; rfl
  unfold shapleyValue
  congr 1
  -- Reindex the RHS sum via the bijection σ ↦ (Equiv.swap i j).trans σ
  let sw : Equiv.Perm (Fin n) := Equiv.swap i j
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulRight sw
  have hreindex :
      ∑ σ : Equiv.Perm (Fin n), marginalContribution g j (predecessors σ j) =
      ∑ σ : Equiv.Perm (Fin n), marginalContribution g j (predecessors (σ * sw) j) := by
    exact (Equiv.sum_comp e (fun τ => marginalContribution g j (predecessors τ j))).symm
  rw [hreindex]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hσj : (σ * sw) j = σ i := by simp [sw, Equiv.Perm.mul_apply]
  have hσi : (σ * sw) i = σ j := by simp [sw, Equiv.Perm.mul_apply]
  rcases lt_or_gt_of_ne (fun h => hij (σ.injective h)) with hlt | hgt
  · -- Case σ i < σ j: neither i nor j is in predecessors σ i, and predecessors (σ * sw) j = predecessors σ i
    have hEq : predecessors (σ * sw) j = predecessors σ i := by
      ext k
      simp only [predecessors, mem_filter, mem_univ, true_and, hσj]
      by_cases hki : k = i
      · subst hki; rw [hσi]; exact ⟨fun h => absurd (lt_trans hlt h) (lt_irrefl _), fun h => absurd h (lt_irrefl _)⟩
      · by_cases hkj : k = j
        · subst hkj; rw [hσj]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd (lt_trans hlt h) (lt_irrefl _)⟩
        · have hswk : sw k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
          simp [Equiv.Perm.mul_apply, hswk]
    have hi_not : i ∉ predecessors σ i := not_mem_predecessors σ i
    have hj_not : j ∉ predecessors σ i := by
      simp only [predecessors, mem_filter, mem_univ, true_and]
      exact not_lt_of_ge (le_of_lt hlt)
    rw [hEq, marginalContribution, marginalContribution, hsym (predecessors σ i) hi_not hj_not]
  · -- Case σ j < σ i: j ∈ predecessors σ i and i ∈ predecessors (σ * sw) j
    set S := (predecessors σ i).erase j with hSdef
    have hi_notS : i ∉ S := fun hi => not_mem_predecessors σ i (Finset.mem_of_mem_erase hi)
    have hj_notS : j ∉ S := Finset.notMem_erase j _
    have hj_in : j ∈ predecessors σ i := by
      simp [predecessors, hgt]
    have hpred_i : predecessors σ i = insert j S := (Finset.insert_erase hj_in).symm
    have hpred_j : predecessors (σ * sw) j = insert i S := by
      ext k
      simp only [predecessors, mem_filter, mem_univ, true_and, hσj, mem_insert, hSdef, mem_erase]
      by_cases hki : k = i
      · subst hki; simp [hσi, hgt]
      · by_cases hkj : k = j
        · subst hkj; simp [hσj, Ne.symm hij]
        · have hswk : sw k = k := Equiv.swap_apply_of_ne_of_ne hki hkj
          simp [Equiv.Perm.mul_apply, hswk, hki, hkj]
    rw [hpred_i, hpred_j, marginalContribution, marginalContribution]
    rw [Finset.insert_comm i j S, hsym S hi_notS hj_notS]

/-- **Core Individual Rationality**: every Core allocation gives each player at least their
standalone worth `g.v {i}`. -/
theorem inCore_individually_rational {n : ℕ} {g : TUGame n} {x : Fin n → ℝ}
    (hx : InCore g x) (i : Fin n) : g.v {i} ≤ x i := by
  have h := hx.2 {i}
  simpa using h

/-- **Core Convexity**: any convex combination of two Core allocations remains in the Core. -/
theorem inCore_convex {n : ℕ} {g : TUGame n} {x y : Fin n → ℝ} {t : ℝ}
    (hx : InCore g x) (hy : InCore g y) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    InCore g (fun i => (1 - t) * x i + t * y i) := by
  constructor
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hx.1, hy.1]
    ring
  · intro S
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hx.2 S
    have h2 := hy.2 S
    nlinarith

/-- **Superadditive Grand Coalition Bound**: in a superadditive game, the grand coalition
is worth at least the sum of singleton values. -/
theorem grandCoalition_ge_sum_singletons_of_superadditive {n : ℕ} {g : TUGame n}
    (hsup : IsSuperadditive g) (T : Finset (Fin n)) :
    ∑ i ∈ T, g.v {i} ≤ g.v T := by
  induction T using Finset.cons_induction with
  | empty => simp [g.v_empty]
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    have hdisj : Disjoint ({a} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr ha
    have hstep := hsup {a} s hdisj
    have hunion : ({a} : Finset (Fin n)) ∪ s = Finset.cons a s ha := by
      ext x; simp
    rw [hunion] at hstep
    linarith

/-- **Shapley's Convex-Game Core Theorem (1971)**: for every convex TU game `g`,
the Shapley value belongs to the Core of `g`. -/
theorem shapley_mem_core_of_convex {n : ℕ} (g : TUGame n) (hconv : IsConvexGame g) :
    InCore g (shapleyValue g) := by
  constructor
  · exact shapley_efficiency g
  · intro T
    unfold shapleyValue
    rw [← Finset.sum_div, Finset.sum_comm]
    have hperm : ∀ σ : Equiv.Perm (Fin n),
        g.v T ≤ ∑ i ∈ T, marginalContribution g i (predecessors σ i) := by
      intro σ
      rw [← sum_restricted_marginal g σ T]
      refine Finset.sum_le_sum ?_
      intro i _
      exact hconv (restrictedPredecessors σ T i) (predecessors σ i) i
        (restrictedPredecessors_subset σ T i) (not_mem_predecessors σ i)
    have hsum : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * g.v T ≤
        ∑ σ : Equiv.Perm (Fin n), ∑ i ∈ T, marginalContribution g i (predecessors σ i) := by
      calc (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * g.v T
          = ∑ _σ : Equiv.Perm (Fin n), g.v T := by simp
        _ ≤ ∑ σ : Equiv.Perm (Fin n), ∑ i ∈ T, marginalContribution g i (predecessors σ i) :=
            Finset.sum_le_sum (fun σ _ => hperm σ)
    have hpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := card_perm_pos n
    exact (le_div_iff₀ hpos).mpr (by linarith)

end AlgebraicGamesProofs
