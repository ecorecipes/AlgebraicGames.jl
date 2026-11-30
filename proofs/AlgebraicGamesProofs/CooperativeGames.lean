import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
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

/-- **Equivalence of Convexity (Monotone Marginals) and Supermodularity**:
a TU game has monotone marginal contributions (`IsConvexGame g`) if and only if
`g.v S + g.v T ≤ g.v (S ∪ T) + g.v (S ∩ T)` for all coalitions `S, T`. -/
theorem isConvexGame_iff_supermodular {n : ℕ} (g : TUGame n) :
    IsConvexGame g ↔ ∀ S T : Finset (Fin n), g.v S + g.v T ≤ g.v (S ∪ T) + g.v (S ∩ T) := by
  constructor
  · intro hconv S T
    have haux : ∀ (A D : Finset (Fin n)), A ⊆ T → Disjoint D T →
        g.v (A ∪ D) - g.v A ≤ g.v (T ∪ D) - g.v T := by
      intro A D hAT hdisj
      induction D using Finset.cons_induction with
      | empty => simp
      | cons a D' haD' ih =>
        have haT : a ∉ T := Finset.disjoint_left.mp hdisj (Finset.mem_cons_self a D')
        have hdisj' : Disjoint D' T :=
          Finset.disjoint_of_subset_left (Finset.subset_cons haD') hdisj
        have hsub : A ∪ D' ⊆ T ∪ D' := Finset.union_subset_union_left hAT
        have haTD' : a ∉ T ∪ D' := by simp [haT, haD']
        have hm := hconv (A ∪ D') (T ∪ D') a hsub haTD'
        unfold marginalContribution at hm
        have h1 : A ∪ Finset.cons a D' haD' = insert a (A ∪ D') := by ext x; simp
        have h2 : T ∪ Finset.cons a D' haD' = insert a (T ∪ D') := by ext x; simp
        rw [h1, h2]
        have hprev := ih hdisj'
        linarith
    have hstep := haux (S ∩ T) (S \ T) Finset.inter_subset_right Finset.sdiff_disjoint
    have hST1 : (S ∩ T) ∪ (S \ T) = S := by
      ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
    have hST2 : T ∪ (S \ T) = S ∪ T := by
      ext x; simp only [mem_union, mem_sdiff]; tauto
    rw [hST1, hST2] at hstep
    linarith
  · intro hsup S T i hST hiT
    unfold marginalContribution
    have h := hsup (insert i S) T
    have hunion : insert i S ∪ T = insert i T := by
      ext x
      simp only [mem_union, mem_insert]
      constructor
      · rintro ((rfl | hxS) | hxT)
        · exact Or.inl rfl
        · exact Or.inr (hST hxS)
        · exact Or.inr hxT
      · rintro (rfl | hxT)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr hxT
    have hinter : insert i S ∩ T = S := by
      ext x
      simp only [mem_inter, mem_insert]
      constructor
      · rintro ⟨rfl | hxS, hxT⟩
        · exact absurd hxT hiT
        · exact hxS
      · intro hxS
        exact ⟨Or.inr hxS, hST hxS⟩
    rw [hunion, hinter] at h
    linarith

/-- Coalition-subset formula for the Shapley value (`SocioEcologicalGames.shapley_value`):
`∑_{S ∌ i} (|S|! (n - |S| - 1)! / n!) · (v(S ∪ {i}) - v(S))`. -/
noncomputable def shapleySubsetSum {n : ℕ} (g : TUGame n) (i : Fin n) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
    ((S.card.factorial * (n - S.card - 1).factorial : ℝ) / (n.factorial : ℝ)) *
      marginalContribution g i S

private theorem card_perm_with_predecessors {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (hiS : i ∉ S) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => predecessors σ i = S)).card =
      S.card.factorial * (n - S.card - 1).factorial := by
  classical
  set k : ℕ := S.card with hk_def
  have hk_lt : k < n := by
    have hsub : S ⊆ Finset.univ.erase i := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hx), Finset.mem_univ x⟩
    have hle : S.card ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
    have herase : (Finset.univ.erase i).card = n - 1 := by
      simp [Finset.card_erase_of_mem, Fintype.card_fin]
    have hpos : 0 < n := Fin.pos i
    omega
  let pivot : Fin n := ⟨k, hk_lt⟩
  let L : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => x < pivot)
  let R : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => pivot < x)
  let T : Finset (Fin n) := (Finset.univ.erase i) \ S
  have hL_card : L.card = k := by
    have hbij : L.card = (Finset.range k).card := by
      refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
      · intro x hx
        have hlt : x.val < k := (Finset.mem_filter.mp hx).2
        exact Finset.mem_range.mpr hlt
      · intro x₁ _ x₂ _ h; exact Fin.ext h
      · intro m hm
        have hmk : m < k := Finset.mem_range.mp hm
        refine ⟨⟨m, lt_trans hmk hk_lt⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩
    rw [hbij, Finset.card_range]
  have hR_card : R.card = n - k - 1 := by
    have hbij : R.card = (Finset.range (n - k - 1)).card := by
      refine Finset.card_bij (fun x _ => x.val - k - 1) ?_ ?_ ?_
      · intro x hx
        have hxv : k < x.val := (Finset.mem_filter.mp hx).2
        have hxn : x.val < n := x.isLt
        exact Finset.mem_range.mpr (show x.val - k - 1 < n - k - 1 by omega)
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 : k < x₁.val := (Finset.mem_filter.mp hx₁).2
        have h2 : k < x₂.val := (Finset.mem_filter.mp hx₂).2
        have h1' : x₁.val - k - 1 = x₂.val - k - 1 := h
        exact Fin.ext (by omega)
      · intro m hm
        have hmm : m < n - k - 1 := Finset.mem_range.mp hm
        refine ⟨⟨k + 1 + m, by omega⟩, ?_, by dsimp; omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k < k + 1 + m by omega⟩
    rw [hbij, Finset.card_range]
  have hT_card : T.card = n - k - 1 := by
    have hsub : S ⊆ Finset.univ.erase i := by
      intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hx), Finset.mem_univ x⟩
    have herase : (Finset.univ.erase i).card = n - 1 := by
      simp [Finset.card_erase_of_mem, Fintype.card_fin]
    have hsd : T.card = (Finset.univ.erase i).card - S.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    omega
  have h_sig_pivot : ∀ σ : Equiv.Perm (Fin n), predecessors σ i = S → σ i = pivot := by
    intro σ hpre
    have hmap : (predecessors σ i).image σ = Finset.univ.filter (fun y : Fin n => y < σ i) := by
      ext y
      simp only [mem_image, predecessors, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨x, hlt, rfl⟩; exact hlt
      · intro hlt; exact ⟨σ.symm y, by simpa using hlt, by simp⟩
    have hcard_img : (Finset.univ.filter (fun y : Fin n => y < σ i)).card = (σ i).val := by
      have hbij : (Finset.univ.filter (fun y : Fin n => y < σ i)).card = (Finset.range (σ i).val).card := by
        refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
        · intro y hy; exact Finset.mem_range.mpr (Finset.mem_filter.mp hy).2
        · intro y₁ _ y₂ _ h; exact Fin.ext h
        · intro m hm
          have hmlt : m < (σ i).val := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_trans hmlt (σ i).isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hc1 : (predecessors σ i).card = k := by rw [hpre]
    have hc2 : ((predecessors σ i).image σ).card = (predecessors σ i).card :=
      Finset.card_image_of_injective _ σ.injective
    rw [hmap, hcard_img, hc1] at hc2
    exact Fin.ext hc2
  let e : {σ : Equiv.Perm (Fin n) // predecessors σ i = S} ≃
      ((S : Type) ≃ (L : Type)) × ((T : Type) ≃ (R : Type)) :=
    { toFun := fun ⟨σ, hpre⟩ =>
        have hpiv : σ i = pivot := h_sig_pivot σ hpre
        have hS_to_L : ∀ x : S, σ x.1 ∈ L := by
          intro x
          have hx : x.1 ∈ predecessors σ i := hpre.symm ▸ x.2
          have hlt : σ x.1 < σ i := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpiv ▸ hlt⟩
        have hL_to_S : ∀ y : L, σ.symm y.1 ∈ S := by
          intro y
          have hlt : y.1 < pivot := (Finset.mem_filter.mp y.2).2
          have hx : σ.symm y.1 ∈ predecessors σ i := by
            simp only [predecessors, mem_filter, mem_univ, true_and, Equiv.apply_symm_apply, hpiv]
            exact hlt
          exact hpre ▸ hx
        have hT_to_R : ∀ x : T, σ x.1 ∈ R := by
          intro x
          have hxT := Finset.mem_sdiff.mp x.2
          have hxi : x.1 ≠ i := (Finset.mem_erase.mp hxT.1).1
          have hxnotS : x.1 ∉ S := hxT.2
          have hnotlt : ¬ σ x.1 < σ i := by
            intro hlt
            have : x.1 ∈ predecessors σ i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            exact hxnotS (hpre ▸ this)
          have hne : σ x.1 ≠ σ i := fun h => hxi (σ.injective h)
          have hgt : σ i < σ x.1 := lt_of_le_of_ne (not_lt.mp hnotlt) hne.symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpiv ▸ hgt⟩
        have hR_to_T : ∀ y : R, σ.symm y.1 ∈ T := by
          intro y
          have hgt : pivot < y.1 := (Finset.mem_filter.mp y.2).2
          have hne : σ.symm y.1 ≠ i := by
            intro heq
            have : y.1 = pivot := by rw [← Equiv.apply_symm_apply σ y.1, heq, hpiv]
            exact lt_irrefl _ (this ▸ hgt)
          have hnotS : σ.symm y.1 ∉ S := by
            intro hmem
            have hmem' : σ.symm y.1 ∈ predecessors σ i := hpre.symm ▸ hmem
            have hlt : y.1 < pivot := by
              have h1 : σ (σ.symm y.1) < σ i := (Finset.mem_filter.mp hmem').2
              simpa [hpiv] using h1
            exact lt_asymm hgt hlt
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hnotS⟩
        ( ⟨fun x => ⟨σ x.1, hS_to_L x⟩,
           fun y => ⟨σ.symm y.1, hL_to_S y⟩,
           fun x => Subtype.ext (σ.symm_apply_apply x.1),
           fun y => Subtype.ext (σ.apply_symm_apply y.1)⟩,
          ⟨fun x => ⟨σ x.1, hT_to_R x⟩,
           fun y => ⟨σ.symm y.1, hR_to_T y⟩,
           fun x => Subtype.ext (σ.symm_apply_apply x.1),
           fun y => Subtype.ext (σ.apply_symm_apply y.1)⟩ )
      invFun := fun ⟨eL, eR⟩ =>
        let fwd : Fin n → Fin n := fun x =>
          if hxS : x ∈ S then (eL ⟨x, hxS⟩).1
          else if hxi : x = i then pivot
          else (eR ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩, hxS⟩⟩).1
        let bwd : Fin n → Fin n := fun y =>
          if hyL : y ∈ L then (eL.symm ⟨y, hyL⟩).1
          else if hyp : y = pivot then i
          else (eR.symm ⟨y, by
            have hnotlt : ¬ y < pivot := fun h => hyL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hyp)⟩⟩).1
        have hleft : Function.LeftInverse bwd fwd := by
          intro x
          dsimp only [fwd, bwd]
          by_cases hxS : x ∈ S
          · simp only [dif_pos hxS]
            have hmemL : (eL ⟨x, hxS⟩).1 ∈ L := (eL ⟨x, hxS⟩).2
            rw [dif_pos hmemL]
            simp
          · simp only [dif_neg hxS]
            by_cases hxi : x = i
            · subst hxi
              have hnotL : pivot ∉ L := by simp [L]
              simp [hnotL]
            · simp only [dif_neg hxi]
              set xT : T := ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩, hxS⟩⟩
              have hmemR : (eR xT).1 ∈ R := (eR xT).2
              have hgt : pivot < (eR xT).1 := (Finset.mem_filter.mp hmemR).2
              have hnotL : (eR xT).1 ∉ L := by
                simp only [L, mem_filter, mem_univ, true_and]; exact not_lt_of_gt hgt
              have hnep : (eR xT).1 ≠ pivot := ne_of_gt hgt
              rw [dif_neg hnotL, dif_neg hnep]
              simp
        have hright : Function.RightInverse bwd fwd := by
          intro y
          dsimp only [fwd, bwd]
          by_cases hyL : y ∈ L
          · simp only [dif_pos hyL]
            have hmemS : (eL.symm ⟨y, hyL⟩).1 ∈ S := (eL.symm ⟨y, hyL⟩).2
            rw [dif_pos hmemS]
            simp
          · simp only [dif_neg hyL]
            by_cases hyp : y = pivot
            · subst hyp
              simp [hiS]
            · simp only [dif_neg hyp]
              have hmemR : y ∈ R := by
                have hnotlt : ¬ y < pivot := fun h => hyL (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hnotlt) (Ne.symm hyp)⟩
              set yR : R := ⟨y, hmemR⟩
              have hmemT : (eR.symm yR).1 ∈ T := (eR.symm yR).2
              have hnotS : (eR.symm yR).1 ∉ S := (Finset.mem_sdiff.mp hmemT).2
              have hnei : (eR.symm yR).1 ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmemT).1).1
              rw [dif_neg hnotS, dif_neg hnei]
              simp
        let σ : Equiv.Perm (Fin n) := ⟨fwd, bwd, hleft, hright⟩
        have hpre : predecessors σ i = S := by
          ext x
          simp only [predecessors, mem_filter, mem_univ, true_and]
          have hσi : σ i = pivot := by
            change fwd i = pivot
            simp [fwd, hiS]
          rw [hσi]
          change fwd x < pivot ↔ x ∈ S
          dsimp only [fwd]
          by_cases hxS : x ∈ S
          · rw [dif_pos hxS]
            exact ⟨fun _ => hxS, fun _ => (Finset.mem_filter.mp (eL ⟨x, hxS⟩).2).2⟩
          · rw [dif_neg hxS]
            by_cases hxi : x = i
            · rw [dif_pos hxi]; exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h hxS⟩
            · rw [dif_neg hxi]
              have hgt : pivot < (eR ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩, hxS⟩⟩).1 :=
                (Finset.mem_filter.mp (eR _).2).2
              exact ⟨fun h => absurd (lt_trans h hgt) (lt_irrefl _), fun h => absurd h hxS⟩
        ⟨σ, hpre⟩
      left_inv := by
        rintro ⟨σ, hpre⟩
        apply Subtype.ext
        ext x
        have hpiv : σ i = pivot := h_sig_pivot σ hpre
        dsimp only
        by_cases hxS : x ∈ S
        · simp [hxS]
        · by_cases hxi : x = i
          · subst hxi; simp [hxS, hpiv]
          · simp [hxS, hxi]
      right_inv := by
        rintro ⟨eL, eR⟩
        apply Prod.ext
        · ext x
          dsimp only
          simp
        · ext x
          have hxT := Finset.mem_sdiff.mp x.2
          have hnotS : x.1 ∉ S := hxT.2
          have hnei : x.1 ≠ i := (Finset.mem_erase.mp hxT.1).1
          dsimp only
          simp [hnotS, hnei] }
  have hcard_filt :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => predecessors σ i = S)).card =
      Fintype.card {σ : Equiv.Perm (Fin n) // predecessors σ i = S} := by
    rw [Fintype.card_subtype]
  rw [hcard_filt, Fintype.card_congr e, Fintype.card_prod]
  have heL : Fintype.card ((S : Type) ≃ (L : Type)) = k.factorial := by
    have hcardEq : Fintype.card (S : Type) = Fintype.card (L : Type) := by
      simp [k, hL_card]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcardEq)]
    simp [k]
  have heR : Fintype.card ((T : Type) ≃ (R : Type)) = (n - k - 1).factorial := by
    have hcardEq : Fintype.card (T : Type) = Fintype.card (R : Type) := by
      simp [hT_card, hR_card]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hcardEq)]
    simp [hT_card]
  rw [heL, heR]

/-- **Equivalence of Permutation-Average and Coalition-Subset Shapley Formulas**:
the arrival-order average `shapleyValue g i` equals the coalition-subset weighted sum
`shapleySubsetSum g i` computed by `SocioEcologicalGames.jl/src/cooperative.jl:shapley_value`. -/
theorem shapleyValue_eq_subset_sum {n : ℕ} (g : TUGame n) (i : Fin n) :
    shapleyValue g i = shapleySubsetSum g i := by
  classical
  unfold shapleyValue shapleySubsetSum
  have hperm_card : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.factorial : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [hperm_card]
  have hgroup :
      ∑ σ : Equiv.Perm (Fin n), marginalContribution g i (predecessors σ i) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S),
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => predecessors σ i = S),
          marginalContribution g i (predecessors σ i) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ)
      (t := Finset.univ.filter (fun S : Finset (Fin n) => i ∉ S))
      (g := fun σ : Equiv.Perm (Fin n) => predecessors σ i)
      (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_mem_predecessors σ i⟩)
      (fun σ => marginalContribution g i (predecessors σ i))
  rw [hgroup, Finset.sum_div]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
  have hconst :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => predecessors σ i = S),
        marginalContribution g i (predecessors σ i) =
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => predecessors σ i = S)).card : ℝ) *
        marginalContribution g i S := by
    calc
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => predecessors σ i = S),
          marginalContribution g i (predecessors σ i)
          = ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => predecessors σ i = S),
              marginalContribution g i S := by
            refine Finset.sum_congr rfl fun σ hσ => ?_
            rw [(Finset.mem_filter.mp hσ).2]
      _ = ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => predecessors σ i = S)).card : ℝ) *
            marginalContribution g i S := by
            simp
  rw [hconst, card_perm_with_predecessors i S hiS]
  push_cast
  ring

end AlgebraicGamesProofs
