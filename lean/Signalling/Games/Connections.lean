/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# The connections model: efficient and pairwise stable networks

Jackson and Wolinsky's connections model. `n` individuals (a finite type `V`) form links. A link
costs each of its two ends `c`; an individual gets `δ^d` from every individual at distance `d`
(`0` if unreachable), with `0 < δ < 1`. So `i`'s payoff is `u G i = ∑ⱼ (b G i j - c [ij ∈ G])`
(`b`, `t`, `u`), and the value of a network is the sum of the payoffs (`value`).

Efficiency (`Efficient`: no network has a larger value), for `n ≥ 3`:

* `efficient_top_iff` (BRIDGE): the complete network is efficient iff `c ≤ δ - δ²`.
* `efficient_star_iff` (BRIDGE): the star is efficient iff `δ - δ² ≤ c ≤ δ + (n - 2) δ² / 2`.
* `efficient_bot_iff` (BRIDGE): the empty network is efficient iff `c ≥ δ + (n - 2) δ² / 2`.

The key bound (`value_le_max`): when `c ≥ δ - δ²`, every network is worth at most the larger of
`0` and the star's value. It rests on two facts: a linked pair is worth `2(δ - c)` and an
unlinked connected pair at most `2δ²` (`t_le`); and a network with `k` links has at most
`k (k + 1)` connected ordered pairs (`R_le`, via the components and the bound
`edges ≥ vertices - 1` for each connected component).

Pairwise stability (`PairwiseStable`: no individual gains by cutting a link, and no two
unlinked individuals both gain, one strictly, by linking):

* `pairwiseStable_iff_top` (BRIDGE): if `c < δ - δ²`, the complete network is the only pairwise
  stable network.
* `star_pairwiseStable_iff` (BRIDGE): for `n ≥ 3`, the star is pairwise stable iff
  `δ - δ² ≤ c ≤ δ`. Above `δ` the centre gains `c - δ` by cutting a leaf
  (`u_star_center_cut`).
* `star_efficient_not_stable_iff` (PROVED-WEAKER, for the star): the star is efficient but not
  pairwise stable exactly when `δ < c ≤ δ + (n - 2) δ² / 2`. In that band a network that
  maximises the total is one that its own centre will not keep.
* `top_unique_efficient` (BRIDGE): if `c < δ - δ²`, every other network is worth strictly less
  than the complete network.

Scope. Uniqueness of the efficient network is proved only in the low band
(`top_unique_efficient`); that every efficient network in the middle band is a star, and that
the empty network is the only efficient one in the high band, are not formalised. So "no
efficient network is pairwise stable" on the middle band is proved for the star only. The full set of pairwise stable networks for `c > δ - δ²` is not
characterised.

## Reference
* M. O. Jackson & A. Wolinsky, *A strategic model of social and economic networks*, Journal of
  Economic Theory 71 (1996), 44–74. [verify: proposition numbers]
-/

namespace Unification.Signalling.GameTheory.Connections

open Classical Finset SimpleGraph

noncomputable section

/-! ### Counting connected pairs -/

section Count

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- DEFINITION. Number of ordered pairs `(i, j)`, `i ≠ j`, joined by a path. -/
def R : ℕ := ∑ i, (univ.filter (fun j => i ≠ j ∧ G.Reachable i j)).card

/-- DEFINITION. Size of the component of `C`. -/
def msz (C : G.ConnectedComponent) : ℕ := (univ.filter (fun j => G.connectedComponentMk j = C)).card

/-- PROVED. Auxiliary step. -/
theorem card_reach (i : V) :
    (univ.filter (fun j => i ≠ j ∧ G.Reachable i j)).card + 1 = msz G (G.connectedComponentMk i) := by
  unfold msz
  have : univ.filter (fun j => i ≠ j ∧ G.Reachable i j) =
      (univ.filter (fun j => G.connectedComponentMk j = G.connectedComponentMk i)).erase i := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_erase, ConnectedComponent.eq]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h1, h2.symm⟩
  rw [this, card_erase_of_mem (by simp)]
  have : 0 < (univ.filter (fun j => G.connectedComponentMk j = G.connectedComponentMk i)).card :=
    card_pos.mpr ⟨i, by simp⟩
  omega

/-- PROVED. Auxiliary step: a component of size `m` has at least `m - 1` edges. -/
theorem msz_le (C : G.ConnectedComponent) : msz G C ≤ C.toSimpleGraph.edgeSet.ncard + 1 := by
  have h := C.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  have hm : Nat.card C = msz G C := by
    unfold msz
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
  rw [Nat.card_coe_set_eq] at h
  omega

/-- PROVED. Auxiliary step: `R = ∑_C m_C (m_C - 1)`, the sum running over components that occur. -/
theorem R_eq : R G = ∑ C ∈ univ.image G.connectedComponentMk, msz G C * (msz G C - 1) := by
  unfold R
  have : ∀ i, (univ.filter (fun j => i ≠ j ∧ G.Reachable i j)).card =
      msz G (G.connectedComponentMk i) - 1 := fun i => by have := card_reach G i; omega
  simp_rw [this]
  rw [Finset.sum_comp (fun C => msz G C - 1) G.connectedComponentMk]
  apply Finset.sum_congr rfl
  intro C _
  simp [msz, smul_eq_mul]

/-- PROVED. A graph with `k` edges has at most `k (k + 1)` ordered pairs of distinct
connected vertices. -/
theorem R_le : R G ≤ G.edgeSet.ncard * (G.edgeSet.ncard + 1) := by
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  set S := univ.image G.connectedComponentMk
  set s := ∑ C ∈ S, (msz G C - 1)
  have hs : s ≤ G.edgeSet.ncard := by
    have h1 : s ≤ ∑ C ∈ S, C.toSimpleGraph.edgeSet.ncard :=
      Finset.sum_le_sum fun C _ => by have := msz_le G C; omega
    have h2 : ∑ C ∈ S, C.toSimpleGraph.edgeSet.ncard ≤
        ∑ C : G.ConnectedComponent, C.toSimpleGraph.edgeSet.ncard :=
      Finset.sum_le_sum_of_subset (subset_univ _)
    rw [sum_connectedComponent_ncard_edgeSet] at h2
    omega
  have hC : ∀ C ∈ S, msz G C ≤ s + 1 := by
    intro C hC
    have := Finset.single_le_sum (f := fun C => msz G C - 1) (fun _ _ => Nat.zero_le _) hC
    omega
  rw [R_eq]
  calc ∑ C ∈ S, msz G C * (msz G C - 1) ≤ ∑ C ∈ S, (s + 1) * (msz G C - 1) :=
        Finset.sum_le_sum fun C h => Nat.mul_le_mul_right _ (hC C h)
    _ = (s + 1) * s := by rw [← Finset.mul_sum]
    _ ≤ G.edgeSet.ncard * (G.edgeSet.ncard + 1) := by nlinarith

/-- PROVED. Auxiliary step: `R ≤ n (n - 1)`. -/
theorem R_le_card : R G ≤ Fintype.card V * (Fintype.card V - 1) := by
  unfold R
  calc ∑ i, (univ.filter (fun j => i ≠ j ∧ G.Reachable i j)).card
      ≤ ∑ _i : V, (Fintype.card V - 1) := Finset.sum_le_sum fun i _ => by
        have : univ.filter (fun j => i ≠ j ∧ G.Reachable i j) ⊆ univ.erase i := by
          intro j; simp only [mem_filter, mem_univ, true_and, mem_erase]; exact fun h => ⟨Ne.symm h.1, trivial⟩
        have := card_le_card this
        rw [card_erase_of_mem (mem_univ _), card_univ] at this
        exact this
    _ = Fintype.card V * (Fintype.card V - 1) := by simp

end Count

/-! ### The connections model -/

variable {V : Type*} [Fintype V] (δ c : ℝ)

/-- DEFINITION. `i`'s benefit from `j`: `δ^d` at distance `d`, `0` if unreachable or `j = i`. -/
def b (G : SimpleGraph V) (i j : V) : ℝ := if i ≠ j ∧ G.Reachable i j then δ ^ G.dist i j else 0

/-- DEFINITION. `i`'s net payoff from `j`: the benefit, less `c` if `i` maintains a link to `j`. -/
def t (G : SimpleGraph V) (i j : V) : ℝ := b δ G i j - if G.Adj i j then c else 0

/-- DEFINITION. `i`'s payoff in the network `G`. -/
def u (G : SimpleGraph V) (i : V) : ℝ := ∑ j, t δ c G i j

/-- DEFINITION. Total value of the network. -/
def value (G : SimpleGraph V) : ℝ := ∑ i, u δ c G i

/-- DEFINITION. `G` is efficient: no network has a larger total value. -/
def Efficient (G : SimpleGraph V) : Prop := ∀ H : SimpleGraph V, value δ c H ≤ value δ c G

/-- DEFINITION. The network with the link `ij` added. -/
def addE (G : SimpleGraph V) (i j : V) : SimpleGraph V := G ⊔ SimpleGraph.edge i j

/-- DEFINITION. The network with the link `ij` removed. -/
def delE (G : SimpleGraph V) (i j : V) : SimpleGraph V := G.deleteEdges {s(i, j)}

/-- DEFINITION. Pairwise stability (Jackson & Wolinsky 1996): no individual gains by cutting one
of its links, and no two unlinked individuals both gain (one strictly) by linking. -/
def PairwiseStable (G : SimpleGraph V) : Prop :=
  (∀ i j, G.Adj i j → u δ c (delE G i j) i ≤ u δ c G i ∧ u δ c (delE G i j) j ≤ u δ c G j) ∧
  (∀ i j, i ≠ j → ¬ G.Adj i j → u δ c G i < u δ c (addE G i j) i →
    u δ c (addE G i j) j < u δ c G j)

/-- DEFINITION. The star with centre `v₀`. -/
def star (v₀ : V) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (i = v₀ ∨ j = v₀)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- PROVED. Auxiliary step. -/
theorem addE_adj {G : SimpleGraph V} {i j a l : V} (hij : i ≠ j) :
    (addE G i j).Adj a l ↔ G.Adj a l ∨ (a = i ∧ l = j ∨ a = j ∧ l = i) := by
  unfold addE
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨h, -⟩); exact Or.inl h; exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hij
      · exact hij.symm

/-- PROVED. Auxiliary step. -/
theorem delE_adj {G : SimpleGraph V} {i j a l : V} :
    (delE G i j).Adj a l ↔ G.Adj a l ∧ ¬ (a = i ∧ l = j ∨ a = j ∧ l = i) := by
  unfold delE
  rw [SimpleGraph.deleteEdges_adj]
  simp

variable {δ c}

section Benefit

variable (hδ : 0 < δ ∧ δ < 1)
include hδ

/-- PROVED. Auxiliary step. -/
theorem b_nonneg (G : SimpleGraph V) (i j : V) : 0 ≤ b δ G i j := by
  unfold b; split_ifs
  · exact pow_nonneg hδ.1.le _
  · exact le_rfl

/-- PROVED. Auxiliary step. -/
theorem b_adj {G : SimpleGraph V} {i j : V} (h : G.Adj i j) : b δ G i j = δ := by
  unfold b
  rw [ite_eq_left ⟨G.ne_of_adj h, h.reachable⟩, SimpleGraph.dist_eq_one_iff_adj.mpr h, pow_one]

/-- PROVED. Auxiliary step. -/
theorem b_le_sq {G : SimpleGraph V} {i j : V} (hij : i ≠ j) (h : ¬ G.Adj i j) :
    b δ G i j ≤ δ ^ 2 := by
  unfold b
  split_ifs with hr
  · have := hr.2.one_lt_dist_of_ne_of_not_adj hij h
    exact pow_le_pow_of_le_one hδ.1.le hδ.2.le (by omega)
  · positivity

/-- PROVED. Auxiliary step. -/
theorem sq_le_b {G : SimpleGraph V} {i j w : V} (hij : i ≠ j) (h1 : G.Adj i w)
    (h2 : G.Adj w j) : δ ^ 2 ≤ b δ G i j := by
  have hr : G.Reachable i j := h1.reachable.trans h2.reachable
  unfold b
  rw [ite_eq_left ⟨hij, hr⟩]
  have hd : G.dist i j ≤ 2 := by
    have := SimpleGraph.dist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))
    simpa using this
  exact pow_le_pow_of_le_one hδ.1.le hδ.2.le hd

/-- PROVED. Auxiliary step. -/
theorem b_mono {G H : SimpleGraph V} (hGH : G ≤ H) (i j : V) : b δ G i j ≤ b δ H i j := by
  unfold b
  by_cases hg : i ≠ j ∧ G.Reachable i j
  · rw [ite_eq_left hg, ite_eq_left ⟨hg.1, hg.2.mono hGH⟩]
    exact pow_le_pow_of_le_one hδ.1.le hδ.2.le (hg.2.dist_anti hGH)
  · rw [ite_eq_right hg]
    split_ifs
    · exact pow_nonneg hδ.1.le _
    · exact le_rfl

/-- PROVED. Auxiliary step. -/
theorem b_isolated {G : SimpleGraph V} {i : V} (h : ∀ y, ¬ G.Adj i y) (j : V) :
    b δ G i j = 0 ∧ b δ G j i = 0 := by
  have key : ∀ y, i ≠ y → ¬ G.Reachable i y := by
    rintro y hy ⟨p⟩
    cases p with
    | nil => exact hy rfl
    | cons ha _ => exact h _ ha
  unfold b
  constructor
  · rw [ite_eq_right]; exact fun hh => key j hh.1 hh.2
  · rw [ite_eq_right]; exact fun hh => key j (Ne.symm hh.1) hh.2.symm

/-- PROVED. Auxiliary step: the pair bound behind the efficiency results. -/
theorem t_le (G : SimpleGraph V) (i j : V) :
    t δ c G i j ≤ (if G.Adj i j then δ - c - δ ^ 2 else 0) +
      (if i ≠ j ∧ G.Reachable i j then δ ^ 2 else 0) := by
  unfold t
  by_cases ha : G.Adj i j
  · rw [b_adj hδ ha, ite_eq_left ha, ite_eq_left ha, ite_eq_left ⟨G.ne_of_adj ha, ha.reachable⟩]
    linarith
  · rw [ite_eq_right ha, ite_eq_right ha, sub_zero, zero_add]
    by_cases hr : i ≠ j ∧ G.Reachable i j
    · rw [ite_eq_left hr]; exact b_le_sq hδ hr.1 ha
    · rw [ite_eq_right hr]; unfold b; rw [ite_eq_right hr]

end Benefit

/-! ### Values of the three candidate networks -/

/-- PROVED. Auxiliary step. -/
theorem sum_ne_const (i : V) (x : ℝ) :
    ∑ j, (if i ≠ j then x else 0) = (Fintype.card V - 1 : ℝ) * x := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have : univ.filter (fun j => i ≠ j) = univ.erase i := by ext j; simp [eq_comm]
  rw [this, card_erase_of_mem (mem_univ _), card_univ]
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨i⟩
  push_cast [this]
  ring

/-- PROVED. The complete network is worth `n (n - 1)(δ - c)`. -/
theorem value_top (hδ : 0 < δ ∧ δ < 1) :
    value δ c (⊤ : SimpleGraph V) = Fintype.card V * (Fintype.card V - 1) * (δ - c) := by
  have row : ∀ i, u δ c (⊤ : SimpleGraph V) i = (Fintype.card V - 1) * (δ - c) := by
    intro i
    rw [u, ← sum_ne_const i]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst h; simp [t, b]
    · have ha : (⊤ : SimpleGraph V).Adj i j := h
      rw [ite_eq_left h, t, b_adj hδ ha, ite_eq_left ha]
  simp only [value, row, Finset.sum_const, card_univ, nsmul_eq_mul]
  ring

/-- PROVED. The empty network is worth `0`. -/
theorem value_bot : value δ c (⊥ : SimpleGraph V) = 0 := by
  simp [value, u, t, b, SimpleGraph.reachable_bot]

/-- PROVED. Auxiliary step. -/
theorem t_star (hδ : 0 < δ ∧ δ < 1) (v₀ i j : V) :
    t δ c (star v₀) i j =
      if i = v₀ then (if i ≠ j then δ - c else 0)
      else (if i ≠ j then δ ^ 2 else 0) + (if j = v₀ then δ - c - δ ^ 2 else 0) := by
  by_cases hij : i = j
  · subst hij
    have : ¬ (star v₀).Adj i i := fun h => h.1 rfl
    by_cases hi : i = v₀ <;> simp [t, b, hi]
  have hij' : i ≠ j := hij
  by_cases hi : i = v₀
  · subst hi
    have ha : (star i).Adj i j := ⟨hij, Or.inl rfl⟩
    simp only [t, b_adj hδ ha, ite_eq_left ha, ite_eq_left hij', ↓reduceIte]
  · by_cases hj : j = v₀
    · subst hj
      have ha : (star j).Adj i j := ⟨hij, Or.inr rfl⟩
      simp only [t, b_adj hδ ha, ite_eq_left ha, ite_eq_right hi, ite_eq_left hij', ↓reduceIte]
      ring
    · have hna : ¬ (star v₀).Adj i j := fun h => by rcases h.2 with h | h <;> contradiction
      have h1 := b_le_sq hδ hij' hna (G := star v₀)
      have h2 := sq_le_b hδ hij' (w := v₀) (G := star v₀) ⟨hi, Or.inr rfl⟩ ⟨Ne.symm hj, Or.inl rfl⟩
      simp only [t, ite_eq_right hna, ite_eq_right hi, ite_eq_left hij', ite_eq_right hj]
      linarith

/-- PROVED. The star is worth `2(n - 1)(δ - c) + (n - 1)(n - 2) δ²`. -/
theorem value_star (hδ : 0 < δ ∧ δ < 1) (v₀ : V) :
    value δ c (star v₀) = 2 * (Fintype.card V - 1) * (δ - c) +
      (Fintype.card V - 1) * (Fintype.card V - 2) * δ ^ 2 := by
  have r0 : u δ c (star v₀) v₀ = (Fintype.card V - 1) * (δ - c) := by
    rw [u, ← sum_ne_const v₀]
    apply Finset.sum_congr rfl
    intro j _
    rw [t_star hδ, ite_eq_left rfl]
  have ri : ∀ i, i ≠ v₀ → u δ c (star v₀) i = (Fintype.card V - 1) * δ ^ 2 + (δ - c - δ ^ 2) := by
    intro i hi
    rw [u, ← sum_ne_const i]
    simp_rw [t_star hδ, ite_eq_right hi]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ v₀, ite_eq_left (mem_univ _)]
  rw [value, ← Finset.add_sum_erase _ _ (mem_univ v₀), r0,
    Finset.sum_congr rfl (fun i hi => ri i (Finset.ne_of_mem_erase hi)), Finset.sum_const,
    card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul]
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  push_cast [this]
  ring

/-! ### The general bound -/

/-- PROVED. Auxiliary step. -/
theorem sum_adj (G : SimpleGraph V) :
    ∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) = 2 * G.edgeSet.ncard := by
  have : ∀ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0) = G.degree i := by
    intro i
    rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
  simp_rw [this]
  have h := G.sum_degrees_eq_twice_card_edges
  have h2 : G.edgeFinset.card = G.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card']; rfl
  rw [← h2]
  exact_mod_cast h

/-- PROVED. Auxiliary step: `value G ≤ 2k(δ - c - δ²) + R δ²`, with `k` links and `R` connected
ordered pairs. -/
theorem value_le (hδ : 0 < δ ∧ δ < 1) (G : SimpleGraph V) :
    value δ c G ≤ 2 * G.edgeSet.ncard * (δ - c - δ ^ 2) + R G * δ ^ 2 := by
  calc value δ c G ≤ ∑ i, ∑ j, ((if G.Adj i j then δ - c - δ ^ 2 else 0) +
          (if i ≠ j ∧ G.Reachable i j then δ ^ 2 else 0)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => t_le hδ G i j
    _ = (∑ i, ∑ j, (if G.Adj i j then (1 : ℝ) else 0)) * (δ - c - δ ^ 2) +
          R G * δ ^ 2 := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        · apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
          split_ifs <;> simp
        · unfold R
          push_cast
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by rw [sum_adj]

/-- PROVED. If `c ≥ δ - δ²`, every network is worth at most `max 0 (value of the star)`. -/
theorem value_le_max (hδ : 0 < δ ∧ δ < 1) (hc : δ - δ ^ 2 ≤ c) (v₀ : V) (G : SimpleGraph V) :
    value δ c G ≤ max 0 (value δ c (star v₀)) := by
  rw [value_star hδ]
  have hv := value_le hδ (c := c) G
  set a := δ - c - δ ^ 2 with ha
  have ha0 : a ≤ 0 := by linarith
  have hR1 := R_le G
  have hR2 := R_le_card G
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
  set k := G.edgeSet.ncard
  set N := Fintype.card V
  have hR1' : (R G : ℝ) ≤ k * (k + 1) := by exact_mod_cast hR1
  have hR2' : (R G : ℝ) ≤ N * (N - 1) := by
    have : ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by push_cast [hn]; ring
    rw [← this]; exact_mod_cast hR2
  have hd : 0 ≤ δ ^ 2 := by positivity
  have hS : 2 * ((N : ℝ) - 1) * (δ - c) + ((N : ℝ) - 1) * ((N : ℝ) - 2) * δ ^ 2 =
      ((N : ℝ) - 1) * (2 * a + N * δ ^ 2) := by rw [ha]; ring
  rw [hS]
  rcases le_total (k : ℝ) ((N : ℝ) - 1) with hk | hk
  · -- few links: `value ≤ k (2a + N δ²)`
    have h1 : value δ c G ≤ (k : ℝ) * (2 * a + N * δ ^ 2) := by
      have : (R G : ℝ) * δ ^ 2 ≤ k * (k + 1) * δ ^ 2 := mul_le_mul_of_nonneg_right hR1' hd
      have : (k : ℝ) * (k + 1) * δ ^ 2 ≤ k * N * δ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hd
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); linarith
      nlinarith
    rcases le_total 0 (2 * a + N * δ ^ 2) with hp | hp
    · exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hk hp) (le_max_right _ _))
    · exact le_trans h1 (le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hp)
        (le_max_left _ _))
  · -- many links
    have : (R G : ℝ) * δ ^ 2 ≤ N * (N - 1) * δ ^ 2 := mul_le_mul_of_nonneg_right hR2' hd
    have : 2 * (k : ℝ) * a ≤ 2 * ((N : ℝ) - 1) * a := by nlinarith
    refine le_trans ?_ (le_max_right _ _)
    nlinarith

/-! ### Efficiency -/

/-- BRIDGE (Jackson & Wolinsky 1996 [verify: Proposition 1]). With at least three individuals, the
complete network is efficient iff `c ≤ δ - δ²`. -/
theorem efficient_top_iff (hδ : 0 < δ ∧ δ < 1) (h3 : 3 ≤ Fintype.card V) :
    Efficient δ c (⊤ : SimpleGraph V) ↔ c ≤ δ - δ ^ 2 := by
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hV
  constructor
  · intro h
    have h1 := h (star v₀)
    rw [value_star hδ, value_top hδ] at h1
    have hN : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast h3
    by_contra hc
    push Not at hc
    have : 0 < ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) * (c - (δ - δ ^ 2)) := by
      apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith
  · intro hc G
    have hd : 0 < δ ^ 2 := pow_pos hδ.1 2
    calc value δ c G ≤ ∑ i, ∑ j, (if i ≠ j then δ - c else 0) := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          have := t_le hδ (c := c) G i j
          by_cases ha : G.Adj i j
          · have hij := G.ne_of_adj ha
            rw [ite_eq_left ha, ite_eq_left ⟨hij, ha.reachable⟩] at this
            rw [ite_eq_left hij]; linarith
          · rw [ite_eq_right ha, zero_add] at this
            by_cases hij : i ≠ j
            · rw [ite_eq_left hij]
              have : t δ c G i j ≤ δ ^ 2 := by
                split_ifs at this <;> linarith
              linarith
            · rw [ite_eq_right hij]
              rwa [ite_eq_right (fun h => hij h.1)] at this
      _ = value δ c ⊤ := by
          rw [value_top hδ]
          simp_rw [sum_ne_const, Finset.sum_const, card_univ, nsmul_eq_mul]
          ring

/-- PROVED. Auxiliary step: when `c ≤ δ - δ²`, each ordered pair contributes at most what it
contributes in the complete network. -/
theorem t_le_top (hδ : 0 < δ ∧ δ < 1) (hc : c ≤ δ - δ ^ 2) (G : SimpleGraph V) (i j : V) :
    t δ c G i j ≤ if i ≠ j then δ - c else 0 := by
  have hd : 0 < δ ^ 2 := pow_pos hδ.1 2
  have := t_le hδ (c := c) G i j
  by_cases ha : G.Adj i j
  · have hij := G.ne_of_adj ha
    rw [ite_eq_left ha, ite_eq_left ⟨hij, ha.reachable⟩] at this
    rw [ite_eq_left hij]; linarith
  · rw [ite_eq_right ha, zero_add] at this
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij]
      have : t δ c G i j ≤ δ ^ 2 := by
        split_ifs at this <;> linarith
      linarith
    · rw [ite_eq_right hij]
      rwa [ite_eq_right (fun h => hij h.1)] at this

/-- BRIDGE (Jackson & Wolinsky 1996 [verify: Proposition 1]). If `c < δ - δ²`, the complete
network is the unique efficient network: every other network is worth strictly less. -/
theorem top_unique_efficient (hδ : 0 < δ ∧ δ < 1) (hc : c < δ - δ ^ 2) {G : SimpleGraph V}
    (hG : G ≠ ⊤) : value δ c G < value δ c (⊤ : SimpleGraph V) := by
  obtain ⟨i, j, hij, hna⟩ : ∃ i j, i ≠ j ∧ ¬ G.Adj i j := by
    by_contra h
    push Not at h
    exact hG (SimpleGraph.ext (funext fun i => funext fun j =>
      propext ⟨fun ha => G.ne_of_adj ha, fun hij => h i j hij⟩))
  have hd : 0 < δ ^ 2 := pow_pos hδ.1 2
  have key : value δ c G < ∑ a : V, ∑ b : V, (if a ≠ b then δ - c else 0) := by
    apply Finset.sum_lt_sum
    · intro a _; exact Finset.sum_le_sum fun b _ => t_le_top hδ hc.le G a b
    · refine ⟨i, mem_univ _, Finset.sum_lt_sum (fun b _ => t_le_top hδ hc.le G i b) ⟨j, mem_univ _, ?_⟩⟩
      rw [ite_eq_left hij]
      unfold t
      rw [ite_eq_right hna, sub_zero]
      have := b_le_sq hδ hij hna
      linarith
  calc value δ c G < _ := key
    _ = value δ c (⊤ : SimpleGraph V) := by
        rw [value_top hδ]
        simp_rw [sum_ne_const, Finset.sum_const, card_univ, nsmul_eq_mul]
        ring

/-- BRIDGE (Jackson & Wolinsky 1996 [verify: Proposition 1]). With at least three individuals, the
star is efficient iff `δ - δ² ≤ c ≤ δ + (n - 2) δ² / 2`. -/
theorem efficient_star_iff (hδ : 0 < δ ∧ δ < 1) (h3 : 3 ≤ Fintype.card V) (v₀ : V) :
    Efficient δ c (star v₀) ↔
      δ - δ ^ 2 ≤ c ∧ c ≤ δ + (Fintype.card V - 2) * δ ^ 2 / 2 := by
  have hN : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast h3
  constructor
  · intro h
    have h1 := h ⊤
    have h2 := h ⊥
    rw [value_star hδ, value_top hδ] at h1
    rw [value_star hδ, value_bot] at h2
    constructor
    · by_contra hc
      push Not at hc
      have : 0 < ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) * ((δ - δ ^ 2) - c) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      nlinarith
    · have hpos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
      have : 0 ≤ ((Fintype.card V : ℝ) - 1) * (2 * (δ - c) + ((Fintype.card V : ℝ) - 2) * δ ^ 2) := by
        nlinarith
      have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ ((Fintype.card V : ℝ) - 1) *
        (2 * (δ - c) + ((Fintype.card V : ℝ) - 2) * δ ^ 2)) hpos
      linarith
  · rintro ⟨hc1, hc2⟩ G
    have := value_le_max hδ hc1 v₀ G
    have hS : 0 ≤ value δ c (star v₀) := by
      rw [value_star hδ]
      have : 0 ≤ 2 * (δ - c) + ((Fintype.card V : ℝ) - 2) * δ ^ 2 := by linarith
      nlinarith
    rwa [max_eq_right hS] at this

/-- BRIDGE (Jackson & Wolinsky 1996 [verify: Proposition 1]). With at least three individuals, the
empty network is efficient iff `c ≥ δ + (n - 2) δ² / 2`. -/
theorem efficient_bot_iff (hδ : 0 < δ ∧ δ < 1) (h3 : 3 ≤ Fintype.card V) :
    Efficient δ c (⊥ : SimpleGraph V) ↔ δ + (Fintype.card V - 2) * δ ^ 2 / 2 ≤ c := by
  have hN : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast h3
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hV
  constructor
  · intro h
    have h1 := h (star v₀)
    rw [value_star hδ, value_bot] at h1
    by_contra hc
    push Not at hc
    have : 0 < ((Fintype.card V : ℝ) - 1) * (2 * (δ - c) + ((Fintype.card V : ℝ) - 2) * δ ^ 2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith
  · intro hc G
    have hd : 0 < δ ^ 2 := pow_pos hδ.1 2
    have hc1 : δ - δ ^ 2 ≤ c := by nlinarith
    have := value_le_max hδ hc1 v₀ G
    have hS : value δ c (star v₀) ≤ 0 := by
      rw [value_star hδ]
      have : 2 * (δ - c) + ((Fintype.card V : ℝ) - 2) * δ ^ 2 ≤ 0 := by linarith
      nlinarith
    rw [max_eq_left hS] at this
    rw [value_bot]; exact this


/-! ### Pairwise stability -/

/-- PROVED. Auxiliary step. -/
theorem addE_comm (G : SimpleGraph V) (i j : V) : addE G i j = addE G j i := by
  unfold addE; rw [SimpleGraph.edge_comm]

/-- PROVED. Auxiliary step. -/
theorem delE_comm (G : SimpleGraph V) (i j : V) : delE G i j = delE G j i := by
  unfold delE; rw [Sym2.eq_swap]

/-- PROVED. Auxiliary step: if `c < δ - δ²`, two unlinked individuals both strictly gain by
linking. -/
theorem u_addE_gt (hδ : 0 < δ ∧ δ < 1) (hc : c < δ - δ ^ 2) {G : SimpleGraph V} {i j : V}
    (hij : i ≠ j) (hna : ¬ G.Adj i j) : u δ c G i < u δ c (addE G i j) i := by
  have hle : G ≤ addE G i j := le_sup_left
  apply Finset.sum_lt_sum
  · intro l _
    by_cases hl : l = j
    · subst hl
      have ha : (addE G i l).Adj i l := (addE_adj hij).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      unfold t
      rw [ite_eq_right hna, ite_eq_left ha, b_adj hδ ha]
      have := b_le_sq hδ hij hna
      linarith
    · have hiff : (addE G i j).Adj i l ↔ G.Adj i l := by
        rw [addE_adj hij]
        constructor
        · rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
          · exact h
          · exact absurd h hl
          · exact absurd h hij
        · exact Or.inl
      unfold t
      have := b_mono hδ hle i l
      by_cases ha : G.Adj i l
      · rw [ite_eq_left ha, ite_eq_left (hiff.mpr ha)]; linarith
      · rw [ite_eq_right ha, ite_eq_right (mt hiff.mp ha)]; linarith
  · refine ⟨j, mem_univ _, ?_⟩
    have ha : (addE G i j).Adj i j := (addE_adj hij).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    unfold t
    rw [ite_eq_right hna, ite_eq_left ha, b_adj hδ ha]
    have := b_le_sq hδ hij hna
    linarith

/-- BRIDGE (Jackson & Wolinsky 1996 [verify: Proposition 2]). If `c < δ - δ²`, the complete network
is the unique pairwise stable network. -/
theorem pairwiseStable_iff_top (hδ : 0 < δ ∧ δ < 1) (hc : c < δ - δ ^ 2) (G : SimpleGraph V) :
    PairwiseStable δ c G ↔ G = ⊤ := by
  constructor
  · intro hps
    by_contra hne
    obtain ⟨i, j, hij, hna⟩ : ∃ i j, i ≠ j ∧ ¬ G.Adj i j := by
      by_contra h
      push Not at h
      exact hne (SimpleGraph.ext (funext fun i => funext fun j =>
        propext ⟨fun ha => G.ne_of_adj ha, fun hij => h i j hij⟩))
    have h1 := u_addE_gt hδ hc hij hna
    have h2 := u_addE_gt hδ hc (Ne.symm hij) (fun h => hna h.symm)
    rw [← addE_comm] at h2
    exact absurd (hps.2 i j hij hna h1) (not_lt.mpr h2.le)
  · rintro rfl
    refine ⟨?_, fun i j hij hna => absurd (show (⊤ : SimpleGraph V).Adj i j from hij) hna⟩
    -- cutting a link of the complete network never pays
    have key : ∀ i j : V, i ≠ j → u δ c (delE ⊤ i j) i ≤ u δ c ⊤ i := by
      intro i j hij
      apply Finset.sum_le_sum
      intro l _
      by_cases hl : l = j
      · subst hl
        have hna : ¬ (delE ⊤ i l).Adj i l := by rw [delE_adj]; simp
        have ha : (⊤ : SimpleGraph V).Adj i l := hij
        unfold t
        rw [ite_eq_right hna, ite_eq_left ha, b_adj hδ ha]
        have := b_le_sq hδ hij hna
        linarith
      · by_cases hil : i = l
        · subst hil; simp [t, b]
        · have ha : (⊤ : SimpleGraph V).Adj i l := hil
          have ha' : (delE ⊤ i j).Adj i l := by
            rw [delE_adj]
            refine ⟨ha, ?_⟩
            rintro (⟨-, h⟩ | ⟨h, -⟩)
            · exact hl h
            · exact hij h
          unfold t
          rw [ite_eq_left ha, ite_eq_left ha', b_adj hδ ha, b_adj hδ ha']
    intro i j hij
    exact ⟨key i j hij, by rw [delE_comm]; exact key j i (Ne.symm hij)⟩

/-- PROVED. Auxiliary step: in the star, the centre's payoff drops by exactly `δ - c` when it
cuts a leaf. -/
theorem u_star_center_cut (hδ : 0 < δ ∧ δ < 1) {v₀ ℓ : V} (hℓ : ℓ ≠ v₀) :
    u δ c (star v₀) v₀ - u δ c (delE (star v₀) v₀ ℓ) v₀ = δ - c := by
  have hiso : ∀ y, ¬ (delE (star v₀) v₀ ℓ).Adj ℓ y := by
    intro y h
    rw [delE_adj] at h
    obtain ⟨⟨hne, h1 | h1⟩, h2⟩ := h
    · exact hℓ h1
    · exact h2 (Or.inr ⟨rfl, h1⟩)
  unfold u
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ℓ]
  · have ha : (star v₀).Adj v₀ ℓ := ⟨Ne.symm hℓ, Or.inl rfl⟩
    have hna : ¬ (delE (star v₀) v₀ ℓ).Adj v₀ ℓ := fun h => hiso v₀ h.symm
    unfold t
    rw [ite_eq_left ha, ite_eq_right hna, b_adj hδ ha, (b_isolated hδ hiso v₀).2]
    ring
  · intro l _ hl
    by_cases h0 : l = v₀
    · subst h0; simp [t, b]
    · have ha : (star v₀).Adj v₀ l := ⟨Ne.symm h0, Or.inl rfl⟩
      have ha' : (delE (star v₀) v₀ ℓ).Adj v₀ l := by
        rw [delE_adj]
        refine ⟨ha, ?_⟩
        rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact hl h
        · exact hℓ h.symm
      unfold t
      rw [ite_eq_left ha, ite_eq_left ha', b_adj hδ ha, b_adj hδ ha']
      ring
  · intro h; exact absurd (mem_univ ℓ) h

/-- BRIDGE (Jackson & Wolinsky 1996 [verify: Proposition 2]). With at least three individuals,
the star is pairwise stable iff `δ - δ² ≤ c ≤ δ`. -/
theorem star_pairwiseStable_iff (hδ : 0 < δ ∧ δ < 1) (h3 : 3 ≤ Fintype.card V) (v₀ : V) :
    PairwiseStable δ c (star v₀) ↔ δ - δ ^ 2 ≤ c ∧ c ≤ δ := by
  -- two distinct leaves
  obtain ⟨ℓ, hℓ, m, hm, hℓm⟩ : ∃ ℓ ∈ univ.erase v₀, ∃ m ∈ univ.erase v₀, ℓ ≠ m := by
    apply Finset.one_lt_card.mp
    rw [card_erase_of_mem (mem_univ _), card_univ]; omega
  have hℓ0 : ℓ ≠ v₀ := ne_of_mem_erase hℓ
  have hm0 : m ≠ v₀ := ne_of_mem_erase hm
  have hnaℓm : ¬ (star v₀).Adj ℓ m := fun h => by rcases h.2 with h | h <;> contradiction
  constructor
  · intro hps
    constructor
    · by_contra hc
      push Not at hc
      have := (pairwiseStable_iff_top hδ hc (star v₀)).mp hps
      apply hnaℓm
      rw [this]; exact hℓm
    · have ha : (star v₀).Adj v₀ ℓ := ⟨Ne.symm hℓ0, Or.inl rfl⟩
      have := (hps.1 v₀ ℓ ha).1
      have := u_star_center_cut (c := c) hδ hℓ0
      linarith
  · rintro ⟨hc1, hc2⟩
    have hd := pow_pos hδ.1 2
    -- cutting: the centre's side
    have center : ∀ l, l ≠ v₀ → u δ c (delE (star v₀) v₀ l) v₀ ≤ u δ c (star v₀) v₀ := by
      intro l hl
      have := u_star_center_cut (c := c) hδ hl
      linarith
    -- cutting: the leaf's side
    have leaf : ∀ l, l ≠ v₀ → u δ c (delE (star v₀) v₀ l) l ≤ u δ c (star v₀) l := by
      intro l hl
      have hiso : ∀ y, ¬ (delE (star v₀) v₀ l).Adj l y := by
        intro y h
        rw [delE_adj] at h
        obtain ⟨⟨hne, h1 | h1⟩, h2⟩ := h
        · exact hl h1
        · exact h2 (Or.inr ⟨rfl, h1⟩)
      apply Finset.sum_le_sum
      intro y _
      have e1 : t δ c (delE (star v₀) v₀ l) l y = 0 := by
        unfold t; rw [ite_eq_right (hiso y), (b_isolated hδ hiso y).1]; ring
      rw [e1, t_star hδ, ite_eq_right hl]
      have : (0 : ℝ) ≤ δ - c := by linarith
      split_ifs with h1 h2 <;> first | linarith | (exfalso; apply hl; simp_all)
    refine ⟨?_, ?_⟩
    · intro i j hij
      rcases hij.2 with rfl | rfl
      · exact ⟨center j (Ne.symm hij.1), leaf j (Ne.symm hij.1)⟩
      · rw [delE_comm]
        exact ⟨leaf i hij.1, center i hij.1⟩
    · intro i j hij hna hgain
      exfalso
      have hi0 : i ≠ v₀ := fun h => hna ⟨hij, Or.inl h⟩
      have hj0 : j ≠ v₀ := fun h => hna ⟨hij, Or.inr h⟩
      refine absurd hgain (not_lt.mpr (Finset.sum_le_sum fun l _ => ?_))
      rw [t_star hδ, ite_eq_right hi0]
      by_cases hl : l = j
      · subst hl
        have ha : (addE (star v₀) i l).Adj i l := (addE_adj hij).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        unfold t
        rw [ite_eq_left ha, b_adj hδ ha, ite_eq_left hij, ite_eq_right hj0]
        linarith
      · by_cases hl0 : l = v₀
        · subst hl0
          have ha : (star l).Adj i l := ⟨hi0, Or.inr rfl⟩
          have ha' : (addE (star l) i j).Adj i l := (addE_adj hij).mpr (Or.inl ha)
          unfold t
          rw [ite_eq_left ha', b_adj hδ ha', ite_eq_left hi0, ite_eq_left (rfl : l = l)]
          linarith
        · by_cases hil : i = l
          · subst hil; simp [t, b, hl0]
          · have hna' : ¬ (addE (star v₀) i j).Adj i l := by
              rw [addE_adj hij]
              rintro (h | ⟨-, h⟩ | ⟨h, -⟩)
              · rcases h.2 with h | h <;> contradiction
              · exact hl h
              · exact hij h
            unfold t
            rw [ite_eq_right hna', ite_eq_left hil, ite_eq_right hl0]
            have := b_le_sq hδ hil hna'
            linarith

/-- PROVED-WEAKER (Jackson & Wolinsky 1996, for the star only). The star is efficient but not
pairwise stable exactly on `δ < c ≤ δ + (n - 2) δ² / 2`. The source's statement is about every
efficient network; uniqueness of the efficient network is not formalised. -/
theorem star_efficient_not_stable_iff (hδ : 0 < δ ∧ δ < 1) (h3 : 3 ≤ Fintype.card V) (v₀ : V) :
    (Efficient δ c (star v₀) ∧ ¬ PairwiseStable δ c (star v₀)) ↔
      δ < c ∧ c ≤ δ + (Fintype.card V - 2) * δ ^ 2 / 2 := by
  rw [efficient_star_iff hδ h3, star_pairwiseStable_iff hδ h3]
  have hd := pow_pos hδ.1 2
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    by_contra h
    push Not at h
    exact h3 ⟨h1, h⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by linarith, h2⟩, fun h => by linarith [h.2]⟩

end

end Unification.Signalling.GameTheory.Connections

#print axioms Unification.Signalling.GameTheory.Connections.R_le
#print axioms Unification.Signalling.GameTheory.Connections.value_le_max
#print axioms Unification.Signalling.GameTheory.Connections.efficient_top_iff
#print axioms Unification.Signalling.GameTheory.Connections.top_unique_efficient
#print axioms Unification.Signalling.GameTheory.Connections.efficient_star_iff
#print axioms Unification.Signalling.GameTheory.Connections.efficient_bot_iff
#print axioms Unification.Signalling.GameTheory.Connections.pairwiseStable_iff_top
#print axioms Unification.Signalling.GameTheory.Connections.u_star_center_cut
#print axioms Unification.Signalling.GameTheory.Connections.star_pairwiseStable_iff
#print axioms Unification.Signalling.GameTheory.Connections.star_efficient_not_stable_iff
#print axioms Unification.Signalling.GameTheory.Connections.value_star
#print axioms Unification.Signalling.GameTheory.Connections.value_top
