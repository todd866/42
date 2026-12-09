/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Segmentary opposition: who sides with whom in a lineage tree

E. E. Evans-Pritchard (1940), *The Nuer: A Description of the Modes of Livelihood and Political Institutions of a
Nilotic People*, Oxford: Clarendon Press; M. D. Sahlins (1961),
"The segmentary lineage: an organization of predatory expansion", *American Anthropologist*
63(2):322–345, doi 10.1525/aa.1961.63.2.02a00050. Persons belong to nested lineage segments. In a quarrel between two
persons, each person who descends from the segment of one party, at the level just below the two
parties' closest shared ancestor, takes that party's side; everyone else stays out. Against
outsiders, the whole segment at the level of the shared ancestor turns out.

## Model

A `Lineage P V` gives, for each person `x : P` and generation `k`, the node `anc k x : V` that is
`x`'s ancestor `k` generations up (`anc 0 x` is `x`'s own position). Nesting: persons who share
their `k`-th ancestor share every older one. `group L k x` is the set of persons who share `x`'s
`k`-th ancestor: the segment that turns out with `x` at level `k`.

## Results (general tree)

* `group_mono`, `card_group_mono`: segments are non-decreasing (as sets and in size) in the
  level of the shared ancestor.
* `split_level_iff`: if `x`, `y` differ at level `j` and agree at `j+1`, they agree exactly at
  levels `≥ j+1` (`j+1` is their closest shared ancestor).
* `sides_disjoint`, `sides_subset`, `alliance_card`: in their quarrel the two sides are the
  segments `group L j x` and `group L j y`; they are disjoint, both lie inside the shared
  segment, and the persons mobilised number exactly `#(group L j x) + #(group L j y)`.

## Results (uniform tree: `D` generations, `b` children per node)

* `card_uniform_group`: the level-`k` segment has exactly `b^k` persons (`k ≤ D`).
* `uniform_quarrel`: two persons whose closest shared ancestor is `j+1` generations up each
  have `b^j` persons on their side, including the principal, `2·b^j` in all.
* `uniform_coalition_strictMono`: for `b ≥ 2` and `k < l ≤ D`, the level-`l` segment is
  strictly larger than the level-`k` segment (`b^k < b^l`). Which segment a person raises in a
  given quarrel is `alliance_card`; the apex segment (`k = D`) is everyone (`uniform_apex`).

The tree counts are PROVED. Sahlins's reading, that this mobilisation pattern suits predatory
expansion against non-lineage groups, is THESIS.
-/

namespace Unification.Anthro.Legibility.Segmentary

open Finset

/-- A lineage: the ancestor of each person at each generation, nested. -/
structure Lineage (P V : Type*) where
  /-- `anc k x`: `x`'s ancestor `k` generations up. -/
  anc : ℕ → P → V
  /-- Sharing the `k`-th ancestor implies sharing the `(k+1)`-th. -/
  nested : ∀ k x y, anc k x = anc k y → anc (k + 1) x = anc (k + 1) y

variable {P V : Type*} [Fintype P] [DecidableEq V]

/-- The level-`k` segment of `x`: persons sharing `x`'s `k`-th ancestor. -/
def group (L : Lineage P V) (k : ℕ) (x : P) : Finset P :=
  univ.filter fun y => L.anc k y = L.anc k x

theorem mem_group {L : Lineage P V} {k : ℕ} {x y : P} :
    y ∈ group L k x ↔ L.anc k y = L.anc k x := by simp [group]

theorem self_mem_group (L : Lineage P V) (k : ℕ) (x : P) : x ∈ group L k x := mem_group.2 rfl

omit [Fintype P] [DecidableEq V] in
/-- Agreement at one level persists at every higher level. -/
theorem anc_eq_of_le (L : Lineage P V) {x y : P} {k l : ℕ} (hkl : k ≤ l)
    (h : L.anc k x = L.anc k y) : L.anc l x = L.anc l y := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact L.nested _ _ _ ih

/-- **Segments are non-decreasing in the level of the shared ancestor.** -/
theorem group_mono (L : Lineage P V) (x : P) : Monotone fun k => group L k x := by
  intro k l hkl y hy
  exact mem_group.2 (anc_eq_of_le L hkl (mem_group.1 hy))

theorem card_group_mono (L : Lineage P V) (x : P) : Monotone fun k => #(group L k x) :=
  fun _ _ hkl => card_le_card (group_mono L x hkl)

omit [Fintype P] [DecidableEq V] in
/-- **Closest shared ancestor.** If `x` and `y` differ at level `j` and agree at `j+1`, they agree
at level `k` iff `k ≥ j+1`. -/
theorem split_level_iff (L : Lineage P V) {x y : P} {j : ℕ}
    (hsplit : L.anc j x ≠ L.anc j y) (hjoin : L.anc (j + 1) x = L.anc (j + 1) y) (k : ℕ) :
    L.anc k x = L.anc k y ↔ j + 1 ≤ k := by
  constructor
  · intro h
    by_contra hk
    exact hsplit (anc_eq_of_le L (by omega) h)
  · intro hk
    exact anc_eq_of_le L hk hjoin

/-- The two sides of a quarrel split at level `j` are disjoint. -/
theorem sides_disjoint (L : Lineage P V) {x y : P} {j : ℕ} (hsplit : L.anc j x ≠ L.anc j y) :
    Disjoint (group L j x) (group L j y) := by
  rw [disjoint_left]
  intro z hx hy
  exact hsplit ((mem_group.1 hx).symm.trans (mem_group.1 hy))

variable [DecidableEq P]

/-- Both sides lie inside the segment of the closest shared ancestor; nobody outside it joins. -/
theorem sides_subset (L : Lineage P V) {x y : P} {j : ℕ}
    (hjoin : L.anc (j + 1) x = L.anc (j + 1) y) :
    group L j x ∪ group L j y ⊆ group L (j + 1) x := by
  intro z hz
  rcases mem_union.1 hz with h | h
  · exact group_mono L x (Nat.le_succ j) h
  · exact mem_group.2 ((L.nested _ _ _ (mem_group.1 h)).trans hjoin.symm)

/-- **Exact alliance size**: the persons mobilised in the quarrel number
`#(group L j x) + #(group L j y)`, at most the shared segment. -/
theorem alliance_card (L : Lineage P V) {x y : P} {j : ℕ}
    (hsplit : L.anc j x ≠ L.anc j y) (hjoin : L.anc (j + 1) x = L.anc (j + 1) y) :
    #(group L j x ∪ group L j y) = #(group L j x) + #(group L j y) ∧
      #(group L j x) + #(group L j y) ≤ #(group L (j + 1) x) := by
  have hc := card_union_of_disjoint (sides_disjoint L hsplit)
  exact ⟨hc, hc ▸ card_le_card (sides_subset L hjoin)⟩

/-! ## The uniform tree -/

variable {D b : ℕ}

/-- Uniform tree with `D` generations and `b` children per node. A person is an address
`x : Fin D → Fin b` (`x i` is the branch taken `i` generations up); the `k`-th ancestor keeps the
branches at generations `≥ k`. -/
def uniform (D b : ℕ) : Lineage (Fin D → Fin b) (Fin D → Option (Fin b)) where
  anc k x i := if k ≤ i.val then some (x i) else none
  nested k x y h := by
    funext i
    have := congrFun h i
    by_cases hi : k + 1 ≤ i.val
    · have hk : k ≤ i.val := by omega
      simp only [hi, hk, ↓reduceIte] at this ⊢
      exact this
    · simp only [hi, ↓reduceIte]

/-- **Segment sizes in the uniform tree**: `b^k` persons at level `k ≤ D`. -/
theorem card_uniform_group {k : ℕ} (hk : k ≤ D) (x : Fin D → Fin b) :
    #(group (uniform D b) k x) = b ^ k := by
  classical
  have hpi : group (uniform D b) k x =
      Fintype.piFinset fun i : Fin D => if k ≤ i.val then {x i} else univ := by
    ext y
    simp only [group, uniform, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
    refine forall_congr' fun i => ?_
    split_ifs <;> simp
  rw [hpi, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun i : Fin D => if k ≤ i.val then 1 else b) (by
    intro i _; split_ifs <;> simp)]
  rw [prod_ite, prod_const_one, one_mul, prod_const]
  simp only [not_le]
  rw [Fin.card_filter_val_lt, min_eq_right hk]

/-- **A quarrel in the uniform tree**: if `x` and `y`'s closest shared ancestor is `j+1`
generations up (`j+1 ≤ D`), each side has exactly `b^j` persons and `2·b^j` are mobilised. -/
theorem uniform_quarrel {j : ℕ} (hj : j + 1 ≤ D) {x y : Fin D → Fin b}
    (hsplit : (uniform D b).anc j x ≠ (uniform D b).anc j y)
    (hjoin : (uniform D b).anc (j + 1) x = (uniform D b).anc (j + 1) y) :
    #(group (uniform D b) j x) = b ^ j ∧ #(group (uniform D b) j y) = b ^ j ∧
      #(group (uniform D b) j x ∪ group (uniform D b) j y) = 2 * b ^ j := by
  have hx := card_uniform_group (b := b) (by omega : j ≤ D) x
  have hy := card_uniform_group (b := b) (by omega : j ≤ D) y
  refine ⟨hx, hy, ?_⟩
  rw [(alliance_card (uniform D b) hsplit hjoin).1, hx, hy]
  ring

/-- **Segment size strictly increases with the level in the uniform tree**: for `b ≥ 2`,
`k < l ≤ D` gives a strictly larger segment (`b^k < b^l`). -/
theorem uniform_coalition_strictMono (hb : 2 ≤ b) {k l : ℕ} (hkl : k < l) (hl : l ≤ D)
    (x : Fin D → Fin b) :
    #(group (uniform D b) k x) < #(group (uniform D b) l x) := by
  rw [card_uniform_group (by omega) x, card_uniform_group hl x]
  exact Nat.pow_lt_pow_right (by omega) hkl

/-- The split hypotheses are satisfiable: with `b ≥ 2` and `D ≥ 1`, two persons can differ at
level `0` and share their parent. -/
theorem uniform_split_exists (hb : 2 ≤ b) (hD : 1 ≤ D) :
    ∃ x y : Fin D → Fin b, (uniform D b).anc 0 x ≠ (uniform D b).anc 0 y ∧
      (uniform D b).anc 1 x = (uniform D b).anc 1 y := by
  refine ⟨fun _ => ⟨0, by omega⟩, fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
    ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, by omega⟩
    simp [uniform] at this
  · funext i
    by_cases hi : 1 ≤ i.val
    · have : i.val ≠ 0 := by omega
      simp [uniform, hi, this]
    · simp [uniform, hi]

/-- At the apex (`k = D`) the segment is the whole tribe. -/
theorem uniform_apex (x : Fin D → Fin b) : group (uniform D b) D x = univ := by
  ext y
  simp only [mem_univ, iff_true]
  refine mem_group.2 (funext fun i => ?_)
  have : ¬ D ≤ i.val := by omega
  simp only [uniform, this, ↓reduceIte]

end Unification.Anthro.Legibility.Segmentary


open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
