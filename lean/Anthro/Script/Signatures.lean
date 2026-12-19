/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Anthro.KinshipAlgebra.Sections

/-!
# Signatures: record patterns that can be found without knowing the script

A **record** is a list `l : List α` over an unknown sign alphabet `α`. Nobody knows what the
signs mean, and nobody knows which sign label in a transcription stands for which sign value in a
reader's head. A **relabelling** is a bijection of the alphabet, `σ : Equiv.Perm α`, or more
generally an equivalence `e : α ≃ β`; it acts on records by `List.map`.

A **key-free observable** is a predicate or statistic on records that every relabelling leaves
unchanged (`KeyFree`, `KeyFreeStat`). These are exactly the observations a reader who does not
know the key can make (`keyIndependent_iff_keyFree`): if the reading is `key ∘ record` and the
verdict on the reading must not depend on which key is right, the verdict is relabelling
invariant. This is the formal reason a calendar could be found in a script nobody reads: a
lunar cycle is a statement about which positions carry the *same* sign, not about what any sign
means.

Readers are individuals: a key is what one reader holds. Groups of signs enter only as cells of
a colouring (`TwoRegime`) or as the orbit of a successor map (`SectionCycle`).

## Results

Closure (all PROVED):

* `KeyFree.and`, `KeyFree.or`, `KeyFree.not`, `KeyFree.iInter`, `KeyFree.iUnion`: key-free
  predicates are closed under the Boolean operations and under quantifiers over parameters that
  are not signs (lengths, periods).
* `KeyFreeStat.comp`, `KeyFreeStat.pred`: post-composing a key-free statistic with any map
  keeps it key-free.
* `KeyFree.comp_equivariant`: pre-composing with a record map that commutes with relabelling
  (`Equivariant`: `reverse`, `take n`, `drop n`, ...) keeps it key-free.
* `canon_map`, `keyFreeStat_canon`: the first-occurrence form of a record is key-free, so every
  function of it is. `tools/script_signatures.py` computes every score on this form.

Key independence (PROVED):

* `keyFree_of_keyIndependent`, `recordVerdict_keyFree`, `keyIndependent_of_keyFree`,
  `keyIndependent_iff_keyFree`.

Structural templates, each a predicate on `List α` with its invariance under every equivalence
`α ≃ β` proved (`*_map_iff`) and hence key-free (`*_keyFree`). The 42 category each comes from is
named in its docstring; `docs/SCRIPT.md` § Signatures has the table.

* (a) `Periodic`, `Cycle`, `Calendar`: a repeating block of length `p`, optionally with one
  intercalated cell. `Periodic.drop_prefix`: after one block the record restarts.
* (b) `Chain`, `HasChain`: a genealogy-style chain `n₀ L n₁ L n₂ …` with one linker sign and
  distinct names. `chain_length`, `chain_count_linker`, `chain_count_name`,
  `chain_linker_freq` (`length ≤ 3 · count L` once there are two names) and
  `chain_linker_most_frequent` (three names or more: the linker is strictly the commonest sign).
* (c) `Slot`, `SlotFormula`: two blocks of a record that differ in exactly one position.
* (d) `Reciprocal`, `pairCount`, `Balanced`: `A·B` matched by `B·A`.
* (e) `Seasons`, `TwoRegime`: a colouring of the signs into two disjoint sets under which the
  record splits into long alternating segments.
* (f) `SectionCycle`: the record follows an injective successor map of order `p`.
  `SectionCycle.periodic`: such a record is a calendar of period `p`.
  `kariera_descent_sectionCycle`: a record that follows Kariera patrilineal descent is a section
  cycle of order 2.

What any particular record says is THESIS and stays out of the statements.
-/

namespace Unification.Anthro.Script.Signatures

open List

universe u v w

/-! ## Key-free observables -/

section KeyFree

variable {α : Type u} {γ : Type v} {δ : Type w}

/-- **Key-free predicate**: every relabelling of the alphabet leaves the verdict unchanged. -/
def KeyFree (P : List α → Prop) : Prop :=
  ∀ (σ : Equiv.Perm α) (l : List α), P (l.map σ) ↔ P l

/-- **Key-free statistic**: every relabelling of the alphabet leaves the value unchanged. -/
def KeyFreeStat (F : List α → γ) : Prop :=
  ∀ (σ : Equiv.Perm α) (l : List α), F (l.map σ) = F l

/-- A record map that commutes with relabelling. -/
def Equivariant (g : List α → List α) : Prop :=
  ∀ (σ : Equiv.Perm α) (l : List α), g (l.map σ) = (g l).map σ

theorem keyFree_const (p : Prop) : KeyFree (fun _ : List α => p) :=
  fun _ _ => Iff.rfl

theorem KeyFree.and {P Q : List α → Prop} (hP : KeyFree P) (hQ : KeyFree Q) :
    KeyFree (fun l => P l ∧ Q l) :=
  fun σ l => and_congr (hP σ l) (hQ σ l)

theorem KeyFree.or {P Q : List α → Prop} (hP : KeyFree P) (hQ : KeyFree Q) :
    KeyFree (fun l => P l ∨ Q l) :=
  fun σ l => or_congr (hP σ l) (hQ σ l)

theorem KeyFree.not {P : List α → Prop} (hP : KeyFree P) : KeyFree (fun l => ¬ P l) :=
  fun σ l => not_congr (hP σ l)

/-- Quantifying over a parameter that is not a sign (a period, a length) keeps key-freeness. -/
theorem KeyFree.iInter {ι : Sort*} {P : ι → List α → Prop} (hP : ∀ i, KeyFree (P i)) :
    KeyFree (fun l => ∀ i, P i l) :=
  fun σ l => forall_congr' fun i => hP i σ l

theorem KeyFree.iUnion {ι : Sort*} {P : ι → List α → Prop} (hP : ∀ i, KeyFree (P i)) :
    KeyFree (fun l => ∃ i, P i l) :=
  fun σ l => exists_congr fun i => hP i σ l

/-- Any function of a key-free statistic is key-free. -/
theorem KeyFreeStat.comp {F : List α → γ} (hF : KeyFreeStat F) (h : γ → δ) :
    KeyFreeStat (h ∘ F) :=
  fun σ l => by simp only [Function.comp_apply, hF σ l]

/-- A threshold or set-membership test on a key-free statistic is a key-free predicate. -/
theorem KeyFreeStat.pred {F : List α → γ} (hF : KeyFreeStat F) (S : Set γ) :
    KeyFree (fun l => F l ∈ S) :=
  fun σ l => by
    show F (l.map σ) ∈ S ↔ F l ∈ S
    rw [hF σ l]

/-- A key-free predicate composed with a relabelling-equivariant record map is key-free. -/
theorem KeyFree.comp_equivariant {P : List α → Prop} {g : List α → List α} (hP : KeyFree P)
    (hg : Equivariant g) : KeyFree (P ∘ g) :=
  fun σ l => by simp only [Function.comp_apply, hg σ l, hP σ (g l)]

/-- A key-free statistic composed with a relabelling-equivariant record map is key-free. -/
theorem KeyFreeStat.comp_equivariant {F : List α → γ} {g : List α → List α}
    (hF : KeyFreeStat F) (hg : Equivariant g) : KeyFreeStat (F ∘ g) :=
  fun σ l => by simp only [Function.comp_apply, hg σ l, hF σ (g l)]

theorem equivariant_reverse : Equivariant (List.reverse : List α → List α) :=
  fun _ _ => (List.map_reverse ..).symm

theorem equivariant_take (n : ℕ) : Equivariant (List.take n : List α → List α) :=
  fun _ _ => (List.map_take ..).symm

theorem equivariant_drop (n : ℕ) : Equivariant (List.drop n : List α → List α) :=
  fun _ _ => (List.map_drop ..).symm

theorem keyFreeStat_length : KeyFreeStat (List.length : List α → ℕ) :=
  fun _ _ => List.length_map ..

/-- The **first-occurrence form** of a record: each sign replaced by the position of its first
occurrence. Two records that differ by a relabelling have the same form. -/
def canon [DecidableEq α] (l : List α) : List ℕ :=
  l.map fun a => l.idxOf a

theorem idxOf_map_of_injective {β : Type v} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (a : α) (l : List α) : (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, hf.eq_iff, ih]

/-- **The first-occurrence form is key-free**, for any equivalence of alphabets. -/
theorem canon_map {β : Type v} [DecidableEq α] [DecidableEq β] (e : α ≃ β) (l : List α) :
    canon (l.map e) = canon l := by
  unfold canon
  rw [List.map_map]
  refine List.map_congr_left fun a _ => ?_
  exact idxOf_map_of_injective e.injective a l

/-- Every function of the first-occurrence form is a key-free statistic. -/
theorem keyFreeStat_canon [DecidableEq α] (G : List ℕ → γ) : KeyFreeStat (G ∘ canon (α := α)) :=
  fun σ l => by simp only [Function.comp_apply, canon_map]

end KeyFree

/-! ## Key independence: why only key-free patterns can be found -/

section KeyIndependence

variable {α : Type u} {M : Type v}

/-- A verdict `D` on readings (lists of meanings) is **key-independent** on records over `α`
when, for every record, every two keys give the same verdict on the reading `key ∘ record`. -/
def KeyIndependent (D : List M → Prop) (α : Type u) : Prop :=
  ∀ (l : List α) (k k' : α ≃ M), D (l.map k) ↔ D (l.map k')

/-- **A key-independent verdict is relabelling-invariant on readings.** -/
theorem keyFree_of_keyIndependent {D : List M → Prop} (h : KeyIndependent D α) (k₀ : α ≃ M) :
    KeyFree D := by
  intro τ m
  have h₁ : m.map τ = (m.map k₀.symm).map (k₀.trans τ) := by
    simp [List.map_map, Function.comp_def]
  have h₂ : m = (m.map k₀.symm).map k₀ := by
    simp [List.map_map, Function.comp_def]
  rw [h₁]
  conv_rhs => rw [h₂]
  exact h _ _ _

/-- **The verdict a reader can compute from the record alone is key-free.** If the reading is
`k₀ ∘ record` for an unknown key and the verdict may not depend on which key is right, the
induced verdict on records is invariant under every relabelling. -/
theorem recordVerdict_keyFree {D : List M → Prop} (h : KeyIndependent D α) (k₀ : α ≃ M) :
    KeyFree (fun l : List α => D (l.map k₀)) := by
  intro σ l
  show D ((l.map σ).map k₀) ↔ D (l.map k₀)
  have : (l.map σ).map k₀ = l.map (σ.trans k₀) := by
    simp [List.map_map, Function.comp_def]
  rw [this]
  exact h l _ _

/-- Conversely, a key-free verdict on readings gives the same answer under every key. -/
theorem keyIndependent_of_keyFree {D : List M → Prop} (hD : KeyFree D) : KeyIndependent D α := by
  intro l k k'
  have : l.map k = (l.map k').map (k'.symm.trans k) := by
    simp [List.map_map, Function.comp_def]
  rw [this]
  exact hD _ _

/-- **Key-independent ⇔ key-free**, whenever some key exists. -/
theorem keyIndependent_iff_keyFree {D : List M → Prop} (k₀ : α ≃ M) :
    KeyIndependent D α ↔ KeyFree D :=
  ⟨fun h => keyFree_of_keyIndependent h k₀, keyIndependent_of_keyFree⟩

end KeyIndependence

/-! ## Templates -/

section Templates

variable {α β : Type u}

/-- Invariance from one direction: if a property passes forward along every equivalence, it is
preserved and reflected by each. -/
theorem map_iff_of_forward {P : ∀ {γ : Type u}, List γ → Prop}
    (h : ∀ {γ δ : Type u} (e : γ ≃ δ) (l : List γ), P l → P (l.map e)) (e : α ≃ β)
    (l : List α) : P (l.map e) ↔ P l := by
  refine ⟨fun hl => ?_, h e l⟩
  have := h e.symm _ hl
  simpa [List.map_map, Function.comp_def] using this

/-! ### (a) Cycle / calendar -/

/-- **Period `p`**: each cell equals the cell `p` places before it. -/
def Periodic (p : ℕ) (l : List α) : Prop :=
  ∀ (i : ℕ) (h : i + p < l.length), l[i + p] = l[i]

/-- **Cycle** (template a). 42 has no calendar module; the nearest categories are cyclic
circulation (`docs/GIFTS.md`, `Anthro.Gifts.Kula`: `necklace_visits_once`, each valuable is held by
each partner once in every `n` steps, so the holder sequence has period `n`) and the seasonal
round (`docs/PLEISTOCENE.md`, `Anthro.Pleistocene.SeasonalSnapshot`). The cited case is the
Mamari lunar sequence (Barthel 1958; Guy 1990) [verify]. A block of length `p > 0` that repeats
at least once (`2p` cells or more). -/
def Cycle (p : ℕ) (l : List α) : Prop :=
  0 < p ∧ 2 * p ≤ l.length ∧ Periodic p l

/-- **Calendar**: a cycle, or a cycle with one extra cell inserted somewhere (intercalation, as
when a thirteenth month is added to a twelve-month year). -/
def Calendar (p : ℕ) (l : List α) : Prop :=
  Cycle p l ∨ ∃ (u : List α) (x : α) (v : List α), l = u ++ x :: v ∧ Cycle p (u ++ v)

theorem Periodic.map {p : ℕ} {l : List α} (f : α → β) (h : Periodic p l) :
    Periodic p (l.map f) := by
  intro i hi
  simp only [List.getElem_map]
  rw [h i (by simpa using hi)]

theorem Cycle.map {p : ℕ} {l : List α} (f : α → β) (h : Cycle p l) : Cycle p (l.map f) :=
  ⟨h.1, by simpa using h.2.1, h.2.2.map f⟩

theorem Calendar.map {p : ℕ} {l : List α} (f : α → β) (h : Calendar p l) :
    Calendar p (l.map f) := by
  rcases h with h | ⟨u, x, v, rfl, hc⟩
  · exact Or.inl (h.map f)
  · refine Or.inr ⟨u.map f, f x, v.map f, by simp, ?_⟩
    simpa using hc.map f

theorem periodic_map_iff {p : ℕ} (e : α ≃ β) (l : List α) :
    Periodic p (l.map e) ↔ Periodic p l :=
  map_iff_of_forward (P := Periodic p) (fun e _ h => h.map e) e l

theorem cycle_map_iff {p : ℕ} (e : α ≃ β) (l : List α) : Cycle p (l.map e) ↔ Cycle p l :=
  map_iff_of_forward (P := Cycle p) (fun e _ h => h.map e) e l

theorem calendar_map_iff {p : ℕ} (e : α ≃ β) (l : List α) :
    Calendar p (l.map e) ↔ Calendar p l :=
  map_iff_of_forward (P := Calendar p) (fun e _ h => h.map e) e l

theorem calendar_keyFree (p : ℕ) : KeyFree (Calendar (α := α) p) :=
  fun σ l => calendar_map_iff σ l

/-- Some period `p ≥ p₀` gives a calendar: key-free, by `KeyFree.iUnion`. -/
theorem hasCalendar_keyFree (p₀ : ℕ) :
    KeyFree (fun l : List α => ∃ p, p₀ ≤ p ∧ Calendar p l) :=
  KeyFree.iUnion fun p => (keyFree_const _).and (calendar_keyFree p)

/-- **After one block the record restarts**: a record of period `p` with its first block
removed is a prefix of the record. -/
theorem Periodic.drop_prefix {p : ℕ} {l : List α} (h : Periodic p l) : l.drop p <+: l := by
  rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp) fun i h₁ _ => ?_
  simp only [List.getElem_drop, List.getElem_take, Nat.add_comm p i]
  exact h i (by simp at h₁; omega)

/-! ### (b) Chain / genealogy -/

theorem map_intersperse (f : α → β) (s : α) (l : List α) :
    (l.intersperse s).map f = (l.map f).intersperse (f s) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t =>
      simp only [List.intersperse_cons_cons, List.map_cons]
      rw [ih, List.map_cons]

/-- **Chain** (template b, category: descent and lineage, `docs/KINSHIP_ALGEBRA.md`, where
descent is a map on classes and lineages are labels; inheritance along a line,
`docs/PROPERTY.md`, `Anthro.Property.Inheritance`): the record is
`n₀ L n₁ L … L n_{k-1}` for one linker sign `L` and pairwise distinct names `nᵢ ≠ L`, as in a
genealogy read "A son of B, B son of C". Butinov and Knorozov (1957) read a passage of the Small
Santiago tablet (text G, verso) as a genealogy of this kind [verify]. -/
def Chain (L : α) (l : List α) : Prop :=
  ∃ names : List α, names.Nodup ∧ L ∉ names ∧ l = names.intersperse L

/-- The record contains a chain of at least `k` names. -/
def HasChain (k : ℕ) (l : List α) : Prop :=
  ∃ (L : α) (names : List α), names.Nodup ∧ L ∉ names ∧ k ≤ names.length ∧
    names.intersperse L <:+: l

theorem Chain.map {L : α} {l : List α} (e : α ≃ β) (h : Chain L l) : Chain (e L) (l.map e) := by
  obtain ⟨names, hnd, hL, rfl⟩ := h
  refine ⟨names.map e, hnd.map e.injective, ?_, map_intersperse _ _ _⟩
  simpa [e.injective.eq_iff] using hL

theorem chain_map_iff {L : α} (e : α ≃ β) (l : List α) : Chain (e L) (l.map e) ↔ Chain L l := by
  refine ⟨fun h => ?_, Chain.map e⟩
  simpa [List.map_map, Function.comp_def] using h.map e.symm

theorem HasChain.map {k : ℕ} {l : List α} (e : α ≃ β) (h : HasChain k l) :
    HasChain k (l.map e) := by
  obtain ⟨L, names, hnd, hL, hk, hi⟩ := h
  refine ⟨e L, names.map e, hnd.map e.injective, by simpa [e.injective.eq_iff] using hL,
    by simpa using hk, ?_⟩
  rw [← map_intersperse]
  exact hi.map e

theorem hasChain_map_iff {k : ℕ} (e : α ≃ β) (l : List α) :
    HasChain k (l.map e) ↔ HasChain k l :=
  map_iff_of_forward (P := HasChain k) (fun e _ h => h.map e) e l

theorem hasChain_keyFree (k : ℕ) : KeyFree (HasChain (α := α) k) :=
  fun σ l => hasChain_map_iff σ l

/-- A chain of `k ≥ 1` names has `2k - 1` cells. -/
theorem chain_length {L : α} {names : List α} (hne : names ≠ []) :
    (names.intersperse L).length + 1 = 2 * names.length := by
  have : 0 < names.length := List.length_pos_iff.2 hne
  simp; omega

theorem count_intersperse [DecidableEq α] {L : α} {names : List α} (hL : L ∉ names) :
    (names.intersperse L).count L = names.length - 1 := by
  induction names with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.intersperse_singleton, List.count_singleton', List.length_singleton]
      simp only [List.mem_singleton] at hL
      simp [Ne.symm hL]
    | cons b t =>
      simp only [List.mem_cons, not_or] at hL
      rw [List.intersperse_cons_cons, List.count_cons, List.count_cons_self,
        ih (by simp [hL.2.1, hL.2.2])]
      simp [Ne.symm hL.1]

/-- **The linker fills `k - 1` cells** of a chain of `k` names. -/
theorem chain_count_linker [DecidableEq α] {L : α} {l : List α} {names : List α}
    (hL : L ∉ names) (hl : l = names.intersperse L) : l.count L = names.length - 1 := by
  rw [hl, count_intersperse hL]

theorem count_intersperse_of_ne [DecidableEq α] {L a : α} (hne : a ≠ L) (names : List α) :
    (names.intersperse L).count a = names.count a := by
  induction names with
  | nil => simp
  | cons x t ih =>
    cases t with
    | nil => simp
    | cons y t =>
      rw [List.intersperse_cons_cons, List.count_cons, List.count_cons, ih]
      simp [List.count_cons, Ne.symm hne]

/-- **Every name occurs at most once** in a chain. -/
theorem chain_count_name [DecidableEq α] {L a : α} {names : List α} (hnd : names.Nodup)
    (hne : a ≠ L) : (names.intersperse L).count a ≤ 1 := by
  rw [count_intersperse_of_ne hne]
  exact List.nodup_iff_count_le_one.1 hnd a

/-- **Lower bound on the linker's frequency.** In a chain of `k ≥ 2` names the linker fills at
least a third of the cells: `length ≤ 3 · count L` (exactly `k - 1` of `2k - 1`). -/
theorem chain_linker_freq [DecidableEq α] {L : α} {names : List α} (hL : L ∉ names)
    (hk : 2 ≤ names.length) :
    (names.intersperse L).length ≤ 3 * (names.intersperse L).count L := by
  rw [count_intersperse hL]
  simp; omega

/-- **The linker is strictly the commonest sign** in a chain of at least three names. -/
theorem chain_linker_most_frequent [DecidableEq α] {L a : α} {names : List α}
    (hnd : names.Nodup) (hL : L ∉ names) (hk : 3 ≤ names.length) (hne : a ≠ L) :
    (names.intersperse L).count a < (names.intersperse L).count L := by
  have h₁ := chain_count_name (L := L) hnd hne
  rw [count_intersperse hL]
  omega

/-! ### (c) Formula with slot / chant -/

/-- Two blocks that are equal except in exactly one position. -/
def Slot (u v : List α) : Prop :=
  ∃ (a b : List α) (x y : α), x ≠ y ∧ u = a ++ x :: b ∧ v = a ++ y :: b

/-- **Slot formula** (template c, category: a shared ritual formula as a code,
`docs/RITUAL.md` §4, `Anthro.Ritual.RitualReach`; parallel passages,
`Anthro.Script.Unicity.parallelKeys`): the record contains
two blocks with a common frame of at least `m` cells that differ in exactly one position. -/
def SlotFormula (m : ℕ) (l : List α) : Prop :=
  ∃ (a b : List α) (x y : α), x ≠ y ∧ m ≤ a.length + b.length ∧
    (a ++ x :: b) <:+: l ∧ (a ++ y :: b) <:+: l

theorem Slot.symm {u v : List α} (h : Slot u v) : Slot v u := by
  obtain ⟨a, b, x, y, hxy, rfl, rfl⟩ := h
  exact ⟨a, b, y, x, Ne.symm hxy, rfl, rfl⟩

theorem Slot.length_eq {u v : List α} (h : Slot u v) : u.length = v.length := by
  obtain ⟨a, b, x, y, -, rfl, rfl⟩ := h
  simp

theorem Slot.ne {u v : List α} (h : Slot u v) : u ≠ v := by
  obtain ⟨a, b, x, y, hxy, rfl, rfl⟩ := h
  intro h
  exact hxy (List.cons.inj (List.append_cancel_left h)).1

theorem Slot.map {u v : List α} (e : α ≃ β) (h : Slot u v) : Slot (u.map e) (v.map e) := by
  obtain ⟨a, b, x, y, hxy, rfl, rfl⟩ := h
  exact ⟨a.map e, b.map e, e x, e y, e.injective.ne hxy, by simp, by simp⟩

theorem SlotFormula.map {m : ℕ} {l : List α} (e : α ≃ β) (h : SlotFormula m l) :
    SlotFormula m (l.map e) := by
  obtain ⟨a, b, x, y, hxy, hm, h₁, h₂⟩ := h
  refine ⟨a.map e, b.map e, e x, e y, e.injective.ne hxy, by simpa using hm, ?_, ?_⟩
  · simpa using h₁.map e
  · simpa using h₂.map e

theorem slotFormula_map_iff {m : ℕ} (e : α ≃ β) (l : List α) :
    SlotFormula m (l.map e) ↔ SlotFormula m l :=
  map_iff_of_forward (P := SlotFormula m) (fun e _ h => h.map e) e l

theorem slotFormula_keyFree (m : ℕ) : KeyFree (SlotFormula (α := α) m) :=
  fun σ l => slotFormula_map_iff σ l

/-! ### (d) Reciprocal pairs / gift exchange -/

/-- **Reciprocal pair** (template d, category: gift and counter-gift, `docs/GIFTS.md`,
`Anthro.Gifts.GiftExchange` (`equal_returns_close`) and `Anthro.Gifts.Kula`
(`two_way_on_each_edge`)): two distinct signs that occur both as `A·B` and as `B·A`. -/
def Reciprocal (A B : α) (l : List α) : Prop :=
  A ≠ B ∧ [A, B] <:+: l ∧ [B, A] <:+: l

/-- The record contains some reciprocal pair. -/
def HasReciprocal (l : List α) : Prop :=
  ∃ A B : α, Reciprocal A B l

theorem Reciprocal.symm {A B : α} {l : List α} (h : Reciprocal A B l) : Reciprocal B A l :=
  ⟨Ne.symm h.1, h.2.2, h.2.1⟩

theorem Reciprocal.map {A B : α} {l : List α} (e : α ≃ β) (h : Reciprocal A B l) :
    Reciprocal (e A) (e B) (l.map e) :=
  ⟨e.injective.ne h.1, by simpa using h.2.1.map e, by simpa using h.2.2.map e⟩

theorem hasReciprocal_map_iff (e : α ≃ β) (l : List α) :
    HasReciprocal (l.map e) ↔ HasReciprocal l :=
  map_iff_of_forward (P := HasReciprocal)
    (fun e _ ⟨A, B, h⟩ => ⟨e A, e B, h.map e⟩) e l

theorem hasReciprocal_keyFree : KeyFree (HasReciprocal (α := α)) :=
  fun σ l => hasReciprocal_map_iff σ l

/-- Number of times `A` is immediately followed by `B`. -/
def pairCount [DecidableEq α] (A B : α) (l : List α) : ℕ :=
  (l.zip l.tail).count (A, B)

/-- **Balanced exchange**: `A·B` occurs exactly as often as `B·A`. -/
def Balanced [DecidableEq α] (A B : α) (l : List α) : Prop :=
  pairCount A B l = pairCount B A l

theorem pairCount_map [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A B : α) (l : List α) :
    pairCount (e A) (e B) (l.map e) = pairCount A B l := by
  unfold pairCount
  rw [← List.map_tail, List.zip_map]
  exact List.count_map_of_injective _ _ (e.injective.prodMap e.injective) (A, B)

theorem balanced_map_iff [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A B : α) (l : List α) :
    Balanced (e A) (e B) (l.map e) ↔ Balanced A B l := by
  unfold Balanced
  rw [pairCount_map, pairCount_map]

/-- Having a balanced pair of distinct signs that actually occur next to each other is
key-free. -/
theorem keyFree_balanced [DecidableEq α] :
    KeyFree (fun l : List α => ∃ A B, A ≠ B ∧ 0 < pairCount A B l ∧ Balanced A B l) := by
  intro σ l
  constructor
  · rintro ⟨A, B, hAB, hpos, hbal⟩
    refine ⟨σ.symm A, σ.symm B, σ.symm.injective.ne hAB, ?_, ?_⟩
    · rw [← pairCount_map σ]; simpa using hpos
    · rw [← balanced_map_iff σ]; simpa using hbal
  · rintro ⟨A, B, hAB, hpos, hbal⟩
    exact ⟨σ A, σ B, σ.injective.ne hAB, by rwa [pairCount_map],
      (balanced_map_iff σ A B l).2 hbal⟩

/-! ### (e) Two-regime alternation -/

/-- **Seasons** on a Boolean pattern: it splits into at least `k` segments of at least `m`
cells each, each segment constant, neighbouring segments different. -/
def Seasons (m k : ℕ) (b : List Bool) : Prop :=
  ∃ segs : List (List Bool), b = segs.flatten ∧ k ≤ segs.length ∧
    (∀ s ∈ segs, m ≤ s.length ∧ ∀ x ∈ s, ∀ y ∈ s, x = y) ∧
    segs.IsChain (fun s t => ∀ x ∈ s, ∀ y ∈ t, x ≠ y)

/-- **Two-regime alternation** (template e, category: seasonal switching between two social
forms, `docs/GRAEBER_WENGROW.md` §2, `FortyTwo.GraeberWengrow.DawnOfEverything.SeasonalSwitching`;
also `Anthro.Pleistocene.SeasonalSnapshot`): some colouring `c` of the signs into two disjoint
sets `c⁻¹ true`, `c⁻¹ false` makes the regime pattern `l.map c` satisfy `Q`. With
`Q = Seasons m k`, `m ≥ 1`, `k ≥ 3`, the record leaves one regime and returns to it. -/
def TwoRegime (Q : List Bool → Prop) (l : List α) : Prop :=
  ∃ c : α → Bool, Q (l.map c)

theorem twoRegime_map_iff (Q : List Bool → Prop) (e : α ≃ β) (l : List α) :
    TwoRegime Q (l.map e) ↔ TwoRegime Q l := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨c ∘ e, by simpa [List.map_map] using h⟩
  · rintro ⟨c, h⟩
    refine ⟨c ∘ e.symm, ?_⟩
    simpa [List.map_map, Function.comp_def] using h

theorem twoRegime_keyFree (Q : List Bool → Prop) : KeyFree (TwoRegime (α := α) Q) :=
  fun σ l => twoRegime_map_iff Q σ l

theorem seasonal_keyFree (m k : ℕ) : KeyFree (TwoRegime (α := α) (Seasons m k)) :=
  twoRegime_keyFree _

/-! ### (f) Section-system cycle -/

/-- **Section cycle** (template f, category: section and subsection systems,
`docs/KINSHIP_ALGEBRA.md`, `Anthro.KinshipAlgebra.Sections`): the record follows an injective
successor map `f` (`l[i+1] = f l[i]`), and `f` has order dividing `p` on the signs used. A
patriline or matriline written as a list of sections has this form. -/
def SectionCycle (p : ℕ) (l : List α) : Prop :=
  ∃ f : α → α, Function.Injective f ∧ (∀ a ∈ l, f^[p] a = a) ∧
    l.IsChain (fun a b => b = f a)

theorem SectionCycle.map {p : ℕ} {l : List α} (e : α ≃ β) (h : SectionCycle p l) :
    SectionCycle p (l.map e) := by
  obtain ⟨f, hf, hp, hc⟩ := h
  have hsc : Function.Semiconj e f (e ∘ f ∘ e.symm) := fun x => by simp
  refine ⟨e ∘ f ∘ e.symm, e.injective.comp (hf.comp e.symm.injective), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    rw [← hsc.iterate_right p a, hp a ha]
  · rw [List.isChain_map]
    exact hc.imp fun a b hab => by simp [hab]

theorem sectionCycle_map_iff {p : ℕ} (e : α ≃ β) (l : List α) :
    SectionCycle p (l.map e) ↔ SectionCycle p l :=
  map_iff_of_forward (P := SectionCycle p) (fun e _ h => h.map e) e l

theorem sectionCycle_keyFree (p : ℕ) : KeyFree (SectionCycle (α := α) p) :=
  fun σ l => sectionCycle_map_iff σ l

/-- Along a record that follows `f`, the cell `n` places on is `f` iterated `n` times. -/
theorem getElem_add_of_isChain {f : α → α} {l : List α}
    (hc : l.IsChain (fun a b => b = f a)) (i n : ℕ) (h : i + n < l.length) :
    l[i + n] = f^[n] (l[i]'(by omega)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih (by omega)]
    exact List.isChain_iff_getElem.1 hc (i + n) (by omega)

/-- **A section cycle of order `p` is a calendar of period `p`.** -/
theorem SectionCycle.periodic {p : ℕ} {l : List α} (h : SectionCycle p l) : Periodic p l := by
  obtain ⟨f, -, hp, hc⟩ := h
  intro i hi
  rw [getElem_add_of_isChain hc i p hi]
  exact hp _ (List.getElem_mem _)

open Unification.Anthro.KinshipAlgebra.Sections in
/-- ILLUSTRATION: a record of sections that follows Kariera patrilineal descent `kariera_c`
from one generation to the next is a section cycle of order 2 (the patriline alternates between
two sections). -/
theorem kariera_descent_sectionCycle {l : List (Fin 4)}
    (h : l.IsChain (fun a b => b = kariera_c a)) : SectionCycle 2 l := by
  refine ⟨kariera_c, kariera_c.injective, fun a _ => ?_, h⟩
  have : ∀ x : Fin 4, kariera_c (kariera_c x) = x := by decide
  simpa using this a

end Templates

end Unification.Anthro.Script.Signatures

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
