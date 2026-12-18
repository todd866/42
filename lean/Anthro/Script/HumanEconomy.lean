/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Human economy: a register of persons, and the record signature it leaves

Graeber (*Debt*, 2011, ch. 6) calls a **human economy** one in which "social currencies" serve to
arrange, mark and rearrange relations between people: marriages, blood debts, the giving of
persons. These currencies do not buy people, and a person is owed only another person. 42
already formalises *Debt*'s three moral principles (`FortyTwo.GraeberWengrow.Debt`). This module
adds the human-economy register and asks what a record of such a register looks like to a reader
who cannot read the signs.

## Results

Debt in persons (PROVED; the model is a DEFINITION):

* `Transfer`, `personBalance`: a ledger of transfers between two parties, of persons or of goods.
  The balance counts persons only.
* `personBalance_goods`: goods leave the person balance unchanged.
* `abs_balance_le_persons`: a list of transfers changes the person balance by at most its number
  of person transfers.
* `closing_needs_persons`: **closing a person debt of size `b` takes at least `|b|` person
  transfers**, whatever goods change hands.

The register and its record (PROVED):

* `register r ps`: the record of a register of pairs `ps`, written unit by unit as `a r b`.
* `leftOf r`, `rightOf r`: the signs immediately before and after each occurrence of `r`.
* `leftOf_register`, `rightOf_register`: if the relation sign is not a party, the signs before
  `r` are the first parties and the signs after it are the second parties.
* `RoleSplit r l`: no sign occurs both immediately before and immediately after `r`.
* `register_roleSplit`: **a register between two disjoint classes (wife-givers and wife-takers,
  killers and killed, creditors and debtors) has a role split around its relation sign.**
* `leftOf_map`, `rightOf_map`, `roleSplit_map_iff`, `roleSplit_keyFree`: the role split is
  invariant under every relabelling of the alphabet, so a reader who does not know the key can
  test for it.

What any rongorongo text records is THESIS and stays out of the statements. `docs/SCRIPT.md` §7
gives the corpus tests and their labels.
-/

namespace Unification.Anthro.Script.HumanEconomy

open List

/-! ## Debt in persons -/

section Ledger

variable {G : Type*}

/-- A transfer between two parties: a person, or goods of some amount. -/
inductive Transfer (G : Type*)
  | person (giver taker : G)
  | goods (giver taker : G) (amount : ℕ)

variable [DecidableEq G]

/-- Effect of one transfer on the person balance of `g` towards `h`. A person given by `g` to
`h` counts `+1`, a person given by `h` to `g` counts `-1`, and goods count `0`. -/
def Transfer.personEffect (g h : G) : Transfer G → ℤ
  | .person a b => (if a = g ∧ b = h then 1 else 0) - (if a = h ∧ b = g then 1 else 0)
  | .goods _ _ _ => 0

/-- Whether a transfer moves a person. -/
def Transfer.isPerson : Transfer G → Bool
  | .person _ _ => true
  | .goods _ _ _ => false

/-- The person balance of `g` towards `h` after a list of transfers. -/
def personBalance (g h : G) (L : List (Transfer G)) : ℤ :=
  (L.map (Transfer.personEffect g h)).sum

/-- Number of person transfers in a list. -/
def personCount (L : List (Transfer G)) : ℕ :=
  (L.filter Transfer.isPerson).length

theorem personEffect_abs_le (g h : G) (t : Transfer G) :
    |t.personEffect g h| ≤ if t.isPerson then 1 else 0 := by
  cases t with
  | person a b =>
    simp only [Transfer.personEffect, Transfer.isPerson, ite_true]
    split_ifs <;> norm_num
  | goods a b n => simp [Transfer.personEffect, Transfer.isPerson]

/-- Goods leave the person balance unchanged. -/
theorem personBalance_goods (g h : G) (L : List (Transfer G))
    (hL : ∀ t ∈ L, t.isPerson = false) : personBalance g h L = 0 := by
  induction L with
  | nil => simp [personBalance]
  | cons t L ih =>
    have ht := hL t (by simp)
    have hrest : personBalance g h L = 0 := ih (fun t' ht' => hL t' (by simp [ht']))
    cases t with
    | person a b => simp [Transfer.isPerson] at ht
    | goods a b n =>
      simp only [personBalance, map_cons, sum_cons, Transfer.personEffect, zero_add]
      exact hrest

/-- A list of transfers changes the person balance by at most its number of person transfers. -/
theorem abs_balance_le_persons (g h : G) (L : List (Transfer G)) :
    |personBalance g h L| ≤ personCount L := by
  induction L with
  | nil => simp [personBalance, personCount]
  | cons t L ih =>
    have ht := personEffect_abs_le g h t
    simp only [personBalance, map_cons, sum_cons] at ih ⊢
    have hc : (personCount (t :: L) : ℤ) = (if t.isPerson then 1 else 0) + personCount L := by
      cases t <;> simp [personCount, Transfer.isPerson, filter_cons]; ring
    rw [hc]
    calc |t.personEffect g h + (L.map (Transfer.personEffect g h)).sum|
        ≤ |t.personEffect g h| + |(L.map (Transfer.personEffect g h)).sum| := abs_add_le _ _
      _ ≤ _ := by
        have : (0 : ℤ) ≤ 1 := by norm_num
        split_ifs at ht ⊢ <;> linarith

/-- **Closing a person debt takes persons.** If a ledger stands at person balance `b` and a
further list of transfers brings it to zero, that list holds at least `|b|` person transfers.
Goods of any amount do not reduce the count. -/
theorem closing_needs_persons (g h : G) (L C : List (Transfer G))
    (hclose : personBalance g h (L ++ C) = 0) :
    |personBalance g h L| ≤ personCount C := by
  have hsplit : personBalance g h (L ++ C) = personBalance g h L + personBalance g h C := by
    simp [personBalance, map_append, sum_append]
  have hC := abs_balance_le_persons g h C
  have : personBalance g h L = - personBalance g h C := by linarith
  rw [this, abs_neg]
  exact hC

end Ledger

/-! ## The register and its record -/

section Register

variable {α β : Type*}

/-- The record of a register: each pair `(a, b)` written as the unit `a r b`. -/
def register (r : α) (ps : List (α × α)) : List α :=
  (ps.map fun p => [p.1, r, p.2]).flatten

theorem register_cons (r : α) (p : α × α) (ps : List (α × α)) :
    register r (p :: ps) = p.1 :: r :: p.2 :: register r ps := by
  simp [register]

variable [DecidableEq α] [DecidableEq β]

/-- The signs immediately before each occurrence of `r`. -/
def leftOf (r : α) : List α → List α
  | a :: b :: t => (if b = r then [a] else []) ++ leftOf r (b :: t)
  | _ => []

/-- The signs immediately after each occurrence of `r`. -/
def rightOf (r : α) : List α → List α
  | a :: b :: t => (if a = r then [b] else []) ++ rightOf r (b :: t)
  | _ => []

/-- No sign occurs both immediately before and immediately after `r`. -/
def RoleSplit (r : α) (l : List α) : Prop :=
  ∀ x, x ∈ leftOf r l → x ∉ rightOf r l

/-- Parties of a register that differ from the relation sign. -/
def Clean (r : α) (ps : List (α × α)) : Prop :=
  ∀ p ∈ ps, p.1 ≠ r ∧ p.2 ≠ r

theorem leftOf_cons_register {r x : α} (_hx : x ≠ r) {ps : List (α × α)} (hps : Clean r ps) :
    leftOf r (x :: register r ps) = leftOf r (register r ps) := by
  cases ps with
  | nil => simp [register, leftOf]
  | cons p ps =>
    have hp := (hps p (by simp)).1
    rw [register_cons]
    simp [leftOf, hp]

theorem rightOf_cons_register {r x : α} (hx : x ≠ r) {ps : List (α × α)} :
    rightOf r (x :: register r ps) = rightOf r (register r ps) := by
  cases ps with
  | nil => simp [register, rightOf]
  | cons p ps =>
    rw [register_cons]
    simp [rightOf, hx]

/-- In a clean register, the signs before the relation sign are the first parties. -/
theorem leftOf_register {r : α} {ps : List (α × α)} (hps : Clean r ps) :
    leftOf r (register r ps) = ps.map Prod.fst := by
  induction ps with
  | nil => simp [register, leftOf]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hrest : Clean r ps := fun q hq => hps q (by simp [hq])
    rw [register_cons]
    simp only [leftOf, ite_true, singleton_append, map_cons, cons.injEq, true_and]
    simp only [hp.2, ite_false, nil_append]
    rw [leftOf_cons_register hp.2 hrest, ih hrest]

/-- In a clean register, the signs after the relation sign are the second parties. -/
theorem rightOf_register {r : α} {ps : List (α × α)} (hps : Clean r ps) :
    rightOf r (register r ps) = ps.map Prod.snd := by
  induction ps with
  | nil => simp [register, rightOf]
  | cons p ps ih =>
    have hp := hps p (by simp)
    have hrest : Clean r ps := fun q hq => hps q (by simp [hq])
    rw [register_cons]
    simp only [rightOf, hp.1, ite_false, nil_append, ite_true, singleton_append, map_cons]
    rw [rightOf_cons_register hp.2, ih hrest]

/-- **A register between two disjoint classes has a role split.** If every first party lies in
`A`, every second party lies in `B`, `A` and `B` are disjoint, and the relation sign is no
party, then no sign stands both before and after the relation sign. -/
theorem register_roleSplit {r : α} {ps : List (α × α)} {A B : Set α} (hAB : Disjoint A B)
    (hA : ∀ p ∈ ps, p.1 ∈ A) (hB : ∀ p ∈ ps, p.2 ∈ B) (hps : Clean r ps) :
    RoleSplit r (register r ps) := by
  intro x hxl hxr
  rw [leftOf_register hps] at hxl
  rw [rightOf_register hps] at hxr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hxl
  obtain ⟨q, hq, hpq⟩ := List.mem_map.1 hxr
  have h1 : p.1 ∈ A := hA p hp
  have h2 : p.1 ∈ B := hpq ▸ hB q hq
  exact Set.disjoint_left.1 hAB h1 h2

theorem leftOf_map (e : α ≃ β) (r : α) : ∀ l : List α,
    leftOf (e r) (l.map e) = (leftOf r l).map e
  | [] => by simp [leftOf]
  | [a] => by simp [leftOf]
  | a :: b :: t => by
    have ih := leftOf_map e r (b :: t)
    simp only [map_cons] at ih ⊢
    simp only [leftOf, map_append, ih, e.apply_eq_iff_eq]
    split_ifs <;> simp

theorem rightOf_map (e : α ≃ β) (r : α) : ∀ l : List α,
    rightOf (e r) (l.map e) = (rightOf r l).map e
  | [] => by simp [rightOf]
  | [a] => by simp [rightOf]
  | a :: b :: t => by
    have ih := rightOf_map e r (b :: t)
    simp only [map_cons] at ih ⊢
    simp only [rightOf, map_append, ih, e.apply_eq_iff_eq]
    split_ifs <;> simp

/-- The role split does not depend on the key: relabelling the alphabet preserves it. -/
theorem roleSplit_map_iff (e : α ≃ β) (r : α) (l : List α) :
    RoleSplit (e r) (l.map e) ↔ RoleSplit r l := by
  simp only [RoleSplit, leftOf_map, rightOf_map]
  constructor
  · intro h x hl hr
    exact h (e x) (List.mem_map_of_mem hl) (List.mem_map_of_mem hr)
  · intro h y hl hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hl
    obtain ⟨x', hx', hxx'⟩ := List.mem_map.1 hr
    rw [e.apply_eq_iff_eq] at hxx'
    exact h x hx (hxx' ▸ hx')

/-- **Key-freeness.** For every relabelling `σ`, the record has a role split around some sign iff
its relabelling does. -/
theorem roleSplit_keyFree (σ : Equiv.Perm α) (l : List α) :
    (∃ r, RoleSplit r (l.map σ)) ↔ ∃ r, RoleSplit r l := by
  constructor
  · rintro ⟨r, h⟩
    refine ⟨σ.symm r, ?_⟩
    rw [← roleSplit_map_iff σ]
    simpa using h
  · rintro ⟨r, h⟩
    exact ⟨σ r, (roleSplit_map_iff σ r l).2 h⟩

end Register

end Unification.Anthro.Script.HumanEconomy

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
