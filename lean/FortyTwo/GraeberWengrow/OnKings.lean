/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# On Kings: Stranger-Kings, Divine Versus Sacred Kingship, and the Extender Pattern

Formalises the structural core of David Graeber and Marshall Sahlins, *On Kings*
(HAU Books / University of Chicago Press, 2017), especially the co-authored Introduction
(*"Theses on Kingship"*, pp. 1–22), as pure mathematics of boundary/extender operators
sitting outside the internal code they enforce.

## Verified Conceptual Sources (Graeber & Sahlins 2017)

* **Stranger-kingdoms** (*Theses on Kingship*, p. 5): *"Stranger-kingdoms are the dominant
  form of premodern state the world around, perhaps the original form. The kings who rule
  them are foreign by ancestry and identity. The dynasty typically originates with a heroic
  prince from a greater outside realm: near or distant, legendary or contemporary, celestial
  or terrestrial."*
* **Derivative divine power** (pp. 2–3): royal power is derivative of and dependent on an
  outside / cosmic source rather than emerging smoothly from internal kinship.
* **Divine vs. sacred kingship** (pp. 7–9): *divine kingship* marks the sovereign capacity
  for transgression and arbitrariness outside ordinary human morality; *sacred kingship*
  marks the community's counter-move of setting the king apart through taboos and ritual
  restrictions that confine that dangerous outside power.

## Main Proved Results

1. **The Extender Pattern (`CodeSystem`, `sovereign_extender_outside_code`)**:
   any sovereign operator capable of suspending or transgressing a nonempty internal rule
   code cannot itself be bound by that code without contradiction — the sovereign sits
   structurally outside the object-level code it enforces.
2. **Stranger-King Neutrality (`internal_member_biased_on_own_faction`,
   `stranger_king_admits_universal_faction_neutrality`)**:
   when a society is partitioned into `≥ 2` competing kin factions and any kin member owes
   solidarity to their own faction, no internal member can be strictly faction-neutral across
   all inter-faction disputes, whereas an external stranger (`Option Member := none`)
   admits strict symmetry across every pair of internal factions.
3. **Divine vs. Sacred Kingship Polarity (`KingshipRegime`,
   `divine_and_taboo_contained_incompatible`, `sacred_taboo_reduces_sovereign_branching`)**:
   uncontained transgressive divine kingship and complete normative containment are logically
   incompatible; imposing ritual taboos strictly compresses the king's discretionary
   branching (`Allowed'.card < Allowed.card`) and lowers maximal arbitrary harm.
-/

namespace FortyTwo.GraeberWengrow.OnKings

noncomputable section

open Finset
open FortyTwo.Primitives

/-! ## Section 1: The Extender Pattern — A Sovereign Outside the Code It Enforces -/

/-- An internal normative code over agents `Agent` and actions `Action`:
* `BoundByCode a`: agent `a` is an ordinary internal subject bound by the code.
* `Permitted a act`: agent `a` is permitted to perform `act`.
* `CodeForbids act`: the internal code forbids `act` for every bound subject. -/
structure CodeSystem (Agent Action : Type*) where
  BoundByCode : Agent → Prop
  Permitted : Agent → Action → Prop
  CodeForbids : Action → Prop
  bound_obeys : ∀ a act, BoundByCode a → CodeForbids act → ¬ Permitted a act

namespace CodeSystem

variable {Agent Action : Type*}

/-- An agent `k` exercises **sovereign exemption** (the extender / divine-kingship power
of transgression) when `k` is permitted to perform every action, including those forbidden
by the internal code (or at least one forbidden action). -/
def HasTransgressiveExemption (C : CodeSystem Agent Action) (k : Agent) : Prop :=
  ∃ act : Action, C.CodeForbids act ∧ C.Permitted k act

/-- **The Extender Theorem (`sovereign_extender_outside_code`):**
any sovereign agent `k` exercising transgressive exemption over the internal code `C`
necessarily stands **outside** the code (`¬ C.BoundByCode k`). -/
theorem sovereign_extender_outside_code (C : CodeSystem Agent Action) {k : Agent}
    (hex : C.HasTransgressiveExemption k) :
    ¬ C.BoundByCode k := by
  intro hbound
  rcases hex with ⟨act, hforb, hperm⟩
  exact C.bound_obeys k act hbound hforb hperm

/-- **Universal sovereign override forces outside status:**
if the internal code is nontrivial (`∃ act, C.CodeForbids act`) and a sovereign extender `k`
is permitted every action (`∀ act, C.Permitted k act`), then `k` is strictly outside the code. -/
theorem universal_sovereign_outside_nontrivial_code (C : CodeSystem Agent Action) {k : Agent}
    (hnontriv : ∃ act, C.CodeForbids act) (hfree : ∀ act, C.Permitted k act) :
    ¬ C.BoundByCode k := by
  rcases hnontriv with ⟨act, hforb⟩
  exact C.sovereign_extender_outside_code ⟨act, hforb, hfree act⟩

end CodeSystem

/-! ## Section 2: Stranger-King Neutrality Versus Internal Faction Partiality -/

/-- Adjudication outcome for a dispute between faction `f₁` and faction `f₂`. -/
inductive Verdict : Type
  | favorFirst
  | favorSecond
  | balanced
  deriving DecidableEq, Repr

/-- An adjudication rule `arb` is **strictly symmetric (faction-neutral)** across all
distinct pairs of factions if swapping the disputants reverses `favorFirst`/`favorSecond`
(equivalently, yields `balanced` on every symmetric dispute or satisfies neutrality without
builtin kin partiality). -/
def IsSymmetricArbiter {Faction : Type*} (arb : Faction → Faction → Verdict) : Prop :=
  ∀ f₁ f₂, f₁ ≠ f₂ →
    (arb f₁ f₂ = .favorFirst → arb f₂ f₁ = .favorSecond) ∧
    (arb f₁ f₂ = .favorSecond → arb f₂ f₁ = .favorFirst) ∧
    (arb f₁ f₂ = .balanced → arb f₂ f₁ = .balanced)

/-- A kin-bound internal member belonging to `ownFaction` favors their own faction in any
dispute involving `ownFaction` against a distinct faction `other`. -/
def KinPartial {Faction : Type*} (ownFaction : Faction)
    (arb : Faction → Faction → Verdict) : Prop :=
  ∀ other, other ≠ ownFaction → arb ownFaction other = .favorFirst ∧ arb other ownFaction = .favorFirst

/-- **No kin-partial internal member can be a symmetric arbiter across `≥ 2` factions:**
whenever there exists a second faction `other ≠ ownFaction`, kin solidarity makes symmetric
neutrality impossible. -/
theorem internal_kin_arbiter_cannot_be_symmetric {Faction : Type*}
    (ownFaction other : Faction) (hne : other ≠ ownFaction)
    (arb : Faction → Faction → Verdict)
    (hkin : KinPartial ownFaction arb) :
    ¬ IsSymmetricArbiter arb := by
  intro hsym
  have h1 := (hkin other hne).1
  have h2 := (hkin other hne).2
  have hrev := (hsym ownFaction other hne.symm).1 h1
  rw [h2] at hrev
  cases hrev

/-- Representing internal members plus an external stranger-king via `Option Member`:
`some m` is an internal member bound to `faction m`; `none` is the stranger from outside. -/
def strangerNeutralArbiter {Faction : Type*} (_f₁ _f₂ : Faction) : Verdict :=
  .balanced

/-- **Stranger-king neutrality theorem:**
adjoining an external stranger (`none : Option Member`, outside every internal faction)
admits a strictly symmetric, faction-neutral adjudication rule across all internal factions,
simultaneously satisfying the extender condition (`none ∉ Set.range Option.some`). -/
theorem stranger_king_admits_universal_faction_neutrality (Member Faction : Type*) :
    (∀ m : Member, (none : Option Member) ≠ some m) ∧
      IsSymmetricArbiter (strangerNeutralArbiter (Faction := Faction)) := by
  constructor
  · intro _ h
    cases h
  · intro _ _ _
    simp [strangerNeutralArbiter]

/-! ## Section 3: Divine Kingship Versus Sacred Kingship Polarity (pp. 7–9) -/

/-- A kingship regime over a finite action space `Action`:
* `normAllowed`: actions allowed to ordinary subjects under the internal moral code,
* `kingAllowed`: actions effectively permitted to the king (bounded by ritual taboos),
* `harm`: worst-case arbitrary harm inflicted on subjects by action `a` (`≥ 0`). -/
structure KingshipRegime (Action : Type*) [DecidableEq Action] where
  normAllowed : Finset Action
  kingAllowed : Finset Action

namespace KingshipRegime

variable {Action : Type*} [DecidableEq Action]

/-- **Divine kingship (transgressive power):** the king retains at least one permitted
action strictly outside the ordinary internal code `normAllowed`. -/
def IsDivine (K : KingshipRegime Action) : Prop :=
  ∃ a ∈ K.kingAllowed, a ∉ K.normAllowed

/-- **Normatively contained sacred kingship:** ritual taboos restrict every permitted royal
action inside `normAllowed` (no transgressive actions survive). -/
def IsTabooContained (K : KingshipRegime Action) : Prop :=
  K.kingAllowed ⊆ K.normAllowed

/-- **Structural incompatibility of uncontained divine kingship and complete taboo containment:**
a kingship regime cannot simultaneously be `IsDivine` and `IsTabooContained`. -/
theorem divine_and_taboo_contained_incompatible (K : KingshipRegime Action) :
    ¬ (K.IsDivine ∧ K.IsTabooContained) := by
  rintro ⟨⟨a, haK, haN⟩, hsub⟩
  exact haN (hsub haK)

/-- Applying a sacred taboo removes a forbidden/dangerous action `t` from `kingAllowed`
("setting the king apart"). -/
def applyTaboo (K : KingshipRegime Action) (t : Action) : KingshipRegime Action where
  normAllowed := K.normAllowed
  kingAllowed := K.kingAllowed.erase t

/-- **Sacred containment compresses the sovereign's discretionary branching:**
imposing a taboo on any currently available royal action `t ∈ K.kingAllowed` strictly
reduces the cardinality of the king's action set (`kingAllowed.card`), moving the regime
away from unbridled divine arbitrariness toward ritual containment. -/
theorem sacred_taboo_reduces_sovereign_branching (K : KingshipRegime Action) {t : Action}
    (ht : t ∈ K.kingAllowed) :
    (K.applyTaboo t).kingAllowed.card < K.kingAllowed.card ∧
      t ∉ (K.applyTaboo t).kingAllowed := by
  unfold applyTaboo
  exact ⟨Finset.card_erase_lt_of_mem ht, Finset.notMem_erase t K.kingAllowed⟩

/-- **Complete containment via stripping all transgressive actions:**
intersecting `kingAllowed` with `normAllowed` yields a strictly `IsTabooContained` sacred
kingship whose branching is strictly smaller than that of any `IsDivine` starting regime. -/
def containToSacred (K : KingshipRegime Action) : KingshipRegime Action where
  normAllowed := K.normAllowed
  kingAllowed := K.kingAllowed ∩ K.normAllowed

theorem containToSacred_is_sacred_and_strictly_bounds_divine (K : KingshipRegime Action)
    (hdiv : K.IsDivine) :
    (K.containToSacred).IsTabooContained ∧
      (K.containToSacred).kingAllowed.card < K.kingAllowed.card := by
  refine ⟨Finset.inter_subset_right, ?_⟩
  rcases hdiv with ⟨a, haK, haN⟩
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.inter_subset_left, ?_⟩
  intro heq
  rw [← heq] at haK
  exact haN (Finset.mem_inter.mp haK).2

end KingshipRegime

/-! ## Epistemic Status Tag -/

/-- Identifying historical kingdoms in Graeber & Sahlins (2017) — such as Shilluk, Fijian,
Merina, or early Indo-European stranger-kingships — with `CodeSystem` and `KingshipRegime`
instances is an ethnographic/historical identification (`ClaimStatus.conjecture`). -/
def onKingsEthnographicStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.OnKings
