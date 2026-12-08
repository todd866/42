/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Basic

/-!
# On Kings: Stranger-King Faction Neutrality, Extender Codes, and Sacred Containment

Our formalisation of structural patterns in David Graeber and Marshall Sahlins, *On Kings*
(HAU Books / University of Chicago Press, 2017), especially the co-authored Introduction
(*"Theses on Kingship"*, pp. 1–22).

## Verified Conceptual Sources (Graeber & Sahlins 2017)

The book states these ideas qualitatively in prose; the affiliation-indexed adjudication rule
`affiliatedArbiter` and finite-set containment model `KingshipRegime` below are our formal
models of them, not theorems stated in the book:

* **Stranger-kingdoms** (*Theses on Kingship*, p. 5): *"Stranger-kingdoms are the dominant
  form of premodern state the world around, perhaps the original form. The kings who rule
  them are foreign by ancestry and identity. The dynasty typically originates with a heroic
  prince from a greater outside realm: near or distant, legendary or contemporary, celestial
  or terrestrial."*
* **Derivative divine power** (pp. 2–3): royal power is derivative of an outside / cosmic
  source rather than emerging smoothly from internal kinship.
* **Divine vs. sacred kingship** (pp. 7–9): conceptual contrast between *divine kingship*
  (sovereign transgression outside ordinary human norms) and *sacred kingship* (ritual
  containment / being *"set apart"* through taboos).

## Declarations and Epistemic Roles

* **Extender code (`CodeSystem`, `sovereign_extender_outside_code`)**:
  `CodeSystem` (`DEFINITION`) and `sovereign_extender_outside_code` (`ILLUSTRATION` — direct
  contrapositive of `CodeSystem.bound_obeys` formalising that an agent permitted a forbidden
  action cannot be bound by the code).
* **Stranger-king faction neutrality vs. internal kin partiality**:
  * `Verdict`, `Verdict.flip`, `SwapConsistent`, `FactionNeutral`, `KinPartial`,
    `meritVerdict`, `affiliatedArbiter` (`DEFINITION`).
  * `kin_partial_cannot_be_faction_neutral` (`PROVED`): with `≥ 2` factions, no arbiter
    satisfying genuine kin partiality (favouring `ownFaction` in *both* dispute orientations)
    can be faction-neutral (invariant under faction permutations `Equiv.Perm Faction`).
  * `affiliatedArbiter_swapConsistent` (`PROVED`): every `affiliatedArbiter aff` — including
    kin-partial internal arbiters `aff = some own` — satisfies `SwapConsistent`, proving
    explicitly that argument-order swap-consistency is *not* faction-neutrality.
  * `affiliatedArbiter_internal_kinPartial` (`PROVED`): every internal arbiter (`some own`)
    is genuinely `KinPartial own`.
  * `affiliatedArbiter_stranger_merit_and_nonconstant` (`PROVED`): the stranger arbiter
    (`aff = none`) reduces to merit adjudication and is non-constant (surjective onto all
    three `Verdict` outcomes).
  * `affiliatedArbiter_factionNeutral_iff_stranger` (`PROVED`): over `≥ 2` factions,
    `affiliatedArbiter aff` is `FactionNeutral` **if and only if** `aff = none` (the arbiter
    stands outside all internal factions).
* **Divine vs. sacred containment (`KingshipRegime`)**:
  * `KingshipRegime`, `IsDivine`, `IsTabooContained`, `applyTaboo`, `containToSacred`
    (`DEFINITION`).
  * `KingshipRegime.containToSacred_is_sacred_and_strictly_bounds_divine` (`ILLUSTRATION`):
    finite-set illustration showing that intersecting `kingAllowed` with `normAllowed`
    produces a taboo-contained action set of strictly smaller cardinality whenever `IsDivine`
    holds (no claim about harm is made or proved).
-/

namespace FortyTwo.GraeberWengrow.OnKings

noncomputable section

open Finset
open FortyTwo.Primitives

/-! ## Section 1: The Extender Pattern — Code-Bound Subjects Versus Transgressive Exemption -/

/-- **DEFINITION:** An internal normative code over agents `Agent` and actions `Action`:
* `BoundByCode a`: agent `a` is an ordinary internal subject bound by the code,
* `Permitted a act`: agent `a` is permitted to perform `act`,
* `CodeForbids act`: the internal code forbids `act` for every bound subject. -/
structure CodeSystem (Agent Action : Type*) where
  BoundByCode : Agent → Prop
  Permitted : Agent → Action → Prop
  CodeForbids : Action → Prop
  bound_obeys : ∀ a act, BoundByCode a → CodeForbids act → ¬ Permitted a act

namespace CodeSystem

variable {Agent Action : Type*}

/-- **DEFINITION:** Agent `k` exercises transgressive exemption when `k` is permitted at least
one action forbidden by the internal code. -/
def HasTransgressiveExemption (C : CodeSystem Agent Action) (k : Agent) : Prop :=
  ∃ act : Action, C.CodeForbids act ∧ C.Permitted k act

/-- **ILLUSTRATION (Contrapositive of `CodeSystem.bound_obeys`):**
any agent `k` exercising transgressive exemption cannot satisfy `C.BoundByCode k`. -/
theorem sovereign_extender_outside_code (C : CodeSystem Agent Action) {k : Agent}
    (hex : C.HasTransgressiveExemption k) :
    ¬ C.BoundByCode k := by
  intro hbound
  rcases hex with ⟨act, hforb, hperm⟩
  exact C.bound_obeys k act hbound hforb hperm

end CodeSystem

/-! ## Section 2: Stranger-King Faction Neutrality Versus Internal Kin Partiality -/

/-- Adjudication outcome for a dispute between a first disputant `(f₁, m₁)` and a second
disputant `(f₂, m₂)`. -/
inductive Verdict : Type
  | favorFirst
  | favorSecond
  | balanced
  deriving DecidableEq, Repr

/-- Flipping a verdict when the two disputants are swapped. -/
def Verdict.flip : Verdict → Verdict
  | .favorFirst => .favorSecond
  | .favorSecond => .favorFirst
  | .balanced => .balanced

/-- **DEFINITION (Swap-consistency — NOT faction-neutrality):**
an adjudication rule `arb : Faction → Faction → ℕ → ℕ → Verdict` (taking disputant factions
`f₁, f₂` and case merits `m₁, m₂`) is **swap-consistent** when reversing the order of the two
disputants flips `.favorFirst ↔ .favorSecond` and preserves `.balanced`. As shown by
`affiliatedArbiter_swapConsistent`, even a kin-partial internal arbiter is swap-consistent. -/
def SwapConsistent {Faction : Type*} (arb : Faction → Faction → ℕ → ℕ → Verdict) : Prop :=
  ∀ f₁ f₂ m₁ m₂, arb f₂ f₁ m₂ m₁ = (arb f₁ f₂ m₁ m₂).flip

/-- **DEFINITION (Faction-neutrality / anonymity):**
an adjudication rule `arb` is **faction-neutral** when relabelling factions by any bijection
`π : Equiv.Perm Faction` leaves every verdict unchanged. -/
def FactionNeutral {Faction : Type*} (arb : Faction → Faction → ℕ → ℕ → Verdict) : Prop :=
  ∀ (π : Equiv.Perm Faction) (f₁ f₂ : Faction) (m₁ m₂ : ℕ),
    arb (π f₁) (π f₂) m₁ m₂ = arb f₁ f₂ m₁ m₂

/-- **DEFINITION (Genuine kin partiality):**
an internal arbiter belonging to `ownFaction` favours `ownFaction` in *both* argument
orientations against any distinct faction `other ≠ ownFaction`: returning `.favorFirst` when
`ownFaction` is the first disputant and `.favorSecond` when `ownFaction` is the second
disputant. -/
def KinPartial {Faction : Type*} (ownFaction : Faction)
    (arb : Faction → Faction → ℕ → ℕ → Verdict) : Prop :=
  ∀ other, other ≠ ownFaction → ∀ m₁ m₂,
    arb ownFaction other m₁ m₂ = .favorFirst ∧ arb other ownFaction m₁ m₂ = .favorSecond

/-- **PROVED (No kin-partial arbiter can be faction-neutral across `≥ 2` factions):**
whenever there exists a second faction `other ≠ ownFaction`, genuine kin partiality
(`KinPartial ownFaction arb`) is incompatible with permutation-invariant faction neutrality
(`FactionNeutral arb`). -/
theorem kin_partial_cannot_be_faction_neutral {Faction : Type*}
    (ownFaction other : Faction) (hne : other ≠ ownFaction)
    (arb : Faction → Faction → ℕ → ℕ → Verdict)
    (hkin : KinPartial ownFaction arb) :
    ¬ FactionNeutral arb := by
  intro hneut
  classical
  have h1 : arb ownFaction other 0 0 = .favorFirst := (hkin other hne 0 0).1
  have h2 : arb other ownFaction 0 0 = .favorSecond := (hkin other hne 0 0).2
  have hswap := hneut (Equiv.swap ownFaction other) ownFaction other 0 0
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at hswap
  rw [h1, h2] at hswap
  cases hswap

/-- **DEFINITION:** Merit-based adjudication comparing numerical case merits `m₁, m₂`. -/
def meritVerdict (m₁ m₂ : ℕ) : Verdict :=
  if m₂ < m₁ then .favorFirst
  else if m₁ < m₂ then .favorSecond
  else .balanced

/-- **DEFINITION:** Unified affiliation-indexed adjudication rule parameterized by
`aff : Option Faction` (`some f` for an internal member belonging to faction `f`; `none` for
an external stranger belonging to no internal faction):
* in an inter-faction dispute (`f₁ ≠ f₂`) involving the arbiter's own kin faction, kin
  solidarity favours the arbiter's own faction in whichever slot it appears;
* otherwise (in particular, in every dispute when `aff = none`), the arbiter adjudicates
  strictly by `meritVerdict m₁ m₂`. -/
def affiliatedArbiter {Faction : Type*} [DecidableEq Faction]
    (aff : Option Faction) (f₁ f₂ : Faction) (m₁ m₂ : ℕ) : Verdict :=
  if f₁ ≠ f₂ ∧ aff = some f₁ then .favorFirst
  else if f₁ ≠ f₂ ∧ aff = some f₂ then .favorSecond
  else meritVerdict m₁ m₂

private theorem meritVerdict_swap (m₁ m₂ : ℕ) :
    meritVerdict m₂ m₁ = (meritVerdict m₁ m₂).flip := by
  unfold meritVerdict Verdict.flip
  by_cases h1 : m₂ < m₁
  · have h2 : ¬ m₁ < m₂ := by omega
    simp [h1, h2]
  · by_cases h2 : m₁ < m₂
    · simp [h1, h2]
    · simp [h1, h2]

/-- **PROVED (Swap-consistency holds for every affiliation, internal or stranger):**
in particular, kin-partial internal arbiters `affiliatedArbiter (some own)` are
swap-consistent, demonstrating that swap-consistency does not imply faction-neutrality. -/
theorem affiliatedArbiter_swapConsistent {Faction : Type*} [DecidableEq Faction]
    (aff : Option Faction) :
    SwapConsistent (affiliatedArbiter aff) := by
  intro f₁ f₂ m₁ m₂
  unfold affiliatedArbiter
  by_cases hne : f₁ = f₂
  · subst hne
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    exact meritVerdict_swap m₁ m₂
  · have hne' : f₂ ≠ f₁ := Ne.symm hne
    by_cases h1 : aff = some f₁
    · simp [hne, hne', h1, Verdict.flip]
    · by_cases h2 : aff = some f₂
      · simp [hne, hne', h2, Verdict.flip]
      · simp only [hne, hne', h1, h2, and_false, ↓reduceIte]
        exact meritVerdict_swap m₁ m₂

/-- **PROVED:** Every internal arbiter (`aff = some own`) satisfies genuine `KinPartial own`
(favouring `own` in both argument positions). -/
theorem affiliatedArbiter_internal_kinPartial {Faction : Type*} [DecidableEq Faction]
    (own : Faction) :
    KinPartial own (affiliatedArbiter (some own)) := by
  intro other hne m₁ m₂
  have hne' : own ≠ other := Ne.symm hne
  constructor
  · simp [affiliatedArbiter, hne']
  · simp [affiliatedArbiter, hne, hne']

/-- **PROVED (Non-constant merit adjudication by the stranger arbiter):**
when `aff = none`, the kin-solidarity branches never fire, so `affiliatedArbiter none`
reduces identically to `meritVerdict` and attains all three verdicts (`.favorFirst`,
`.favorSecond`, `.balanced`) as case merits vary. -/
theorem affiliatedArbiter_stranger_merit_and_nonconstant {Faction : Type*} [DecidableEq Faction] :
    (∀ f₁ f₂ m₁ m₂, affiliatedArbiter (Faction := Faction) none f₁ f₂ m₁ m₂ = meritVerdict m₁ m₂) ∧
      (∀ f₁ f₂ : Faction, ∀ v : Verdict, ∃ m₁ m₂ : ℕ,
        affiliatedArbiter (Faction := Faction) none f₁ f₂ m₁ m₂ = v) := by
  have hmerit : ∀ f₁ f₂ m₁ m₂,
      affiliatedArbiter (Faction := Faction) none f₁ f₂ m₁ m₂ = meritVerdict m₁ m₂ := by
    intro f₁ f₂ m₁ m₂
    simp [affiliatedArbiter]
  refine ⟨hmerit, fun f₁ f₂ v => ?_⟩
  cases v with
  | favorFirst => exact ⟨1, 0, by rw [hmerit]; decide⟩
  | favorSecond => exact ⟨0, 1, by rw [hmerit]; decide⟩
  | balanced => exact ⟨0, 0, by rw [hmerit]; decide⟩

/-- **PROVED (Exact stranger-king neutrality characterisation):**
over any society with at least two distinct factions (`∃ f₁ f₂, f₁ ≠ f₂`), the unified
affiliation-indexed arbiter `affiliatedArbiter aff` is `FactionNeutral` **if and only if**
`aff = none` (the arbiter is an external stranger belonging to no internal faction). -/
theorem affiliatedArbiter_factionNeutral_iff_stranger {Faction : Type*} [DecidableEq Faction]
    (hge2 : ∃ f₁ f₂ : Faction, f₁ ≠ f₂) (aff : Option Faction) :
    FactionNeutral (affiliatedArbiter aff) ↔ aff = none := by
  constructor
  · intro hneut
    cases aff with
    | none => rfl
    | some own =>
      rcases hge2 with ⟨f₁, f₂, hf⟩
      have hex : ∃ other : Faction, other ≠ own := by
        by_cases h1 : f₁ = own
        · exact ⟨f₂, fun h2 => hf (h1.trans h2.symm)⟩
        · exact ⟨f₁, h1⟩
      rcases hex with ⟨other, hne⟩
      exact False.elim
        (kin_partial_cannot_be_faction_neutral own other hne _
          (affiliatedArbiter_internal_kinPartial own) hneut)
  · rintro rfl
    intro π f₁ f₂ m₁ m₂
    simp [affiliatedArbiter]

/-! ## Section 3: Divine Kingship Versus Sacred Containment (Definitions & Finite-Set Illustration) -/

/-- **DEFINITION:** Our finite-set model of Graeber & Sahlins's qualitative contrast between
divine transgression and sacred taboo containment (pp. 7–9):
* `normAllowed`: actions allowed to ordinary subjects under the internal moral code,
* `kingAllowed`: actions permitted to the king. -/
structure KingshipRegime (Action : Type*) [DecidableEq Action] where
  normAllowed : Finset Action
  kingAllowed : Finset Action

namespace KingshipRegime

variable {Action : Type*} [DecidableEq Action]

/-- **DEFINITION (Divine kingship):** the king retains at least one permitted action outside
`normAllowed`. -/
def IsDivine (K : KingshipRegime Action) : Prop :=
  ∃ a ∈ K.kingAllowed, a ∉ K.normAllowed

/-- **DEFINITION (Taboo-contained sacred kingship):** every permitted royal action lies
inside `normAllowed`. -/
def IsTabooContained (K : KingshipRegime Action) : Prop :=
  K.kingAllowed ⊆ K.normAllowed

/-- **DEFINITION:** Applying a single taboo removes action `t` from `kingAllowed`. -/
def applyTaboo (K : KingshipRegime Action) (t : Action) : KingshipRegime Action where
  normAllowed := K.normAllowed
  kingAllowed := K.kingAllowed.erase t

/-- **DEFINITION:** Restricting `kingAllowed` to `kingAllowed ∩ normAllowed`. -/
def containToSacred (K : KingshipRegime Action) : KingshipRegime Action where
  normAllowed := K.normAllowed
  kingAllowed := K.kingAllowed ∩ K.normAllowed

/-- **ILLUSTRATION (Finite-set cardinality drop under taboo containment):**
whenever `K.IsDivine`, restricting `kingAllowed` to `kingAllowed ∩ normAllowed` produces a
taboo-contained regime with strictly fewer permitted actions (`kingAllowed.card` drops).
(This is a finite-set cardinality illustration of royal action-set restriction; no harm
metric is modelled or proved here.) -/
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
