/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.Bridge.Historiography
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# The Dawn of Everything: Primordial Freedoms, Seasonal Switching, Absorbing Traps, and Schismogenesis

Formalises the structural core of David Graeber and David Wengrow, *The Dawn of Everything:
A New History of Humanity* (Farrar, Straus and Giroux, 2021) and *"How to change the course
of human history (or at least the part that's already happened)"* (*Eurozine*, 2018), as pure
mathematics of the space of possible social arrangements.

## Verified Conceptual Sources (Graeber & Wengrow 2018, 2021)

* **Three primordial freedoms** (*Dawn*, p. 426): *"Over the course of this book we have had
  occasion to refer to the three primordial principles of freedom, those which for most of
  human history were simply assumed: the freedom to move, the freedom to disobey and the
  freedom to create or transform social relationships."*
* **Seasonal variation** (*Eurozine*, 2018; *Dawn*, Chs. 3 & 5): societies alternating
  consciously between distinct social arrangements (e.g., egalitarian dispersal and
  hierarchical aggregation) across seasons, keeping institutions reversible.
* **Getting stuck** (*Dawn*, Ch. 12): losing the freedom to imagine and enact other forms of
  social existence — formalised here as entry into an absorbing state or closed trap subset.
* **Three elementary forms of domination** (*Dawn*, Ch. 10, pp. 365ff): control of violence
  (sovereignty), control of knowledge (administration), and charismatic politics — whose
  independent crystallisations yield first-order, second-order, and modern confluence states.
* **Schismogenesis** (Gregory Bateson 1935; *Dawn*, pp. 56–57, Ch. 5 pp. 164–209):
  *"Bateson coined the term 'schismogenesis' to describe people's tendency to define
  themselves against one another"* — code formation by mutual differentiation across
  interacting societies (e.g., Pacific Northwest Coast vs California).

## Main Proved Results

1. **Three Primordial Freedoms as Branch-Space Properties (`SocialBranchSpace`)**:
   `three_freedoms_mutually_independent` — constructive finite witness spaces proving that
   exit (`HasExit`), refusal (`HasRefusal`), and reorganisation (`HasRepartition`) are
   mutually independent structural properties.
2. **Seasonal Switching vs. Absorbing Traps (`SeasonalSwitching`, `IsAbsorbing`, `IsTrap`)**:
   `switching_excludes_absorbing`, `absorbing_cannot_reach_other`, `trap_closed_under_reachable`,
   `freedom_loss_irreversible_without_external_repartition` — no state on a nontrivial seasonal
   switching cycle is absorbing; once internal dynamics enter a freedom-less trap, no finite
   sequence of internal steps can recover the lost freedom without an external re-partition.
3. **Three Elementary Forms of Domination (`DominationProfile`)**:
   `domination_profiles_card_eq_eight`, `confluence_is_unique_third_order` — the three forms
   span an 8-vertex cube of independent combinations, with the modern state as the unique
   three-axis confluence.
4. **Schismogenesis (`codeDist`, `schismStep`)**:
   `schismogenesis_strictly_increases_distance`, `schismogenesis_reaches_antithesis`,
   `codes_form_from_collision_same_ecology` — mutual differentiation between two interacting
   societies strictly increases code distance and generates maximally antithetical codes
   even from identical initial codes and identical ecological baselines.
-/

namespace FortyTwo.GraeberWengrow.DawnOfEverything

noncomputable section

open Finset
open FortyTwo.Primitives
open FortyTwo.Bridge.Historiography

/-! ## Section 1: Branch Spaces and the Three Primordial Freedoms -/

/-- A social branch space specifying:
* `Cell`: distinct local communities / camps an agent might inhabit.
* `Action`: behavioural responses available to an agent when given a directive.
* `Form`: distinct institutional arrangements / partitions of social life.
* `canMove c₁ c₂`: whether an agent can relocate from cell `c₁` to cell `c₂`.
* `obey`: the action demanded by an authority directive.
* `safeAction a`: whether taking action `a` avoids absorbing/lethal sanction.
* `canReorganise f₁ f₂`: whether the group can transition from social form `f₁` to `f₂`. -/
structure SocialBranchSpace where
  Cell : Type
  Action : Type
  Form : Type
  canMove : Cell → Cell → Prop
  obey : Action
  safeAction : Action → Prop
  canReorganise : Form → Form → Prop

namespace SocialBranchSpace

/-- **Freedom 1 — Exit (freedom to move away):** from every community cell `c`, there exists
a distinct reachable community cell `c' ≠ c`. -/
def HasExit (B : SocialBranchSpace) : Prop :=
  ∀ c : B.Cell, ∃ c' : B.Cell, c' ≠ c ∧ B.canMove c c'

/-- **Freedom 2 — Refusal (freedom to disobey):** there exists an action distinct from the
commanded action `obey` that remains safely accessible without absorbing sanction. -/
def HasRefusal (B : SocialBranchSpace) : Prop :=
  ∃ a : B.Action, a ≠ B.obey ∧ B.safeAction a

/-- **Freedom 3 — Re-partition (freedom to create or transform social relationships):**
from every social form `f`, there exists a distinct reachable social form `f' ≠ f`. -/
def HasRepartition (B : SocialBranchSpace) : Prop :=
  ∀ f : B.Form, ∃ f' : B.Form, f' ≠ f ∧ B.canReorganise f f'

/-- A fully free primordial branch space possessing all three freedoms simultaneously. -/
def HasAllThreeFreedoms (B : SocialBranchSpace) : Prop :=
  B.HasExit ∧ B.HasRefusal ∧ B.HasRepartition

/-- Helper constructing a witness space with prescribed boolean freedom profile `(e, r, p)`. -/
def witnessSpace (e r p : Bool) : SocialBranchSpace where
  Cell := Bool
  Action := Bool
  Form := Bool
  canMove := fun c₁ c₂ => if e then c₁ ≠ c₂ else c₁ = c₂
  obey := true
  safeAction := fun a => if r then true else a = true
  canReorganise := fun f₁ f₂ => if p then f₁ ≠ f₂ else f₁ = f₂

theorem witnessSpace_hasExit_iff (e r p : Bool) :
    (witnessSpace e r p).HasExit ↔ e = true := by
  cases e
  · simp [witnessSpace, HasExit]
  · simp only [witnessSpace, HasExit, ↓reduceIte, iff_true]
    intro c
    exact ⟨!c, by cases c <;> decide, by cases c <;> decide⟩

theorem witnessSpace_hasRefusal_iff (e r p : Bool) :
    (witnessSpace e r p).HasRefusal ↔ r = true := by
  cases r
  · simp [witnessSpace, HasRefusal]
  · simp only [witnessSpace, HasRefusal, ↓reduceIte, iff_true]
    exact ⟨false, by decide, trivial⟩

theorem witnessSpace_hasRepartition_iff (e r p : Bool) :
    (witnessSpace e r p).HasRepartition ↔ p = true := by
  cases p
  · simp [witnessSpace, HasRepartition]
  · simp only [witnessSpace, HasRepartition, ↓reduceIte, iff_true]
    intro f
    exact ⟨!f, by cases f <;> decide, by cases f <;> decide⟩

/-- **Logical independence of the three primordial freedoms:**
for every combination `(e, r, p) : Bool × Bool × Bool`, there exists a finite social branch
space realizing that exact combination of exit, refusal, and re-partition. In particular,
none of the three freedoms logically entails either of the other two without further
structural assumptions. -/
theorem three_freedoms_mutually_independent (e r p : Bool) :
    ∃ B : SocialBranchSpace,
      (B.HasExit ↔ e = true) ∧
      (B.HasRefusal ↔ r = true) ∧
      (B.HasRepartition ↔ p = true) :=
  ⟨witnessSpace e r p,
    witnessSpace_hasExit_iff e r p,
    witnessSpace_hasRefusal_iff e r p,
    witnessSpace_hasRepartition_iff e r p⟩

end SocialBranchSpace

/-! ## Section 2: Seasonal Switching Versus Absorbing States ("Getting Stuck") -/

section SwitchingAndTraps

variable {S : Type*}

/-- An **absorbing state** ("getting stuck" in one social form): no internal transition
leaves `s`. -/
def IsAbsorbing (step : S → S → Prop) (s : S) : Prop :=
  ∀ s', step s s' → s' = s

/-- A **closed trap subset** in the space of arrangements: no internal transition exits `T`. -/
def IsTrap (step : S → S → Prop) (T : Set S) : Prop :=
  ∀ s ∈ T, ∀ s', step s s' → s' ∈ T

/-- A **nontrivial seasonal switching regime**: two distinct social forms `f₁ ≠ f₂` that
remain mutually reachable under the society's internal transition relation `step`. -/
def SeasonalSwitching (step : S → S → Prop) (f₁ f₂ : S) : Prop :=
  f₁ ≠ f₂ ∧ Relation.ReflTransGen step f₁ f₂ ∧ Relation.ReflTransGen step f₂ f₁

/-- An absorbing state can reach only itself in any finite number of internal steps. -/
theorem absorbing_cannot_reach_other {step : S → S → Prop} {s s' : S}
    (habs : IsAbsorbing step s) (hreach : Relation.ReflTransGen step s s') :
    s' = s := by
  induction hreach with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact habs _ hstep

/-- **Seasonal switching excludes absorbing states:**
neither form on a nontrivial seasonal switching cycle can be absorbing. -/
theorem switching_excludes_absorbing {step : S → S → Prop} {f₁ f₂ : S}
    (hsw : SeasonalSwitching step f₁ f₂) :
    ¬ IsAbsorbing step f₁ ∧ ¬ IsAbsorbing step f₂ := by
  rcases hsw with ⟨hne, h12, h21⟩
  refine ⟨fun habs => hne (absorbing_cannot_reach_other habs h12).symm,
    fun habs => hne (absorbing_cannot_reach_other habs h21)⟩

/-- Every absorbing singleton `{s}` is a closed trap. -/
theorem absorbing_singleton_isTrap {step : S → S → Prop} {s : S}
    (habs : IsAbsorbing step s) :
    IsTrap step {s} := by
  intro x hx y hstep
  have hxs : x = s := hx
  subst hxs
  exact habs y hstep

/-- **Traps are closed under arbitrary finite sequences of internal transitions.** -/
theorem trap_closed_under_reachable {step : S → S → Prop} {T : Set S}
    (htrap : IsTrap step T) {s s' : S} (hs : s ∈ T)
    (hreach : Relation.ReflTransGen step s s') :
    s' ∈ T := by
  induction hreach with
  | refl => exact hs
  | tail _ hstep ih => exact htrap _ ih _ hstep

/-- **Irreversibility of lost freedom without external re-partition:**
Suppose `HasFreedom : S → Prop` marks arrangements possessing a given freedom, and the
complement `{s | ¬ HasFreedom s}` is a closed trap under the internal dynamics `step`
(i.e. once the freedom is lost, internal transitions preserve its absence). Then:
1. From any state `s` lacking the freedom, no finite sequence of internal transitions can
   ever reach a state possessing the freedom.
2. Any transition operator `externalRepartition : S → S` that recovers `HasFreedom` at `s`
   cannot be realised by any finite iteration of internal steps `step` — recovery requires
   an external re-partition outside `step`. -/
theorem freedom_loss_irreversible_without_external_repartition
    {step : S → S → Prop} {HasFreedom : S → Prop}
    (htrap : IsTrap step {s | ¬ HasFreedom s})
    {s : S} (hlost : ¬ HasFreedom s) :
    (∀ s', Relation.ReflTransGen step s s' → ¬ HasFreedom s') ∧
      (∀ externalRepartition : S → S,
        HasFreedom (externalRepartition s) →
        ¬ Relation.ReflTransGen step s (externalRepartition s)) := by
  have hno : ∀ s', Relation.ReflTransGen step s s' → ¬ HasFreedom s' :=
    fun s' hreach => trap_closed_under_reachable htrap hlost hreach
  exact ⟨hno, fun f hf hreach => hno (f s) hreach hf⟩

/-- Concrete two-form seasonal switching step (`aggregation ↔ dispersal` via
`FortyTwo.Bridge.Historiography.RuleSet`). -/
def seasonalStep : RuleSet → RuleSet → Prop
  | .egalitarian, .hierarchical => True
  | .hierarchical, .egalitarian => True
  | _, _ => False

/-- Concrete "stuck" hierarchy step: egalitarianism can lock into hierarchy, but hierarchy
is absorbing. -/
def stuckHierarchyStep : RuleSet → RuleSet → Prop
  | .egalitarian, .hierarchical => True
  | .hierarchical, .hierarchical => True
  | _, _ => False

theorem seasonalStep_is_switching :
    SeasonalSwitching seasonalStep .egalitarian .hierarchical := by
  refine ⟨by decide, Relation.ReflTransGen.single trivial, Relation.ReflTransGen.single trivial⟩

theorem stuckHierarchyStep_hierarchical_absorbing :
    IsAbsorbing stuckHierarchyStep .hierarchical := by
  intro s' hs'
  cases s' with
  | hierarchical => rfl
  | egalitarian => cases hs'

theorem stuckHierarchyStep_blocks_return_to_egalitarian :
    ¬ Relation.ReflTransGen stuckHierarchyStep .hierarchical .egalitarian := by
  intro h
  have heq := absorbing_cannot_reach_other stuckHierarchyStep_hierarchical_absorbing h
  cases heq

/-- **Archival underdetermination bridge (connecting to `FortyTwo.Bridge.Historiography`):**
a single-season monumental archive (`aggregation` only) yields the exact same readout for
a fixed absorbing hierarchy and a seasonally switching society. -/
theorem single_season_trace_hides_switching :
    fixedHierarchicalRegime.menu ≠ switchingRegime.menu ∧
      fixedHierarchicalRegime.policy .aggregation = switchingRegime.policy .aggregation :=
  single_season_archive_underdetermines_menu

end SwitchingAndTraps

/-! ## Section 3: The Three Elementary Forms of Domination (Ch. 10) -/

/-- The three elementary forms of domination identified in *The Dawn of Everything* (Ch. 10,
pp. 365ff):
* `violence` — control of physical violence (crystallising as sovereignty),
* `knowledge` — control of esoteric/administrative information (crystallising as bureaucracy),
* `charisma` — competitive personal prestige/heroic politics. -/
structure DominationProfile where
  violence : Bool
  knowledge : Bool
  charisma : Bool
  deriving DecidableEq, Repr

instance : Fintype DominationProfile where
  elems := {
    ⟨false, false, false⟩, ⟨true, false, false⟩, ⟨false, true, false⟩, ⟨false, false, true⟩,
    ⟨true, true, false⟩, ⟨true, false, true⟩, ⟨false, true, true⟩, ⟨true, true, true⟩
  }
  complete := by
    intro ⟨v, k, c⟩
    cases v <;> cases k <;> cases c <;> simp

/-- Order of a domination regime: how many of the three elementary principles are present
(`0` = none, `1` = first-order, `2` = second-order early state, `3` = modern-state confluence). -/
def DominationProfile.order (d : DominationProfile) : ℕ :=
  (if d.violence then 1 else 0) +
  (if d.knowledge then 1 else 0) +
  (if d.charisma then 1 else 0)

/-- The modern-state confluence where all three principles coincide. -/
def modernStateConfluence : DominationProfile := ⟨true, true, true⟩

/-- All `8 = 2^3` combinations of the three elementary domination principles exist as
distinct points in the space of political forms. -/
theorem domination_profiles_card_eq_eight :
    Fintype.card DominationProfile = 8 := by
  decide

/-- The three-principle confluence is the unique third-order domination profile; every
first-order and second-order regime lacks at least one principle. -/
theorem confluence_is_unique_third_order (d : DominationProfile) :
    d.order = 3 ↔ d = modernStateConfluence := by
  rcases d with ⟨v, k, c⟩
  cases v <;> cases k <;> cases c <;> simp [DominationProfile.order, modernStateConfluence]

/-! ## Section 4: Schismogenesis (Code Formation by Mutual Differentiation) -/

section Schismogenesis

/-- A binary social code over `n` cultural/institutional traits (e.g., attitude toward
slavery, potlatch display, personal restraint, hereditary rank). -/
abbrev TraitCode (n : ℕ) := Fin n → Bool

/-- Hamming distance between two societies' trait codes: the number of traits on which
the two codes differ. -/
def codeDist {n : ℕ} (a b : TraitCode n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i ≠ b i).card

/-- Single-trait schismogenic update: society `B` defines itself against society `A` on
trait `k` by flipping `b k` when `a k = b k`. -/
def schismStep {n : ℕ} (a b : TraitCode n) (k : Fin n) : TraitCode n :=
  if a k = b k then Function.update b k (!b k) else b

/-- **One schismogenic collision step strictly increases code distance by 1:**
whenever two interacting societies initially agree on trait `k` (`a k = b k`), mutual
differentiation on `k` raises `codeDist` by exactly `1`. -/
theorem schismogenesis_strictly_increases_distance {n : ℕ} (a b : TraitCode n)
    (k : Fin n) (hagree : a k = b k) :
    codeDist a (schismStep a b k) = codeDist a b + 1 := by
  unfold codeDist schismStep
  simp only [hagree, ↓reduceIte]
  have hnotmem : k ∉ Finset.univ.filter (fun i : Fin n => a i ≠ b i) := by
    simp [hagree]
  have hset :
      Finset.univ.filter (fun i : Fin n => a i ≠ Function.update b k (!b k) i) =
        insert k (Finset.univ.filter fun i : Fin n => a i ≠ b i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hik : i = k
    · subst hik
      simp [hagree]
    · simp [hik]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Full schismogenic antithesis of code `a`: flipping every trait relative to `a`. -/
def antithesis {n : ℕ} (a : TraitCode n) : TraitCode n :=
  fun i => !a i

/-- Antithetical codes achieve maximal Hamming distance `n`. -/
theorem codeDist_antithesis {n : ℕ} (a : TraitCode n) :
    codeDist a (antithesis a) = n := by
  unfold codeDist antithesis
  have hfilter : Finset.univ.filter (fun i : Fin n => a i ≠ !a i) = Finset.univ := by
    ext i
    simp
  rw [hfilter, Finset.card_univ, Fintype.card_fin]

/-- Sequential schismogenesis over the first `m` traits (`m ≤ n`). -/
def schismPrefix {n : ℕ} (a b : TraitCode n) : (m : ℕ) → m ≤ n → TraitCode n
  | 0, _ => b
  | m + 1, hm =>
    schismStep a (schismPrefix a b m (Nat.le_of_succ_le hm)) ⟨m, hm⟩

private theorem schismStep_of_ne {n : ℕ} (a b : TraitCode n) {k i : Fin n} (hne : i ≠ k) :
    schismStep a b k i = b i := by
  unfold schismStep
  split_ifs
  · exact Function.update_of_ne hne (!b k) b
  · rfl

private theorem schismPrefix_apply {n : ℕ} (a b : TraitCode n) (m : ℕ) (hm : m ≤ n)
    (i : Fin n) :
    schismPrefix a b m hm i =
      if i.val < m then (if a i = b i then !b i else b i) else b i := by
  induction m with
  | zero =>
    simp [schismPrefix]
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le hm
    change schismStep a (schismPrefix a b k hk) ⟨k, hm⟩ i = _
    by_cases hik : i.val = k
    · have hi_eq : i = ⟨k, hm⟩ := Fin.ext hik
      subst hi_eq
      have hprev : schismPrefix a b k hk ⟨k, hm⟩ = b ⟨k, hm⟩ := by
        rw [ih hk]
        simp
      unfold schismStep
      rw [hprev]
      by_cases hag : a ⟨k, hm⟩ = b ⟨k, hm⟩
      · simp [hag]
      · simp [hag, hprev]
    · have hne : i ≠ ⟨k, hm⟩ := fun h => hik (congrArg Fin.val h)
      rw [schismStep_of_ne a (schismPrefix a b k hk) hne, ih hk]
      by_cases hlt : i.val < k
      · have hlt' : i.val < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · have hnotlt : ¬ (i.val < k + 1) := by omega
        simp [hlt, hnotlt]

/-- **Schismogenesis from identical starting codes produces exact antithesis:**
two societies starting with identical codes (`b = a`, `codeDist a b = 0`) that undergo
schismogenic differentiation across all `n` traits end in maximally antithetical codes
(`codeDist = n`). -/
theorem schismogenesis_reaches_antithesis {n : ℕ} (a : TraitCode n) :
    schismPrefix a a n le_rfl = antithesis a ∧
      codeDist a (schismPrefix a a n le_rfl) = n := by
  have heq : schismPrefix a a n le_rfl = antithesis a := by
    funext i
    rw [schismPrefix_apply a a n le_rfl i]
    simp [antithesis, i.isLt]
  exact ⟨heq, by rw [heq]; exact codeDist_antithesis a⟩

/-- **Same ecology, opposite codes (formalising the Northwest Coast vs California point):**
for any shared ecological endowment `E` and any `n ≥ 1`, there exist two polities inhabiting
the exact same ecology `E` whose codes sit at maximal distance `n` solely via schismogenic
mutual differentiation. -/
theorem codes_form_from_collision_same_ecology {Ecology : Type*} (e : Ecology)
    {n : ℕ} (hn : 0 < n) (a : TraitCode n) :
    ∃ (e₁ e₂ : Ecology) (c₁ c₂ : TraitCode n),
      e₁ = e₂ ∧ c₂ = schismPrefix c₁ c₁ n le_rfl ∧ 0 < codeDist c₁ c₂ ∧ codeDist c₁ c₂ = n := by
  refine ⟨e, e, a, schismPrefix a a n le_rfl, rfl, rfl, ?_, ?_⟩
  · rw [(schismogenesis_reaches_antithesis a).2]
    exact hn
  · exact (schismogenesis_reaches_antithesis a).2

end Schismogenesis

/-! ## Epistemic Status Tags for Ethnographic & Archaeological Citations -/

/-- Identifying ethnographic/archaeological cases in Graeber & Wengrow (2018, 2021) —
such as Inuit or Nambikwara seasonal alternation, Pacific Northwest Coast vs California
schismogenesis, or early Mesopotamian/Natchez/Olmec regimes — with parameter points of
these structures is an empirical/historical identification (`ClaimStatus.conjecture`). -/
def dawnEmpiricalIdentificationStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.DawnOfEverything
