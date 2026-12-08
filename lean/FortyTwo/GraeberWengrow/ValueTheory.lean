/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Value as the Importance of Actions: Two Readouts of One Whole

Formalises the structural core of David Graeber, *Toward an Anthropological Theory of Value:
The False Coin of Our Own Dreams* (Palgrave, 2001), as pure mathematics of readouts on a
social whole.

## Verified Conceptual Sources (Graeber 2001)

* **Action-valuation vs. object-valuation** (Ch. 3, *"Value as the Importance of Actions"*,
  p. 49): *"What if one did try to create a theory of value starting from the assumption that
  what is ultimately being evaluated are not things, but actions? What might a broader social
  theory that starts from this assumption look like?"*
* **Realisation in social totalities** (Ch. 3, pp. 49–89): actions acquire significance
  (value) only as parts of a larger real or imagined social totality (audience, arena, or
  cosmological order); treating value as an intrinsic property of static objects projects
  away the underlying action history and totality context.

## Main Proved Results

1. **Action-Valuation and Object-Valuation as Two Readouts of One Whole (`ValueWhole`)**:
   both `actionReadout` (situated importance of an action within a social totality) and
   `objectReadout` (projection onto static tokens/commodities) read out from the same
   underlying whole of situated human actions.
2. **Exact Factorisation Characterisation (`action_value_factors_through_objects_iff`)**:
   an object-price function `price : Obj → Val` reconstructs totality-level action value
   *if and only if* action value is constant across every fiber of `objectReadout`
   (i.e. blind to relational provenance and social totality).
3. **Blind-Spot / Fetishism Obstruction (`object_readout_cannot_determine_action_value`,
   `finite_object_readout_cannot_determine_action_whole`)**:
   whenever two distinct situated actions produce the same static object while carrying
   different significance in a social totality (or whenever `|Obj| < |ActionWhole|` for an
   injective action-valuation), no function of static objects alone can recover action value.
4. **Totality Relativity (`same_physical_act_differs_across_totalities`)**:
   one physical action paired with identical material output takes strictly different values
   when realised inside two distinct social totalities, whereas an object-only readout
   necessarily equates them.
-/

namespace FortyTwo.GraeberWengrow.ValueTheory

noncomputable section

open FortyTwo.Primitives

/-! ## Section 1: Action Wholes and Dual Readouts -/

/-- A social whole of situated actions, pairing:
* `Action`: physical/creative acts,
* `Totality`: real or imagined social totalities (audiences / arenas of realisation),
* `Obj`: static material objects or tokens produced or circulated,
* `Val`: value / importance space.

A point in `SituatedAction` is an action performed inside a totality with relational context
`Context`. Both `objectReadout` (thing-valuation cut) and `actionVal` (importance of actions
realised in a social totality) are readouts of the same underlying whole. -/
structure ValueWhole where
  Action : Type
  Totality : Type
  Context : Type
  Obj : Type
  Val : Type
  /-- Static material/commodity readout projecting a situated action onto a thing. -/
  objectReadout : Action × Totality × Context → Obj
  /-- Totality-level value readout evaluating the importance of the situated action. -/
  actionVal : Action × Totality × Context → Val

namespace ValueWhole

/-- Two situated actions are object-indistinguishable when they leave the same material
object/token. -/
def ObjectEquivalent (W : ValueWhole) (w₁ w₂ : W.Action × W.Totality × W.Context) : Prop :=
  W.objectReadout w₁ = W.objectReadout w₂

/-- Action value is **context-and-totality-invariant** on object fibers when any two
situated actions producing the same object receive the same value. -/
def FiberConstantOnObjects (W : ValueWhole) : Prop :=
  ∀ w₁ w₂, W.objectReadout w₁ = W.objectReadout w₂ → W.actionVal w₁ = W.actionVal w₂

/-- **Exact characterisation of when object-valuation suffices:**
there exists a thing-pricing map `price : W.Obj → W.Val` satisfying
`∀ w, price (W.objectReadout w) = W.actionVal w` **if and only if** `W.actionVal` is
constant on every fiber of `W.objectReadout` (depends on neither relational provenance nor
social totality beyond the static object). -/
theorem action_value_factors_through_objects_iff (W : ValueWhole) [Nonempty W.Val] :
    (∃ price : W.Obj → W.Val, ∀ w, price (W.objectReadout w) = W.actionVal w) ↔
      W.FiberConstantOnObjects := by
  classical
  constructor
  · rintro ⟨price, hprice⟩ w₁ w₂ hobj
    rw [← hprice w₁, ← hprice w₂, hobj]
  · intro hconst
    let price : W.Obj → W.Val := fun o =>
      if h : ∃ w, W.objectReadout w = o then W.actionVal (Classical.choose h)
      else Classical.arbitrary W.Val
    refine ⟨price, fun w => ?_⟩
    have hex : ∃ w', W.objectReadout w' = W.objectReadout w := ⟨w, rfl⟩
    simp only [price, dif_pos hex]
    exact hconst (Classical.choose hex) w (Classical.choose_spec hex)

/-- **Object-valuation obstruction (fetishism as a lossy projection):**
whenever two distinct situated actions produce the exact same static object yet carry
different importance in a social totality, no object-pricing function can recover
totality-level action value. -/
theorem object_readout_cannot_determine_action_value (W : ValueWhole)
    (hwit : ∃ w₁ w₂, W.objectReadout w₁ = W.objectReadout w₂ ∧ W.actionVal w₁ ≠ W.actionVal w₂) :
    ¬ ∃ price : W.Obj → W.Val, ∀ w, price (W.objectReadout w) = W.actionVal w := by
  rintro ⟨price, hprice⟩
  obtain ⟨w₁, w₂, hobj, hne⟩ := hwit
  apply hne
  rw [← hprice w₁, ← hprice w₂, hobj]

/-- **Cardinality obstruction (connecting directly to `FortyTwo.Primitives`):**
on any finite action whole whose cardinality strictly exceeds the number of distinguishable
static objects (`|Obj| < |Action × Totality × Context|`), no injective action-valuation
(`UndefinedGood`) can factor through static objects alone. -/
theorem finite_object_readout_cannot_determine_action_whole (W : ValueWhole)
    [Fintype (W.Action × W.Totality × W.Context)] [Fintype W.Obj]
    (hinj : Function.Injective W.actionVal)
    (hcard : Fintype.card W.Obj < Fintype.card (W.Action × W.Totality × W.Context)) :
    ¬ ∃ price : W.Obj → W.Val, ∀ w, price (W.objectReadout w) = W.actionVal w := by
  obtain ⟨w₁, w₂, hne, hobj⟩ := Fintype.exists_ne_map_eq_of_card_lt W.objectReadout hcard
  exact object_readout_cannot_determine_action_value W ⟨w₁, w₂, hobj, fun h => hne (hinj h)⟩

end ValueWhole

/-! ## Section 2: Constructive Witness — Same Physical Act, Distinct Social Totalities -/

/-- Two contrasting relational contexts / social totalities for the exact same physical
act (producing the same token object, e.g., an heirloom or food share). -/
inductive RealisationArena : Type
  | giftCommunalTotality
  | coercedTributeTotality
  deriving DecidableEq, Repr

/-- Explicit two-readout witness where one physical act `()` yields one material token `()`,
yet carries opposite social importance across two distinct social totalities. -/
def twoArenaValueWhole : ValueWhole where
  Action := Unit
  Totality := RealisationArena
  Context := Unit
  Obj := Unit
  Val := RealisationArena
  objectReadout := fun _ => ()
  actionVal := fun ⟨_, t, _⟩ => t

/-- **Same physical act, same material object, strictly different value across totalities:**
even when the physical act and material token are identical, embedding the act in two
distinct social totalities yields strictly distinct action-values, proving that no static
object readout can capture totality-realised action value. -/
theorem same_physical_act_differs_across_totalities :
    twoArenaValueWhole.objectReadout ((), .giftCommunalTotality, ()) =
      twoArenaValueWhole.objectReadout ((), .coercedTributeTotality, ()) ∧
    twoArenaValueWhole.actionVal ((), .giftCommunalTotality, ()) ≠
      twoArenaValueWhole.actionVal ((), .coercedTributeTotality, ()) ∧
    ¬ ∃ price : twoArenaValueWhole.Obj → twoArenaValueWhole.Val,
        ∀ w, price (twoArenaValueWhole.objectReadout w) = twoArenaValueWhole.actionVal w := by
  refine ⟨rfl, by simp [twoArenaValueWhole], ?_⟩
  exact twoArenaValueWhole.object_readout_cannot_determine_action_value
    ⟨((), .giftCommunalTotality, ()), ((), .coercedTributeTotality, ()), rfl,
      by simp [twoArenaValueWhole]⟩

/-- **Strict refinement ordering of the two readouts:**
whenever `objectReadout` factors through `actionVal` (every action-value determines the
produced object) while distinct action-values share an object, the equivalence kernel of
`actionVal` is a strict refinement of the equivalence kernel of `objectReadout`. -/
theorem action_readout_strictly_refines_object_readout {Whole Obj Val : Type*}
    (objRead : Whole → Obj) (actRead : Whole → Val)
    (href : ∀ w₁ w₂, actRead w₁ = actRead w₂ → objRead w₁ = objRead w₂)
    (hstrict : ∃ w₁ w₂, objRead w₁ = objRead w₂ ∧ actRead w₁ ≠ actRead w₂) :
    (∀ w₁ w₂, actRead w₁ = actRead w₂ → objRead w₁ = objRead w₂) ∧
      ¬ (∀ w₁ w₂, objRead w₁ = objRead w₂ → actRead w₁ = actRead w₂) := by
  refine ⟨href, fun hrev => ?_⟩
  obtain ⟨w₁, w₂, hobj, hne⟩ := hstrict
  exact hne (hrev w₁ w₂ hobj)

/-! ## Epistemic Status Tag -/

/-- Identifying specific ethnographic value arenas in Graeber (2001) — such as Iroquois
wampum, Malagasy ancestral tombs, or Trobriand kula shells — with `ValueWhole` instances
is an empirical/ethnographic identification (`ClaimStatus.conjecture`). -/
def valueTheoryEthnographicStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.ValueTheory
