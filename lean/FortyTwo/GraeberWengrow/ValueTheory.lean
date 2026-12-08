/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Value as the Importance of Actions: Two Readouts of One Whole

Our formalisation of the structural contrast between action-valuation and object-valuation in
David Graeber, *Toward an Anthropological Theory of Value: The False Coin of Our Own Dreams*
(Palgrave, 2001).

## Verified Conceptual Sources (Graeber 2001)

The book develops this argument qualitatively in prose; the readout factorisation theorems
below are our set-theoretic formalisation of the contrast:

* **Action-valuation vs. object-valuation** (Ch. 3, *"Value as the Importance of Actions"*,
  p. 49): *"What if one did try to create a theory of value starting from the assumption that
  what is ultimately being evaluated are not things, but actions? What might a broader social
  theory that starts from this assumption look like?"*
* **Realisation in social totalities** (Ch. 3, pp. 49–89): actions acquire significance
  (value) within a larger real or imagined social totality; evaluating static objects alone
  projects away the underlying action history and totality context.

## Declarations and Epistemic Roles

* `ValueWhole`, `ValueWhole.ObjectEquivalent`, `ValueWhole.FiberConstantOnObjects`
  (`DEFINITION`): action-and-totality whole paired with `objectReadout` and `actionVal`.
* `ValueWhole.action_value_factors_through_objects_iff` (`PROVED`): exact factorisation
  characterisation — an object-pricing map `price : Obj → Val` reconstructs `actionVal` if and
  only if `actionVal` is constant on every fiber of `objectReadout`.
* `ValueWhole.object_readout_cannot_determine_action_value` (`PROVED`): whenever two situated
  actions share an object while differing in `actionVal`, no object-pricing map exists.
* `ValueWhole.finite_object_readout_cannot_determine_action_whole` (`PROVED`): finite
  pigeonhole obstruction — when `|Obj| < |Action × Totality × Context|` and `actionVal` is
  injective, no object-pricing map exists.
* `RealisationArena`, `twoArenaValueWhole`, `same_physical_act_differs_across_totalities`
  (`ILLUSTRATION`): explicit 2-state witness instantiating the fiber-collision obstruction.
-/

namespace FortyTwo.GraeberWengrow.ValueTheory

noncomputable section

open FortyTwo.Primitives

/-! ## Section 1: Action Wholes and Dual Readouts -/

/-- **DEFINITION:** A social whole of situated actions pairing:
* `Action`: physical/creative acts,
* `Totality`: real or imagined social totalities (audiences / arenas of realisation),
* `Context`: relational provenance / context,
* `Obj`: static material objects or tokens produced or circulated,
* `Val`: value / importance space.

Both `objectReadout` (static-object cut) and `actionVal` (totality-level evaluation of the
situated action) read out from the same product `Action × Totality × Context`. -/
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

/-- Action value is **fiber-constant on objects** when any two situated actions producing the
same object receive the same value. -/
def FiberConstantOnObjects (W : ValueWhole) : Prop :=
  ∀ w₁ w₂, W.objectReadout w₁ = W.objectReadout w₂ → W.actionVal w₁ = W.actionVal w₂

/-- **PROVED (Exact factorisation through objects):**
there exists a map `price : W.Obj → W.Val` satisfying
`∀ w, price (W.objectReadout w) = W.actionVal w` **if and only if** `W.actionVal` is constant
on every fiber of `W.objectReadout`. -/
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

/-- **PROVED (Fiber-collision obstruction):**
whenever two situated actions share the same static object yet differ in `actionVal`, no
function `price : W.Obj → W.Val` can recover `actionVal` from `objectReadout`. -/
theorem object_readout_cannot_determine_action_value (W : ValueWhole)
    (hwit : ∃ w₁ w₂, W.objectReadout w₁ = W.objectReadout w₂ ∧ W.actionVal w₁ ≠ W.actionVal w₂) :
    ¬ ∃ price : W.Obj → W.Val, ∀ w, price (W.objectReadout w) = W.actionVal w := by
  rintro ⟨price, hprice⟩
  obtain ⟨w₁, w₂, hobj, hne⟩ := hwit
  apply hne
  rw [← hprice w₁, ← hprice w₂, hobj]

/-- **PROVED (Finite cardinality obstruction):**
on any finite action whole with `|Obj| < |Action × Totality × Context|` and injective
`actionVal`, no function `price : W.Obj → W.Val` can recover `actionVal` from
`objectReadout`. -/
theorem finite_object_readout_cannot_determine_action_whole (W : ValueWhole)
    [Fintype (W.Action × W.Totality × W.Context)] [Fintype W.Obj]
    (hinj : Function.Injective W.actionVal)
    (hcard : Fintype.card W.Obj < Fintype.card (W.Action × W.Totality × W.Context)) :
    ¬ ∃ price : W.Obj → W.Val, ∀ w, price (W.objectReadout w) = W.actionVal w := by
  obtain ⟨w₁, w₂, hne, hobj⟩ := Fintype.exists_ne_map_eq_of_card_lt W.objectReadout hcard
  exact object_readout_cannot_determine_action_value W ⟨w₁, w₂, hobj, fun h => hne (hinj h)⟩

end ValueWhole

/-! ## Section 2: Constructive Witness (Illustration) -/

/-- Two contrasting relational arenas for a minimal 2-state illustration. -/
inductive RealisationArena : Type
  | giftCommunalTotality
  | coercedTributeTotality
  deriving DecidableEq, Repr

/-- **ILLUSTRATION:** Minimal 2-state `ValueWhole` with `Obj = Unit` and two distinct arenas. -/
def twoArenaValueWhole : ValueWhole where
  Action := Unit
  Totality := RealisationArena
  Context := Unit
  Obj := Unit
  Val := RealisationArena
  objectReadout := fun _ => ()
  actionVal := fun ⟨_, t, _⟩ => t

/-- **ILLUSTRATION:** Concrete 2-state witness instantiating
`object_readout_cannot_determine_action_value` (same physical act and object token, distinct
values across the two arenas). -/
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

/-! ## Epistemic Status Tag -/

/-- Identifying specific ethnographic value arenas in Graeber (2001) — such as Iroquois
wampum, Malagasy ancestral tombs, or Trobriand kula shells — with `ValueWhole` instances
is an empirical/ethnographic identification (`ClaimStatus.conjecture`). -/
def valueTheoryEthnographicStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.ValueTheory
