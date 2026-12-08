/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Bridge.Schema
import FortyTwo.GraeberWengrow.Debt
import FortyTwo.GraeberWengrow.DawnOfEverything
import FortyTwo.GraeberWengrow.ValueTheory
import FortyTwo.GraeberWengrow.UtopiaOfRules
import FortyTwo.GraeberWengrow.BullshitJobs
import FortyTwo.GraeberWengrow.OnKings
import FortyTwo.GraeberWengrow.AnarchistAnthropology
import FortyTwo.GraeberWengrow.WengrowMonsters

/-!
# Synthesis: Single Cut-Obstruction Schema, Model Witnesses, and `WholeWithReadouts` Bridge

Connects the formalisations in `FortyTwo.GraeberWengrow.*` cleanly without conflating
conjunctions of unrelated facts with single theorems:

1. **Single Cut-vs-Whole Obstruction Schema (`CutObstructionInstance`,
   `CutObstructionInstance.no_factorisation`)**:
   one abstract theorem schema proving that whenever a readout `cut : Whole → Cut` merges
   two points distinguished by `eval : Whole → Val`, no function `Cut → Val` can recover
   `eval` from `cut`. Four explicit `CutObstructionInstance` constructions instantiate that
   **same** theorem:
   * `debtCutInstance` (*Debt*: linear-algebra kernel on `OpenObligation d`, `d ≥ 2`),
   * `valueFiniteCutInstance` (*Value Theory*: finite pigeonhole on `ValueWhole`),
   * `bureaucraticCutInstance` (*Utopia of Rules*: finite pigeonhole on `schema : Ω → Fin k`),
   * `seasonalCutInstance` (*Dawn of Everything*: two-regime witness `fixedHierarchicalRegime`
     vs. `switchingRegime`).
   `four_cut_obstruction_instances` is explicitly a conjunction of these four instantiations
   of `CutObstructionInstance.no_factorisation`.
2. **Finite Consistency Illustrations (`ILLUSTRATION`)**:
   * `exchange_and_hierarchy_independently_realisable`: two pairs of uncoupled
     `ExchangeLedger Bool` and `HierarchyLedger Bool` records.
   * `hierarchy_phase_independent_of_absorbing_trap`: two transition relations on `RuleSet`
     (`seasonalStep` vs. `stuckHierarchyStep`).
3. **`WholeWithReadouts` Instantiation (`DEFINITION` + `ILLUSTRATION`)**:
   * `graeberWengrowSystem` instantiates `FortyTwo.Bridge.WholeWithReadouts` on an 8-state
     `SocialWholeState` model, and `graeberWengrow_satisfies_unified_schema` applies
     `WholeWithReadouts`'s four-part schema theorems to that instance.
-/

namespace FortyTwo.GraeberWengrow.Synthesis

noncomputable section

open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.Bridge
open FortyTwo.Bridge.Historiography
open FortyTwo.GraeberWengrow.Debt
open FortyTwo.GraeberWengrow.DawnOfEverything
open FortyTwo.GraeberWengrow.ValueTheory
open FortyTwo.GraeberWengrow.UtopiaOfRules
open FortyTwo.GraeberWengrow.BullshitJobs
open FortyTwo.GraeberWengrow.OnKings
open FortyTwo.GraeberWengrow.AnarchistAnthropology
open FortyTwo.GraeberWengrow.WengrowMonsters

/-! ## Section 1: Single Cut-vs-Whole Obstruction Schema and Four Instantiations -/

/-- **DEFINITION:** A cut-vs-whole obstruction instance pairing a state space `Whole`, a
readout `cut : Whole → Cut`, an evaluation `eval : Whole → Val`, and a proof that `cut`
merges two points distinguished by `eval`. -/
structure CutObstructionInstance where
  Whole : Type
  Cut : Type
  Val : Type
  cut : Whole → Cut
  eval : Whole → Val
  fiberCollision : ∃ x y : Whole, cut x = cut y ∧ eval x ≠ eval y

/-- **PROVED (Single Cut-vs-Whole Obstruction Schema):**
for every `I : CutObstructionInstance`, no map `f : I.Cut → I.Val` can recover `I.eval`
from `I.cut`. -/
theorem CutObstructionInstance.no_factorisation (I : CutObstructionInstance) :
    ¬ ∃ f : I.Cut → I.Val, ∀ w : I.Whole, f (I.cut w) = I.eval w := by
  rintro ⟨f, hf⟩
  obtain ⟨x, y, hcut, heval⟩ := I.fiberCollision
  exact heval (by rw [← hf x, ← hf y, hcut])

/-- Instantiation 1 (*Debt*): linear scalar quantification `quantifyDebt price` on
`OpenObligation d` (`d ≥ 2`), with `fiberCollision` proved universally by linear algebra. -/
def debtCutInstance {d : ℕ} (hd : 2 ≤ d) (price : Fin d → ℝ) : CutObstructionInstance where
  Whole := OpenObligation d
  Cut := ℝ
  Val := OpenObligation d
  cut := quantifyDebt price
  eval := id
  fiberCollision := by
    obtain ⟨x, y, hne, heq⟩ := quantification_merges_distinct_obligations hd price
    exact ⟨x, y, heq, hne⟩

/-- Instantiation 2 (*Value Theory*): finite `ValueWhole` with injective `actionVal` and
`|Obj| < |Action × Totality × Context|`, with `fiberCollision` proved universally by
pigeonhole. -/
def valueFiniteCutInstance (W : ValueWhole)
    [Fintype (W.Action × W.Totality × W.Context)] [Fintype W.Obj]
    (hinj : Function.Injective W.actionVal)
    (hcard : Fintype.card W.Obj < Fintype.card (W.Action × W.Totality × W.Context)) :
    CutObstructionInstance where
  Whole := W.Action × W.Totality × W.Context
  Cut := W.Obj
  Val := W.Val
  cut := W.objectReadout
  eval := W.actionVal
  fiberCollision := by
    obtain ⟨w₁, w₂, hne, hobj⟩ := Fintype.exists_ne_map_eq_of_card_lt W.objectReadout hcard
    exact ⟨w₁, w₂, hobj, fun h => hne (hinj h)⟩

/-- Instantiation 3 (*Utopia of Rules*): finite `k`-category bureaucratic schema
`schema : Ω → Fin k` (`k < |Ω|`) against `G : UndefinedGood Ω Val`, with `fiberCollision`
proved universally by pigeonhole. -/
def bureaucraticCutInstance {Ω Val : Type} [Fintype Ω] {k : ℕ}
    (schema : Ω → Fin k) (G : UndefinedGood Ω Val) (hdim : k < Fintype.card Ω) :
    CutObstructionInstance where
  Whole := Ω
  Cut := Fin k
  Val := Val
  cut := schema
  eval := G.eval
  fiberCollision := by
    obtain ⟨x, y, hne, heq⟩ := low_dim_rule_merges_states schema hdim
    exact ⟨x, y, heq, fun h => hne (G.separates h)⟩

/-- Instantiation 4 (*Dawn of Everything* / `FortyTwo.Bridge.Historiography`): mapping an
`InstitutionalRegime` to its aggregation-season policy `r.policy .aggregation` cannot recover
`r.menu`, witnessed by `fixedHierarchicalRegime` and `switchingRegime`. -/
def seasonalCutInstance : CutObstructionInstance where
  Whole := InstitutionalRegime
  Cut := RuleSet
  Val := Finset RuleSet
  cut := fun r => r.policy .aggregation
  eval := fun r => r.menu
  fiberCollision :=
    ⟨fixedHierarchicalRegime, switchingRegime,
      single_season_trace_hides_switching.2,
      single_season_trace_hides_switching.1⟩

/-- **PROVED (Conjunction of four instantiations of `CutObstructionInstance.no_factorisation`):**
applies the single schema theorem `CutObstructionInstance.no_factorisation` to `debtCutInstance`,
`valueFiniteCutInstance`, `bureaucraticCutInstance`, and `seasonalCutInstance`. -/
theorem four_cut_obstruction_instances
    {d k : ℕ} {Ω Val : Type} [Fintype Ω]
    (hd : 2 ≤ d) (price : Fin d → ℝ)
    (W : ValueWhole) [Fintype (W.Action × W.Totality × W.Context)] [Fintype W.Obj]
    (hinj : Function.Injective W.actionVal)
    (hcard : Fintype.card W.Obj < Fintype.card (W.Action × W.Totality × W.Context))
    (schema : Ω → Fin k) (G : UndefinedGood Ω Val) (hdim : k < Fintype.card Ω) :
    (¬ ∃ f : ℝ → OpenObligation d, ∀ x, f (quantifyDebt price x) = x) ∧
    (¬ ∃ p : W.Obj → W.Val, ∀ w, p (W.objectReadout w) = W.actionVal w) ∧
    (¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (schema ω) = G.eval ω) ∧
    (¬ ∃ f : RuleSet → Finset RuleSet,
        ∀ r : InstitutionalRegime, f (r.policy .aggregation) = r.menu) :=
  ⟨(debtCutInstance hd price).no_factorisation,
    (valueFiniteCutInstance W hinj hcard).no_factorisation,
    (bureaucraticCutInstance schema G hdim).no_factorisation,
    seasonalCutInstance.no_factorisation⟩

/-! ## Section 2: Finite Consistency Illustrations -/

/-- **ILLUSTRATION (Uncoupled `ExchangeLedger` and `HierarchyLedger` model pairs):**
exhibits two concrete pairs `(E, H)` over `Bool`: one with a nonzero exchange balance and a
flat zero-precedent hierarchy record, and one with a zero exchange balance and a ranked
customary hierarchy record. This verifies that the two record definitions impose no mutual
entailment. -/
theorem exchange_and_hierarchy_independently_realisable :
    (∃ (E : ExchangeLedger Bool) (H : HierarchyLedger Bool),
      E.bal false true ≠ 0 ∧ (∀ a b, H.precedents a b = 0) ∧ (∀ a b, H.rank a = H.rank b)) ∧
    (∃ (E : ExchangeLedger Bool) (H : HierarchyLedger Bool),
      (∀ a b, E.bal a b = 0) ∧ H.rank false < H.rank true ∧ H.IsCustomary 3 false true) := by
  refine ⟨?_, ?_⟩
  · refine ⟨(ExchangeLedger.zero : ExchangeLedger Bool).transfer false true 1,
      ⟨fun _ => 0, fun _ _ => 0⟩, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    simp [ExchangeLedger.transfer, ExchangeLedger.zero]
  · refine ⟨ExchangeLedger.zero,
      ⟨fun b => if b then 1 else 0, fun a b => if a = false ∧ b = true then 3 else 0⟩,
      fun _ _ => rfl, ?_, ?_⟩
    · simp
    · simp [HierarchyLedger.IsCustomary]

/-- **ILLUSTRATION (Two concrete transition relations on `RuleSet`):**
on `RuleSet`, `.hierarchical` is non-absorbing under `seasonalStep` and absorbing under
`stuckHierarchyStep`. -/
theorem hierarchy_phase_independent_of_absorbing_trap :
    (SeasonalSwitching seasonalStep .egalitarian .hierarchical ∧
      ¬ IsAbsorbing seasonalStep .hierarchical) ∧
    (IsAbsorbing stuckHierarchyStep .hierarchical ∧
      ¬ Relation.ReflTransGen stuckHierarchyStep .hierarchical .egalitarian) :=
  ⟨⟨seasonalStep_is_switching, (switching_excludes_absorbing seasonalStep_is_switching).2⟩,
    ⟨stuckHierarchyStep_hierarchical_absorbing, stuckHierarchyStep_blocks_return_to_egalitarian⟩⟩

/-! ## Section 3: Instantiating `FortyTwo.Bridge.WholeWithReadouts` (Definition & Illustration) -/

/-- **DEFINITION:** Minimal 8-state toy model pairing a visible `RuleSet` tag with two
unobserved boolean features (`openRelationalDepth`, `switchingActive`). -/
structure SocialWholeState where
  ledgerTag : RuleSet
  openRelationalDepth : Bool
  switchingActive : Bool
  deriving DecidableEq, Repr

/-- Evaluation outcomes for `SocialWholeState`. -/
inductive SocialWholeVerdict : Type
  | stuckRigidCode
  | livingSwitchingWhole
  | egalitarianOpenWhole
  deriving DecidableEq, Repr

/-- Low-dimensional readout observing only `ledgerTag`. -/
def socialLedgerReadout (_ : Unit) (s : SocialWholeState) : RuleSet :=
  s.ledgerTag

/-- Judge sensitive to `openRelationalDepth` and `switchingActive`. -/
def socialWholeJudge (s : SocialWholeState) : SocialWholeVerdict :=
  if s.openRelationalDepth = true ∨ s.switchingActive = true then
    match s.ledgerTag with
    | .hierarchical => .livingSwitchingWhole
    | .egalitarian  => .egalitarianOpenWhole
  else
    match s.ledgerTag with
    | .hierarchical => .stuckRigidCode
    | .egalitarian  => .egalitarianOpenWhole

/-- Failure / intervention categories evaluated under `42`'s four-axis escalation contract. -/
inductive SocialCodeCase : Type
  | irreversibleTrapLockIn
  | seasonalSwitchNegotiation
  | routineLedgerDispute
  | customPrecedentFriction
  deriving DecidableEq, Repr

def socialCaseProfile : SocialCodeCase → EscalationProfile
  | .irreversibleTrapLockIn    => ⟨true, true, true, true⟩
  | .seasonalSwitchNegotiation => ⟨false, false, false, false⟩
  | .routineLedgerDispute      => ⟨false, false, true, false⟩
  | .customPrecedentFriction   => ⟨false, true, false, false⟩

/-- **DEFINITION:** Minimal 8-state instantiation of `FortyTwo.Bridge.WholeWithReadouts`
with `anchorBudget := 1` and `driftSensitivity := 1`. -/
def graeberWengrowSystem : WholeWithReadouts where
  domainName := "Graeber-Wengrow Mathematical Anthropology"
  State := SocialWholeState
  WholeVal := SocialWholeState
  wholeEval := id
  wholeEval_inj := Function.injective_id
  ReadoutIdx := Unit
  ReadoutVal := RuleSet
  readout := socialLedgerReadout
  Outcome := SocialWholeVerdict
  judge := socialWholeJudge
  blindSpot := by
    refine ⟨⟨.hierarchical, false, false⟩, ⟨.hierarchical, true, true⟩,
      ?_, fun _ => rfl, ?_⟩
    · intro h; cases h
    · simp [socialWholeJudge]
  anchorBudget := 1
  anchorBudget_pos := by norm_num
  driftSensitivity := 1
  driftSensitivity_pos := by norm_num
  Case := SocialCodeCase
  caseProfile := socialCaseProfile

/-- **ILLUSTRATION (Application of `WholeWithReadouts`'s four-part schema to
`graeberWengrowSystem`):**
instantiates `schema_a` through `schema_d` of `FortyTwo.Bridge.WholeWithReadouts` on the
8-state `SocialWholeState` model. -/
theorem graeberWengrow_satisfies_unified_schema (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (¬ ∃ f : (graeberWengrowSystem.ReadoutIdx → graeberWengrowSystem.ReadoutVal) →
          graeberWengrowSystem.WholeVal,
        ∀ s, f (graeberWengrowSystem.profile s) = graeberWengrowSystem.wholeEval s) ∧
      (∀ strictPolicy :
          (graeberWengrowSystem.ReadoutIdx → graeberWengrowSystem.ReadoutVal) →
            graeberWengrowSystem.Outcome,
        ∃ x y : graeberWengrowSystem.State,
          x ≠ y ∧
          strictPolicy (graeberWengrowSystem.profile x) =
            strictPolicy (graeberWengrowSystem.profile y) ∧
          (strictPolicy (graeberWengrowSystem.profile x) ≠ graeberWengrowSystem.judge x ∨
            strictPolicy (graeberWengrowSystem.profile y) ≠ graeberWengrowSystem.judge y)) ∧
      graeberWengrowSystem.operatingWelfare θ 0 < 0 ∧
      (0 < graeberWengrowSystem.operatingOptimum θ ∧
        graeberWengrowSystem.operatingOptimum θ < graeberWengrowSystem.anchorBudget) ∧
      (∀ c : graeberWengrowSystem.Case,
        graeberWengrowSystem.IsJustifiedEscalation c ↔
          EscalationContract (graeberWengrowSystem.caseProfile c)) := by
  have hopt := graeberWengrowSystem.schema_c_good_region_interior_and_moves.2.1 θ hθ0 hθ1
  exact ⟨graeberWengrowSystem.schema_a_readouts_do_not_determine_whole,
    fun sp => graeberWengrowSystem.schema_b_strict_readout_loses_unseen sp,
    (graeberWengrowSystem.schema_b_strict_readout_collapses_welfare hθ0 hθ1).2.1,
    ⟨hopt.1, hopt.2.1⟩,
    fun c => graeberWengrowSystem.schema_d_escalation_iff c⟩

end

end FortyTwo.GraeberWengrow.Synthesis
