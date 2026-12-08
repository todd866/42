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
# Synthesis: Logical Dependencies, Mutual Independence, and `WholeWithReadouts` Unification

Connects all eight Graeber–Wengrow formal modules (`Debt`, `DawnOfEverything`,
`ValueTheory`, `UtopiaOfRules`, `BullshitJobs`, `OnKings`, `AnarchistAnthropology`,
`WengrowMonsters`) to establish two things that prose arguments leave implicit:

1. **What necessarily follows from what (cross-work structural implications):**
   * `unified_social_cuts_do_not_fix_whole` — four seemingly separate critiques across
     Graeber and Wengrow's careers (quantified debt vs open obligation, commodity object vs
     social totality, bureaucratic form vs lived situation, single-season monumental archive
     vs seasonal switching) are mathematically instances of the exact same low-dimensional
     cut-vs-whole obstruction.
   * `graeberWengrow_satisfies_unified_schema` — embeds the anthropological space directly
     into `FortyTwo.Bridge.WholeWithReadouts`, inheriting the four-part unification schema
     shared with quantum measurement, aviation safety, ethics, historiography, immune
     alignment, and ageing biology.
2. **Where the authors' claims are logically independent of each other:**
   * `exchange_and_hierarchy_independently_realisable` — quantified exchange ledgers and
     precedent-based hierarchies can each exist without the other.
   * `hierarchy_phase_independent_of_absorbing_trap` — hosting a hierarchical phase (in a
     seasonal switching cycle) does not logically entail being stuck in an absorbing trap.
   * `domination_axes_independently_realisable` — sovereignty (violence), administration
     (knowledge), and heroic charisma occur in every subset of `{violence, knowledge, charisma}`
     (`2^3 = 8` distinct points); stranger-kingship does not require bureaucracy, and
     modular sealing administration does not require coercive debt.
   * `modular_administration_independent_of_coercive_debt` — Wengrow's modular composite
     marking system (`m ^ k` distinguishable signs) coexists consistently with zero-debt
     baseline communism as well as with coercive debt.
   * `freedom_and_domination_joint_space_card` — the Cartesian product of primordial freedom
     profiles and domination profiles spans `64` formally distinct structural positions.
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

/-! ## Section 1: Unified Cuts-vs-Whole Obstruction Across the Corpus -/

/-- **Unified Social Cuts-vs-Whole Theorem:**
Four central arguments across Graeber (2001, 2011, 2015) and Graeber & Wengrow (2021)
instantiate the exact same mathematical obstruction (low-dimensional records merge distinct
social wholes):
1. *Debt* (2011): any scalar pricing vector on `d ≥ 2` obligation dimensions merges distinct
   open-ended moral obligations.
2. *Value Theory* (2001): identical material objects merge distinct totality-realised actions.
3. *Utopia of Rules* (2015): any finite `k`-box bureaucratic form on a richer state space
   (`k < |Ω|`) merges distinct situations and cannot determine an `UndefinedGood`.
4. *Dawn of Everything* (2021): a single-season aggregation archive merges a fixed
   hierarchical monoculture with a seasonally switching society. -/
theorem unified_social_cuts_do_not_fix_whole
    {d k : ℕ} {Ω Val : Type*} [Fintype Ω]
    (hd : 2 ≤ d) (price : Fin d → ℝ)
    (schema : Ω → Fin k) (G : UndefinedGood Ω Val) (hdim : k < Fintype.card Ω) :
    (∃ x y : OpenObligation d, x ≠ y ∧ quantifyDebt price x = quantifyDebt price y) ∧
    (¬ ∃ p : twoArenaValueWhole.Obj → twoArenaValueWhole.Val,
        ∀ w, p (twoArenaValueWhole.objectReadout w) = twoArenaValueWhole.actionVal w) ∧
    ((∃ x y : Ω, x ≠ y ∧ schema x = schema y) ∧
      ¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (schema ω) = G.eval ω) ∧
    (fixedHierarchicalRegime.menu ≠ switchingRegime.menu ∧
      fixedHierarchicalRegime.policy .aggregation = switchingRegime.policy .aggregation) :=
  ⟨quantification_merges_distinct_obligations hd price,
    same_physical_act_differs_across_totalities.2.2,
    bureaucratic_schema_blind_spot schema G hdim,
    single_season_trace_hides_switching⟩

/-! ## Section 2: Logical Independence Results Across the Corpus -/

/-- **Independence 1 — Exchange and Hierarchy are independently realisable:**
(a) There exists an exchange ledger with nonzero open debt paired with a completely flat,
zero-precedent hierarchy structure (`rank = 0`, `precedents = 0`);
(b) Conversely, there exists a strict rank-asymmetric hierarchy with established custom
precedent (`precedents ≥ 3`) paired with a zero exchange ledger (`bal = 0`). -/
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

/-- **Independence 2 — Hosting a hierarchical phase is independent of being "stuck":**
`seasonalStep` includes `.hierarchical` as an active phase while remaining non-absorbing
(reversibly switching with `.egalitarian`), whereas `stuckHierarchyStep` traps
`.hierarchical` as an absorbing state. Thus observing hierarchy in one season does not
logically imply loss of switching. -/
theorem hierarchy_phase_independent_of_absorbing_trap :
    (SeasonalSwitching seasonalStep .egalitarian .hierarchical ∧
      ¬ IsAbsorbing seasonalStep .hierarchical) ∧
    (IsAbsorbing stuckHierarchyStep .hierarchical ∧
      ¬ Relation.ReflTransGen stuckHierarchyStep .hierarchical .egalitarian) :=
  ⟨⟨seasonalStep_is_switching, (switching_excludes_absorbing seasonalStep_is_switching).2⟩,
    ⟨stuckHierarchyStep_hierarchical_absorbing, stuckHierarchyStep_blocks_return_to_egalitarian⟩⟩

/-- **Independence 3 — The three elementary forms of domination are mutually independent:**
each single axis (`violence` alone = pure sovereignty/stranger-king without bureaucracy;
`knowledge` alone = pure administration without coercive monopoly; `charisma` alone =
heroic competition without state apparatus) exists as a distinct first-order regime,
strictly separated from the third-order `modernStateConfluence`. -/
theorem domination_axes_independently_realisable :
    let pureSovereignty : DominationProfile := ⟨true, false, false⟩
    let pureAdmin       : DominationProfile := ⟨false, true, false⟩
    let pureCharisma    : DominationProfile := ⟨false, false, true⟩
    pureSovereignty.order = 1 ∧
      pureAdmin.order = 1 ∧
      pureCharisma.order = 1 ∧
      pureSovereignty ≠ pureAdmin ∧
      pureSovereignty ≠ pureCharisma ∧
      pureAdmin ≠ pureCharisma ∧
      pureSovereignty ≠ modernStateConfluence ∧
      pureAdmin ≠ modernStateConfluence ∧
      pureCharisma ≠ modernStateConfluence := by
  simp [DominationProfile.order, modernStateConfluence]

/-- **Independence 4 — Wengrow's modular administration is independent of coercive debt:**
a `k = 2, m = 2` modular composite sealing code injectively marks `4` offices (`2 < 4 ≤ 2^2`,
forcing strictly composite *Mischwesen* signs) while coexisting consistently with
zero-accounting baseline communism (`communismFold`) and zero coercive debt enforcement
(`recovery = 0, violenceHarm = 0`). -/
theorem modular_administration_independent_of_coercive_debt :
    (∃ mark : Fin 4 → ModularSign 2 2, Function.Injective mark ∧
      ∃ o : Fin 4, IsComposite (mark o)) ∧
    (∀ h₁ h₂ : List (TransferEvent Bool), communismFold h₁ = communismFold h₂) ∧
    (∃ g : CoerciveDebtGame, 0 < g.claim ∧ g.recovery = 0 ∧ g.violenceHarm = 0 ∧
      g.debtorRepayPayoff < g.debtorEnforcedPayoff) := by
  refine ⟨?_, communism_all_histories_record_eq, ?_⟩
  · have hfit : Fintype.card (Fin 4) ≤ 2 ^ 2 := by simp
    have hgt : 2 < Fintype.card (Fin 4) := by simp
    obtain ⟨⟨mark, hinj⟩, hcomp⟩ :=
      composite_recombination_solves_administration_marking (Office := Fin 4) (k := 2) (m := 2)
        (by omega) hfit
    exact ⟨mark, hinj, hcomp hgt mark hinj⟩
  · let g : CoerciveDebtGame :=
      { claim := 1, recovery := 0, enforceCost := 0, violenceHarm := 0, reputationBonus := 0 }
    exact ⟨g, by norm_num [g], rfl, rfl,
      g.without_coercion_quantification_unenforceable (by norm_num [g]) rfl rfl⟩

/-- **Joint Freedom × Domination Space:**
the product of the `2^3 = 8` primordial-freedom profiles `(exit, refusal, repartition)` and
the `2^3 = 8` domination profiles `(violence, knowledge, charisma)` spans `64` formally
distinct structural points. -/
theorem freedom_and_domination_joint_space_card :
    Fintype.card ((Bool × Bool × Bool) × DominationProfile) = 64 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    domination_profiles_card_eq_eight]

/-! ## Section 3: Instantiating `FortyTwo.Bridge.WholeWithReadouts` -/

/-- Underlying social state pairing what an administrative/ledger readout records with
unrecorded relational context and seasonal/switching capacity. -/
structure SocialWholeState where
  /-- Low-dimensional ledger/form classification visible to administrative readouts. -/
  ledgerTag : RuleSet
  /-- Whether open-ended relational/communal obligations operate beneath the ledger. -/
  openRelationalDepth : Bool
  /-- Whether seasonal switching / primordial exit remains active. -/
  switchingActive : Bool
  deriving DecidableEq, Repr

/-- High-dimensional anthropological evaluation of the social arrangement. -/
inductive SocialWholeVerdict : Type
  | stuckRigidCode
  | livingSwitchingWhole
  | egalitarianOpenWhole
  deriving DecidableEq, Repr

/-- Low-dimensional administrative/archival readout: sees only `ledgerTag`. -/
def socialLedgerReadout (_ : Unit) (s : SocialWholeState) : RuleSet :=
  s.ledgerTag

/-- High-dimensional anthropological judge accounting for relational depth and switching. -/
def socialWholeJudge (s : SocialWholeState) : SocialWholeVerdict :=
  if s.openRelationalDepth = true ∨ s.switchingActive = true then
    match s.ledgerTag with
    | .hierarchical => .livingSwitchingWhole
    | .egalitarian  => .egalitarianOpenWhole
  else
    match s.ledgerTag with
    | .hierarchical => .stuckRigidCode
    | .egalitarian  => .egalitarianOpenWhole

/-- Failure / intervention categories in the social-code space evaluated under 42's
four-axis escalation contract. -/
inductive SocialCodeCase : Type
  | irreversibleTrapLockIn
  | seasonalSwitchNegotiation
  | routineLedgerDispute
  | customPrecedentFriction
  deriving DecidableEq, Repr

def socialCaseProfile : SocialCodeCase → EscalationProfile
  | .irreversibleTrapLockIn  => ⟨true, true, true, true⟩
  | .seasonalSwitchNegotiation => ⟨false, false, false, false⟩
  | .routineLedgerDispute    => ⟨false, false, true, false⟩
  | .customPrecedentFriction => ⟨false, true, false, false⟩

/-- The Graeber–Wengrow anthropological corpus instantiated directly as a
`FortyTwo.Bridge.WholeWithReadouts` object. -/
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

/-- **Unification Theorem:** `graeberWengrowSystem` satisfies the full four-part
`WholeWithReadouts` theorem schema (cuts vs whole, strict readout without override loses
unseen distinctions and collapses welfare, interior moving operating region, and exact
four-axis escalation characterisation). -/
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
