/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Bridge.Schema
import FortyTwo.DebtOverride

/-!
# Bridge Instance 3: Ethics, Deontic Rules, and AI Guardrails

Instantiates `FortyTwo.Bridge.WholeWithReadouts` by unifying the existing `FortyTwo` ethical,
deontic, debt-override, and AI guardrail modules:

* **Whole (`State`)**: rich moral context (`MoralContext`) combining a low-dimensional deontic
  rule classification (`DeonticStatus`: forbidden / permitted / obligated, cf. von Wright 1951
  and Benzmüller et al. 2020 in `PRIOR_ART.md`) with high-dimensional moral circumstances
  (immediate life at stake, acute hardship shock, coercion).
* **Low-dimensional readouts**: statutory deontic classification (`deonticReadout`) and finite
  projection curricula (`FortyTwo.Primitives.curriculumProfile`).
* **Override / judge**: conscience / equity override (`conscienceJudge`, `DebtOverride`, and
  `Guardrails.disclosure` backed by `AppendOnlyLog`), paired with `multilevelWelfare`.
* **Escalation structure**: `Case := EscalationProfile` with `caseProfile := id`, making
  `ethicsSystem.IsJustifiedEscalation` *definitionally identical* to
  `FortyTwo.Guardrails.IsJustifiedHardStop`.

## Reused Existing Results

* `FortyTwo.Primitives`: `UndefinedGood`, `low_dim_rule_cannot_determine_good`,
  `finite_projections_cannot_equal_good`, `multilevelWelfare`, `AppendOnlyLog`.
* `FortyTwo.Guardrails`: `EscalationProfile`, `EscalationContract`, `IsJustifiedHardStop`,
  `justified_hard_stop_iff_escalation`, `hardStop_and_disclosure_weakly_dominate_taboo`,
  `most_exposed_bears_maximum_taboo_cost`.
* `FortyTwo.DebtOverride`: `debtWelfare_unique_interior_optimum`, `PeriodicDebtOverride`,
  `HardshipDebtOverride`.
* `FortyTwo.PoliticalEconomy`: `ruleDriftGap`, `vetoRouter`,
  `full_accountability_removes_deniability_incentive`.

## Epistemic Status

All theorems below are machine-checked (`ClaimStatus.proved`). Applying the model to concrete
legal, religious, or AI-deployment rules is explicitly tagged `ClaimStatus.conjecture` (or
`ClaimStatus.judgement` for operational guardrail placements in `data/guardrails.jsonl`).
-/

namespace FortyTwo.Bridge.Ethics

noncomputable section

open Finset
open FortyTwo.Primitives
open FortyTwo.Guardrails
open FortyTwo.DebtOverride
open FortyTwo.PoliticalEconomy
open FortyTwo.Bridge

/-! ## Section 1: Deontic Rules vs Undefined High-Dimensional Good -/

/-- Classical three-valued deontic modality (von Wright 1951): forbidden, permitted, obligated. -/
inductive DeonticStatus : Type
  | forbidden
  | permitted
  | obligated
  deriving DecidableEq, Repr

instance : Fintype DeonticStatus where
  elems := {.forbidden, .permitted, .obligated}
  complete s := by cases s <;> simp

/-- Encode `DeonticStatus` into `Fin 3` to reuse `FortyTwo.Primitives` cardinality theorems. -/
def DeonticStatus.toFin : DeonticStatus → Fin 3
  | .forbidden => 0
  | .permitted => 1
  | .obligated => 2

theorem DeonticStatus.toFin_injective : Function.Injective DeonticStatus.toFin := by
  intro a b h
  cases a <;> cases b <;> simp [DeonticStatus.toFin] at h ⊢

/-- **No static three-valued deontic code determines an `UndefinedGood` on any moral state space
with more than 3 states (`3 < |Ω|`):** direct reuse of
`FortyTwo.Primitives.low_dim_rule_cannot_determine_good`. -/
theorem deontic_code_cannot_determine_undefined_good {Ω Val : Type} [Fintype Ω]
    (code : Ω → DeonticStatus) (G : UndefinedGood Ω Val) (hdim : 3 < Fintype.card Ω) :
    ¬ ∃ f : DeonticStatus → Val, ∀ ω : Ω, f (code ω) = G.eval ω := by
  rintro ⟨f, hf⟩
  have hno := low_dim_rule_cannot_determine_good (fun ω => (code ω).toFin) G hdim
  apply hno
  let decode : Fin 3 → DeonticStatus
    | ⟨0, _⟩ => .forbidden
    | ⟨1, _⟩ => .permitted
    | ⟨2, _⟩ => .obligated
  refine ⟨fun k => f (decode k), fun ω => ?_⟩
  cases h : code ω <;> simp [DeonticStatus.toFin, decode, ← h, hf ω]

/-! ## Section 2: Moral Context, Deontic Readout, and Equity/Conscience Override -/

/-- Full moral situation pairing a surface statutory/deontic tag with high-dimensional context
invisible to the static rule table. -/
structure MoralContext where
  /-- Surface deontic classification under a low-dimensional rule book. -/
  statutoryTag : DeonticStatus
  /-- Whether immediate preservation of human life requires overriding the surface rule. -/
  lifeAtStake : Bool
  /-- Whether acute involuntary hardship shock applies (cf. `DebtOverride.HardshipDebtOverride`). -/
  hardshipShock : Bool
  /-- Whether the act occurs under duress or coercion. -/
  underCoercion : Bool
  deriving DecidableEq, Repr

/-- Ethical judgement output from a high-dimensional judge or equity override. -/
inductive MoralVerdict : Type
  | enforceStatute
  | grantMercyOrLifeOverride
  | discloseAndLog
  deriving DecidableEq, Repr

/-- Low-dimensional statutory readout: inspects only the surface deontic tag. -/
def deonticReadout (_ : Unit) (c : MoralContext) : DeonticStatus :=
  c.statutoryTag

/-- High-dimensional conscience / equity override judge: grants override when immediate life is
at stake or acute hardship shock applies, otherwise follows disclosure/enforcement. -/
def conscienceJudge (c : MoralContext) : MoralVerdict :=
  if c.lifeAtStake = true ∨ c.hardshipShock = true then
    .grantMercyOrLifeOverride
  else if c.statutoryTag = .forbidden then
    .enforceStatute
  else
    .discloseAndLog

/-- Ordinary forbidden breach with no life-saving or hardship circumstance. -/
def ordinaryBreach : MoralContext :=
  ⟨.forbidden, false, false, false⟩

/-- Life-saving or acute-hardship necessity carrying the exact same statutory `.forbidden` tag
(e.g. Antigone's burial, Jean Valjean's bread, or Portia's / Hammurabi §48 hardship override). -/
def necessityOverrideCase : MoralContext :=
  ⟨.forbidden, true, true, false⟩

theorem statutory_deontic_readout_merges_necessity :
    ordinaryBreach ≠ necessityOverrideCase ∧
      (∀ u : Unit, deonticReadout u ordinaryBreach = deonticReadout u necessityOverrideCase) ∧
      conscienceJudge ordinaryBreach = .enforceStatute ∧
      conscienceJudge necessityOverrideCase = .grantMercyOrLifeOverride ∧
      conscienceJudge ordinaryBreach ≠ conscienceJudge necessityOverrideCase := by
  refine ⟨by decide, fun _ => rfl, rfl, rfl, by decide⟩

/-! ## Section 3: `WholeWithReadouts` Instantiation for Ethics and Guardrails -/

/-- **CONJECTURE:** Empirical/philosophical identification of statutory deontic codes,
equity overrides, and AI guardrail rules with `ethicsSystem`. -/
def ethicsEmpiricalStatus : ClaimStatus := .conjecture

/-- The Ethics & AI Guardrails instance of `WholeWithReadouts`.
Notice `Case := EscalationProfile` and `caseProfile := id`, so
`ethicsSystem.IsJustifiedEscalation` is *definitionally equal* to
`FortyTwo.Guardrails.IsJustifiedHardStop`. -/
def ethicsSystem : WholeWithReadouts where
  domainName := "Ethics and AI Guardrails"
  State := MoralContext
  WholeVal := MoralContext
  wholeEval := id
  wholeEval_inj := Function.injective_id
  ReadoutIdx := Unit
  ReadoutVal := DeonticStatus
  readout := deonticReadout
  Outcome := MoralVerdict
  judge := conscienceJudge
  blindSpot := by
    have h := statutory_deontic_readout_merges_necessity
    exact ⟨ordinaryBreach, necessityOverrideCase, h.1, h.2.1, h.2.2.2.2⟩
  anchorBudget := 1
  anchorBudget_pos := by norm_num
  driftSensitivity := 1
  driftSensitivity_pos := by norm_num
  Case := EscalationProfile
  caseProfile := id

/-- **Definitional Identity with `FortyTwo.Guardrails`:**
`ethicsSystem.IsJustifiedEscalation p` is literally `FortyTwo.Guardrails.IsJustifiedHardStop p`. -/
theorem ethics_escalation_eq_guardrail_hard_stop (p : EscalationProfile) :
    ethicsSystem.IsJustifiedEscalation p ↔ IsJustifiedHardStop p :=
  Iff.rfl

/-- **Ethics Schema Theorem:** `ethicsSystem` satisfies the full four-part unified schema,
directly integrating `Guardrails.hardStop_and_disclosure_weakly_dominate_taboo` and
`DebtOverride.debtWelfare_unique_interior_optimum`. -/
theorem ethics_satisfies_unified_schema (prof : EscalationProfile) (rp : RegimeParams)
    (hd : 1 ≤ rp.d) (hq : rp.q ≤ 1) (hFP : 0 ≤ rp.cFP)
    (heHard : rp.eHard ≤ rp.eTaboo) (heDisc : rp.eDisc ≤ rp.eTaboo)
    (ht : 0 ≤ rp.hTaboo) (hh : rp.hDisc ≤ rp.hTaboo) :
    (¬ ∃ f : (ethicsSystem.ReadoutIdx → ethicsSystem.ReadoutVal) → ethicsSystem.WholeVal,
        ∀ s : ethicsSystem.State, f (ethicsSystem.profile s) = ethicsSystem.wholeEval s) ∧
    (∀ strictPolicy : (ethicsSystem.ReadoutIdx → ethicsSystem.ReadoutVal) → ethicsSystem.Outcome,
        ∃ x y : ethicsSystem.State,
          x ≠ y ∧
          strictPolicy (ethicsSystem.profile x) = strictPolicy (ethicsSystem.profile y) ∧
          (strictPolicy (ethicsSystem.profile x) ≠ ethicsSystem.judge x ∨
           strictPolicy (ethicsSystem.profile y) ≠ ethicsSystem.judge y)) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → ethicsSystem.operatingWelfare θ 0 < 0) ∧
    (∀ θ a : ℝ, 0 < ethicsSystem.operatingWelfare θ a → 0 < a ∧ a < ethicsSystem.anchorBudget) ∧
    (ethicsSystem.IsJustifiedEscalation prof ↔ IsJustifiedHardStop prof) ∧
    welfareTaboo rp ≤ welfareOntologicalPolicy prof rp := by
  have h := ethicsSystem.satisfies_unified_schema
  exact ⟨h.1, h.2.1.1, h.2.1.2, h.2.2.1.1, Iff.rfl,
    hardStop_and_disclosure_weakly_dominate_taboo prof rp hd hq hFP heHard heDisc ht hh⟩

end

end FortyTwo.Bridge.Ethics
