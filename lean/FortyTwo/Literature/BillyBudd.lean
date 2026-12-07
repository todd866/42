/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy

/-!
# Herman Melville, *Billy Budd*: Martial Law, Commander's Veto, and Accountability

**CONJECTURE (`billyBuddConjecture`):** Reading Captain Vere's adjudication of Billy Budd
aboard HMS *Bellipotent* during the 1797 Nore mutiny crisis — where Billy's involuntary
blow kills the falsely accusing Master-at-Arms Claggart, and Vere insists the drumhead
court must apply the rigid Mutiny Act (*"the King's"*, not *"Nature's"*) — through the
honour-swarm veto clause and commander accountability model (`FortyTwo.PoliticalEconomy`).

## What the Formal Model Proves

1. **Routing of individual verdicts (`billy_budd_verdict_routes_to_commander`):**
   Under `vetoRouter`, an individual capital verdict (`ActionKind.individualVerdict`) routes
   to `.commander` rather than mechanical rule execution (`.agent`).
2. **Deniability behind the statute skips the override (`mutiny_act_deniability_skips_veto`):**
   If Captain Vere sheds personal liability onto the Mutiny Act (`liabilityShare = 0`),
   any positive review/command risk `cReview > 0` makes skipping the natural-justice veto
   privately optimal even when exercising mercy is strictly socially optimal.
3. **Full commander accountability aligns the veto with social justice
   (`full_accountability_aligns_vere_veto`, `audited_accountability_aligns_veto`):**
   When Vere bears full accountability (`liabilityShare = 1`, with decisions preserved on an
   `AppendOnlyLog`), exercising the veto is privately optimal iff natural-justice harm
   saved (`hMartial - hMercy`) exceeds genuine wartime mutiny cost `cReview`.
4. **The tragic wartime boundary (`vere_tragic_mutiny_risk_boundary`):**
   Even under full accountability (`liabilityShare = 1`), if genuine wartime mutiny-contagion
   cost `cReview` strictly exceeds `hMartial - hMercy`, enforcing the martial statute
   becomes the commander's payoff-maximizing choice — capturing why Melville frames Vere's
   choice as a genuine tragedy rather than simple malice.
-/

namespace FortyTwo.Literature.BillyBudd

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying *Billy Budd* with the veto/accountability model is a conjecture. -/
def billyBuddConjecture : ClaimStatus := .conjecture

/-- Parameters of Captain Vere's capital verdict dilemma aboard HMS *Bellipotent*. -/
structure BellipotentCase where
  /-- Epistemic tag (`.conjecture`). -/
  status : ClaimStatus := .conjecture
  /-- Baseline naval mission value (`taskValue`). -/
  missionValue : ℝ
  /-- Perceived wartime mutiny / discipline cost of exercising clemency or deferring to the Admiral. -/
  mutinyRiskCost : ℝ
  mutinyRiskCost_pos : 0 < mutinyRiskCost
  /-- Individual-injustice harm of mechanical execution under the Mutiny Act (`hMartial`). -/
  martialExecutionHarm : ℝ
  /-- Residual harm if the commander exercises the veto / defers for natural-justice review (`hMercy`). -/
  naturalJusticeHarm : ℝ
  /-- Natural-justice override strictly reduces individual-injustice harm. -/
  veto_reduces_harm : naturalJusticeHarm < martialExecutionHarm

/-- **The veto clause routes Billy Budd's individual verdict to the commander, not the mechanical code.** -/
theorem billy_budd_verdict_routes_to_commander :
    vetoRouter .individualVerdict = .commander ∧
      unsupervisedRouter .individualVerdict = .agent :=
  ⟨rfl, rfl⟩

/-- **Plausible deniability behind the Mutiny Act incentivizes skipping the override:**
Whenever `cReview < hMartial - hMercy` (natural-justice mercy is strictly socially optimal),
setting `liabilityShare = 0` (deferring blame to *"the King's"* statutory buttons) makes
skipping the veto strictly better for the commander's private payoff. -/
theorem mutiny_act_deniability_skips_veto (C : BellipotentCase)
    (hsocial : C.mutinyRiskCost < C.martialExecutionHarm - C.naturalJusticeHarm) :
    commanderPayoff C.missionValue C.mutinyRiskCost 0 C.naturalJusticeHarm <
        commanderPayoff C.missionValue 0 0 C.martialExecutionHarm ∧
      socialPayoff C.missionValue 0 C.martialExecutionHarm <
        socialPayoff C.missionValue C.mutinyRiskCost C.naturalJusticeHarm :=
  deniability_incentivizes_skipping_veto
    C.missionValue C.mutinyRiskCost C.martialExecutionHarm C.naturalJusticeHarm
    C.mutinyRiskCost_pos hsocial

/-- **Exact partial-accountability threshold for Captain Vere:**
Exercising the commander's veto is privately optimal iff Vere's personal accountability share
meets or exceeds `mutinyRiskCost / (martialExecutionHarm - naturalJusticeHarm)`. -/
theorem vere_accountability_threshold_iff (C : BellipotentCase) (liabilityShare : ℝ) :
    commanderPayoff C.missionValue 0 liabilityShare C.martialExecutionHarm ≤
        commanderPayoff C.missionValue C.mutinyRiskCost liabilityShare C.naturalJusticeHarm ↔
      C.mutinyRiskCost / (C.martialExecutionHarm - C.naturalJusticeHarm) ≤ liabilityShare :=
  partial_liability_threshold_iff
    C.missionValue C.mutinyRiskCost liabilityShare C.martialExecutionHarm C.naturalJusticeHarm
    (sub_pos.mpr C.veto_reduces_harm)

/-- **Full accountability aligns Vere's private decision with social welfare:**
Under `liabilityShare = 1`, exercising the veto strictly beats mechanical martial execution
iff natural-justice harm saved exceeds wartime mutiny risk. -/
theorem full_accountability_aligns_vere_veto (C : BellipotentCase) :
    commanderPayoff C.missionValue 0 1 C.martialExecutionHarm <
        commanderPayoff C.missionValue C.mutinyRiskCost 1 C.naturalJusticeHarm ↔
      C.mutinyRiskCost < C.martialExecutionHarm - C.naturalJusticeHarm :=
  (full_accountability_removes_deniability_incentive
    C.missionValue C.mutinyRiskCost C.martialExecutionHarm C.naturalJusticeHarm).2

/-- **Audit-log accountability:** when the drumhead court record is preserved on an
`AppendOnlyLog` and the commander carries full accountability (`liabilityShare = 1`),
the natural-justice veto strictly dominates whenever `mutinyRiskCost < harmSaved`. -/
theorem audited_accountability_aligns_vere_veto {Ctx Act Log : Type*}
    (L : AppendOnlyLog Ctx Act Log) (hist : EventLog Ctx Act)
    (harmOf : EventLog Ctx Act → ℝ) (C : BellipotentCase)
    (hrec : harmOf hist = C.martialExecutionHarm)
    (hworth : C.mutinyRiskCost < C.martialExecutionHarm - C.naturalJusticeHarm) :
    commanderPayoff C.missionValue 0 1 (harmOf (L.read (L.replay hist))) <
      commanderPayoff C.missionValue C.mutinyRiskCost 1 C.naturalJusticeHarm :=
  accountability_with_audit_log L hist harmOf
    C.missionValue C.mutinyRiskCost C.martialExecutionHarm C.naturalJusticeHarm hrec hworth

/-- **Melville's tragic boundary:** even under full accountability (`liabilityShare = 1`),
if wartime mutiny-contagion risk strictly exceeds the individual-injustice harm saved
(`hMartial - hMercy < cReview`), enforcing the martial statute strictly dominates the veto. -/
theorem vere_tragic_mutiny_risk_boundary (C : BellipotentCase)
    (hmutiny : C.martialExecutionHarm - C.naturalJusticeHarm < C.mutinyRiskCost) :
    commanderPayoff C.missionValue C.mutinyRiskCost 1 C.naturalJusticeHarm <
      commanderPayoff C.missionValue 0 1 C.martialExecutionHarm := by
  unfold commanderPayoff
  linarith

end

end FortyTwo.Literature.BillyBudd
