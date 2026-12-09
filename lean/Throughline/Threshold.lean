/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Unification.Anthro.ErrorManagement
import Anthro.Swarm.Veto
import FortyTwo.PoliticalEconomy
import FortyTwo.Literature.BillyBudd

/-!
# Throughline: the veto decision is an error-management decision

The error-management threshold of the upstream library
(`Unification.Anthro.ErrorManagement.emt_act_optimal_iff`: act iff `p ≥ cFP / (cFP + cFN)`)
and the partial-liability threshold for a commander's veto (proved twice in this
repository, as `Unification.Anthro.Swarm.Veto.partial_liability_threshold_iff` and
`FortyTwo.PoliticalEconomy.partial_liability_threshold_iff`; the literature modules on
Captain Vere and Victor Frankenstein use the second) are the same decision.

* `affine_threshold_iff` is the one lemma: a gain `slope · t - cost` with positive slope is
  non-negative iff `t ≥ cost / slope`.
* `emt_gain_affine` and `veto_gain_affine` put both decisions in that form.
* `veto_decision_iff_error_management` is the bridge proper: for every liability share
  `ℓ`, enforcing the veto is privately optimal iff the error-management rule acts at
  posterior `ℓ` with false-positive cost `cReview` and false-negative cost
  `(hUnsup - hVeto) - cReview`. No positivity is needed.
* `veto_threshold_eq_emtThreshold`: hence the liability threshold
  `cReview / (hUnsup - hVeto)` is the error-management threshold for those costs.
* `commanderPayoff_copies_agree` (DEFINITION): the two `commanderPayoff` definitions in
  this repository are the same function, so the bridge applies to both.

Labels: PROVED except where marked DEFINITION.
-/

namespace Unification.Throughline.Threshold

open Unification.Anthro.ErrorManagement

/-- PROVED. **The one threshold lemma.** With a positive slope, the affine gain
`slope · t - cost` is non-negative iff `t` is at least `cost / slope`.
Proof: the general lemma `Unification.Anthro.ErrorManagement.affine_threshold_iff` in the upstream package `whole`. -/
theorem affine_threshold_iff {slope cost t : ℝ} (hs : 0 < slope) :
    0 ≤ slope * t - cost ↔ cost / slope ≤ t :=
  Unification.Anthro.ErrorManagement.affine_threshold_iff hs

/-- DEFINITION (the costs unfolded). The error-management gain from acting is affine in the posterior `p`, with
slope `cFP + cFN` and cost `cFP`.
Proof: the general lemma `Unification.Anthro.ErrorManagement.emt_gain_affine` in the upstream package `whole`. -/
theorem emt_gain_affine (cFP cFN p : ℝ) :
    noActCost cFN p - actCost cFP p = (cFP + cFN) * p - cFP :=
  Unification.Anthro.ErrorManagement.emt_gain_affine cFP cFN p

/-- PROVED. The upstream error-management theorem recovered from the one lemma. -/
theorem emt_from_affine {cFP cFN p : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) :
    actCost cFP p ≤ noActCost cFN p ↔ emtThreshold cFP cFN ≤ p := by
  have h := Unification.Anthro.ErrorManagement.affine_threshold_iff
    (slope := cFP + cFN) (cost := cFP) (t := p) (add_pos hFP hFN)
  rw [← Unification.Anthro.ErrorManagement.emt_gain_affine, sub_nonneg] at h
  exact h

/-- DEFINITION (the payoff unfolded). The commander's gain from enforcing the veto is affine in the liability share
`ℓ`, with slope `hUnsup - hVeto` (harm saved) and cost `cReview`. -/
theorem veto_gain_affine (taskValue cReview ℓ hUnsup hVeto : ℝ) :
    Unification.Anthro.Swarm.Veto.commanderPayoff taskValue cReview ℓ hVeto -
        Unification.Anthro.Swarm.Veto.commanderPayoff taskValue 0 ℓ hUnsup =
      (hUnsup - hVeto) * ℓ - cReview := by
  unfold Unification.Anthro.Swarm.Veto.commanderPayoff
  ring

/-- DEFINITION. The two `commanderPayoff` definitions (swarm veto, political economy) are
the same function: the bridge below applies verbatim to both copies. -/
theorem commanderPayoff_copies_agree :
    Unification.Anthro.Swarm.Veto.commanderPayoff =
      FortyTwo.PoliticalEconomy.commanderPayoff := by
  funext taskValue reviewCost liabilityShare harm
  unfold Unification.Anthro.Swarm.Veto.commanderPayoff
    FortyTwo.PoliticalEconomy.commanderPayoff
  rfl

/-- PROVED. **The veto decision is an error-management decision.** For every liability
share `ℓ`, enforcing the veto is privately optimal for the commander iff acting has
expected cost no greater than not acting in the error-management problem with posterior
`ℓ`, false-positive cost `cReview` and false-negative cost `(hUnsup - hVeto) - cReview`. -/
theorem veto_decision_iff_error_management (taskValue cReview ℓ hUnsup hVeto : ℝ) :
    Unification.Anthro.Swarm.Veto.commanderPayoff taskValue 0 ℓ hUnsup ≤
        Unification.Anthro.Swarm.Veto.commanderPayoff taskValue cReview ℓ hVeto ↔
      actCost cReview ℓ ≤ noActCost ((hUnsup - hVeto) - cReview) ℓ := by
  unfold Unification.Anthro.Swarm.Veto.commanderPayoff actCost noActCost
  constructor <;> intro h <;> nlinarith

/-- PROVED. The same bridge for the political-economy copy used by the literature
modules. -/
theorem veto_decision_iff_error_management' (taskValue cReview ℓ hUnsup hVeto : ℝ) :
    FortyTwo.PoliticalEconomy.commanderPayoff taskValue 0 ℓ hUnsup ≤
        FortyTwo.PoliticalEconomy.commanderPayoff taskValue cReview ℓ hVeto ↔
      actCost cReview ℓ ≤ noActCost ((hUnsup - hVeto) - cReview) ℓ := by
  rw [← commanderPayoff_copies_agree]
  exact veto_decision_iff_error_management taskValue cReview ℓ hUnsup hVeto

/-- PROVED. **The liability threshold is an error-management threshold.**
`cReview / (hUnsup - hVeto) = emtThreshold cReview ((hUnsup - hVeto) - cReview)`. -/
theorem veto_threshold_eq_emtThreshold (cReview hUnsup hVeto : ℝ) :
    cReview / (hUnsup - hVeto) = emtThreshold cReview ((hUnsup - hVeto) - cReview) := by
  unfold emtThreshold
  congr 1
  ring

/-- PROVED. **The swarm-veto threshold theorem recovered from the upstream
error-management theorem.** When review is costly but cheaper than the harm it saves
(`0 < cReview < hUnsup - hVeto`), enforcing the veto is privately optimal iff
`cReview / (hUnsup - hVeto) ≤ ℓ`; derived from `emt_act_optimal_iff`, not from
`partial_liability_threshold_iff`. -/
theorem veto_threshold_from_emt {taskValue cReview ℓ hUnsup hVeto : ℝ}
    (hrev : 0 < cReview) (hsave : cReview < hUnsup - hVeto) :
    Unification.Anthro.Swarm.Veto.commanderPayoff taskValue 0 ℓ hUnsup ≤
        Unification.Anthro.Swarm.Veto.commanderPayoff taskValue cReview ℓ hVeto ↔
      cReview / (hUnsup - hVeto) ≤ ℓ := by
  rw [veto_decision_iff_error_management, veto_threshold_eq_emtThreshold]
  exact emt_act_optimal_iff hrev (by linarith)

/-- PROVED. **Captain Vere's decision as an error-management decision.** In any
`BellipotentCase` of the Billy Budd module, exercising the veto is privately optimal for
Vere at accountability share `ℓ` iff the error-management rule acts at posterior `ℓ` with
false-positive cost the mutiny-risk cost and false-negative cost the harm saved by the
veto less that cost. (The identification of the novel's situation with this model is the
Billy Budd module's own CONJECTURE; this theorem is about the model.) -/
theorem vere_decision_iff_error_management (C : FortyTwo.Literature.BillyBudd.BellipotentCase)
    (ℓ : ℝ) :
    FortyTwo.PoliticalEconomy.commanderPayoff C.missionValue 0 ℓ C.martialExecutionHarm ≤
        FortyTwo.PoliticalEconomy.commanderPayoff C.missionValue C.mutinyRiskCost ℓ
          C.naturalJusticeHarm ↔
      actCost C.mutinyRiskCost ℓ ≤
        noActCost ((C.martialExecutionHarm - C.naturalJusticeHarm) - C.mutinyRiskCost) ℓ :=
  veto_decision_iff_error_management' C.missionValue C.mutinyRiskCost ℓ
    C.martialExecutionHarm C.naturalJusticeHarm

end Unification.Throughline.Threshold
