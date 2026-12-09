/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.ErrorManagement

/-!
# The smoke-detector principle

Nesse (2005, *Natural selection and the regulation of defenses: a signal detection analysis of
the smoke detector principle*, Evolution and Human Behavior 26, 88–105 [verify]); Haselton &
Buss (2000, *Error management theory: a new perspective on biases in cross-sex mind reading*,
Journal of Personality and Social Psychology 78, 81–91), whose decision theory is formalised in
`Unification.Anthro.ErrorManagement`.

## Model (DEFINITION)

A defence (fever, vomiting, cough, anxiety) costs `c > 0` whenever it is deployed. If the
threat is real, which has probability `p`, an undeployed defence lets through a loss `L > c`.
Deploying therefore costs `c`; holding back costs `p L` in expectation.

On a finite set `Ω` of cue values with weights `μ ≥ 0` and posteriors `p x ∈ [0, 1]`, a
decision rule `d` deploys at the cues where `d x` is true. Its expected cost is
`∑ μ x · (if d x then c else p x · L)`.

## The connection to error management

Deploying when the threat is absent is a false positive; holding back when it is present is
a false negative. Relative to error management's cost accounting, the smoke detector is the
case `cFP = c`, `cFN = L − c`: the false negative's cost is the loss net of the defence cost
that holding back saves. `smokeCost_eq` shows the two expected costs differ by a constant
that does not depend on the rule, so every theorem about optimal rules carries over.

## Main results

* `deploy_diff` (ILLUSTRATION): deploy minus hold equals the error-management difference with
  `cFP = c`, `cFN = L − c`.
* `threshold_eq` (ILLUSTRATION): that error-management threshold is `c/L`.
* `deploy_iff` (DEFINITION, unfolded through `emt_act_strict_optimal_iff`; cf. Nesse 2005):
  deploying is strictly better iff `p L > c`.
* `smokeCost_eq` (PROVED): the smoke-detector cost of any rule is the error-management cost
  plus `c ∑ μ x p x`.
* `smoke_rule_optimal` (PROVED): the rule "deploy iff `p x ≥ c/L`" minimises expected cost
  over every decision rule (from `emt_rule_minimizes_expectedCost`).
* `falseAlarm_mono` (PROVED): raising the loss `L` (at fixed `c`) weakly raises the optimal
  rule's false-alarm mass.
* `falseAlarm_all` (PROVED): once `c/L` is at most every posterior, the optimal rule raises
  the alarm in every safe state: the false-alarm mass is the whole of `∑ μ x (1 − p x)`.
-/

namespace Anthro.Medicine.SmokeDetector

open Finset Unification.Anthro.ErrorManagement

noncomputable section

variable {ι : Type*}

/-- DEFINITION. Expected cost of deploying or holding back at posterior `p`. -/
def defenceCost (c L p : ℝ) (deploy : Bool) : ℝ := if deploy then c else p * L

/-- DEFINITION. Expected cost of a decision rule over the cue space. -/
def smokeCost (Ω : Finset ι) (c L : ℝ) (μ p : ι → ℝ) (d : ι → Bool) : ℝ :=
  ∑ x ∈ Ω, μ x * defenceCost c L (p x) (d x)

/-- ILLUSTRATION (rearrangement). Deploy minus hold equals the error-management difference
with `cFP = c` and `cFN = L − c`. -/
theorem deploy_diff (c L p : ℝ) :
    defenceCost c L p true - defenceCost c L p false = actCost c p - noActCost (L - c) p := by
  simp [defenceCost, actCost, noActCost]; ring

/-- ILLUSTRATION (rearrangement). The error-management threshold with these costs is `c/L`. -/
theorem threshold_eq (c L : ℝ) : emtThreshold c (L - c) = c / L := by
  unfold emtThreshold; ring_nf

/-- DEFINITION (the two costs are `c` and `p L` by definition; cf. Nesse 2005). For
`0 < c < L`, deploying the defence is strictly better than holding back iff `p L > c`. Derived
here through `emt_act_strict_optimal_iff` at `cFP = c`, `cFN = L − c`. -/
theorem deploy_iff {c L p : ℝ} (hc : 0 < c) (hcL : c < L) :
    defenceCost c L p true < defenceCost c L p false ↔ c < p * L := by
  have h := emt_act_strict_optimal_iff (p := p) hc (sub_pos.mpr hcL)
  have hd := deploy_diff c L p
  rw [threshold_eq, div_lt_iff₀ (by linarith)] at h
  constructor
  · intro hlt; exact h.mp (by linarith)
  · intro hlt; have := h.mpr hlt; linarith

/-- PROVED. The smoke-detector cost of any rule is the error-management cost with
`cFP = c`, `cFN = L − c`, plus `c ∑ μ x p x`, which does not depend on the rule. -/
theorem smokeCost_eq (Ω : Finset ι) (c L : ℝ) (μ p : ι → ℝ) (d : ι → Bool) :
    smokeCost Ω c L μ p d = expectedCost Ω c (L - c) μ p d + c * ∑ x ∈ Ω, μ x * p x := by
  rw [expectedCost_eq_sum, smokeCost, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases d x <;> simp [defenceCost, actionExpectedCost, actCost, noActCost] <;> ring

/-- PROVED. For `0 < c < L` and weights `μ ≥ 0`, the rule "deploy iff `p x ≥ c/L`"
(`emtRule c (L − c)`) minimises expected cost over every decision rule. -/
theorem smoke_rule_optimal {Ω : Finset ι} {c L : ℝ} (hc : 0 < c) (hcL : c < L)
    {μ : ι → ℝ} (hμ : ∀ x ∈ Ω, 0 ≤ μ x) (p : ι → ℝ) (d : ι → Bool) :
    smokeCost Ω c L μ p (emtRule c (L - c) p) ≤ smokeCost Ω c L μ p d := by
  rw [smokeCost_eq, smokeCost_eq]
  have := emt_rule_minimizes_expectedCost hc (sub_pos.mpr hcL) hμ p d
  linarith

/-- PROVED. With `0 < c < L₁ ≤ L₂`, weights `μ ≥ 0` and posteriors `p x ≤ 1`, the optimal
rule's false-alarm mass is weakly larger at the larger loss. -/
theorem falseAlarm_mono {Ω : Finset ι} {c L₁ L₂ : ℝ} (hc : 0 < c) (hcL : c < L₁)
    (hL : L₁ ≤ L₂) {μ p : ι → ℝ} (hμ : ∀ x ∈ Ω, 0 ≤ μ x) (hp : ∀ x ∈ Ω, p x ≤ 1) :
    falsePositiveRate Ω μ p (emtRule c (L₁ - c) p) ≤
      falsePositiveRate Ω μ p (emtRule c (L₂ - c) p) := by
  unfold falsePositiveRate
  refine sum_le_sum fun x hx => ?_
  have hw : 0 ≤ μ x * (1 - p x) := mul_nonneg (hμ x hx) (by linarith [hp x hx])
  apply mul_le_mul_of_nonneg_left _ hw
  unfold emtRule
  rw [threshold_eq, threshold_eq]
  by_cases h : c / L₁ ≤ p x
  · have : c / L₂ ≤ p x :=
      le_trans (div_le_div_of_nonneg_left hc.le (by linarith) hL) h
    simp [h, this]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]
    split_ifs <;> norm_num

/-- PROVED. If `c/L` is at most every posterior, the optimal rule deploys at every cue, so its
false-alarm mass is all of `∑ μ x (1 − p x)`: every safe state raises the alarm. -/
theorem falseAlarm_all {Ω : Finset ι} {c L : ℝ} {μ p : ι → ℝ}
    (hall : ∀ x ∈ Ω, c / L ≤ p x) :
    falsePositiveRate Ω μ p (emtRule c (L - c) p) = ∑ x ∈ Ω, μ x * (1 - p x) := by
  unfold falsePositiveRate
  refine sum_congr rfl fun x hx => ?_
  unfold emtRule
  rw [threshold_eq]
  simp [hall x hx]

end

end Anthro.Medicine.SmokeDetector
