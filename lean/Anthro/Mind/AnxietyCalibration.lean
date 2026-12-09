/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Medicine.SmokeDetector

/-!
# Calibrating an alarm to a harsh environment, then moving to a safe one

Nesse (2005, *Natural selection and the regulation of defenses: a signal detection analysis of
the smoke detector principle*, Evolution and Human Behavior 26, 88–105 [verify]); Marks &
Nesse (1994, *Fear and fitness: an evolutionary analysis of anxiety disorders*, Ethology and
Sociobiology 15, 247–261 [verify]). The defence rule is reused from
`Anthro.Medicine.SmokeDetector`, which reduces it to error management.

## Model (DEFINITION)

An alarm (anxiety) costs `c > 0` when raised; a real threat left unanswered costs `L > c`. On a
finite set of cues with weights `μ ≥ 0` and threat posteriors `p x ≤ 1`, the optimal rule
raises the alarm iff `p x ≥ c/L` (`smoke_rule_optimal`). A person calibrated in a harsh
environment (loss `L_old`) who now lives in a safer one (loss `L_new` with `c < L_new ≤ L_old`)
keeps the old rule.

## Main results

* `threshold_strictAnti` (ILLUSTRATION): harsher environments (larger `L`) select strictly
  lower thresholds `c/L`.
* `harsh_more_alarms` (ILLUSTRATION, an instance of `falseAlarm_mono`): the harsher optimum
  has weakly more false-alarm mass.
* `excess_falseAlarm` (PROVED): the old rule's false-alarm mass exceeds the new optimum's by
  exactly `∑ μ x (1 − p x)` over the cues with `c/L_old ≤ p x < c/L_new`.
* `excess_cost` (PROVED): in the new environment the old rule costs exactly
  `∑ μ x (c − p x L_new)` more over the same cues, and the excess is nonnegative.
-/

namespace Anthro.Mind.AnxietyCalibration

open Finset Unification.Anthro.ErrorManagement Anthro.Medicine.SmokeDetector

noncomputable section

variable {ι : Type*}

/-- DEFINITION. The cues on which the old rule alarms and the new optimum does not. -/
def Excess (c Lold Lnew p : ℝ) : Prop := c / Lold ≤ p ∧ p < c / Lnew

/-- DEFINITION (helper). Decidability of `Excess`, for use in sums. -/
instance (c Lold Lnew p : ℝ) : Decidable (Excess c Lold Lnew p) := by
  unfold Excess; infer_instance

/-- ILLUSTRATION (order fact). For `c > 0` and `0 < L₁ < L₂`: `c/L₂ < c/L₁`. -/
theorem threshold_strictAnti {c L₁ L₂ : ℝ} (hc : 0 < c) (h₁ : 0 < L₁) (h : L₁ < L₂) :
    c / L₂ < c / L₁ :=
  div_lt_div_of_pos_left hc h₁ h

/-- ILLUSTRATION (instance of `falseAlarm_mono`). The harsher optimum has weakly more
false-alarm mass. -/
theorem harsh_more_alarms {Ω : Finset ι} {c Lnew Lold : ℝ} (hc : 0 < c) (hcL : c < Lnew)
    (hL : Lnew ≤ Lold) {μ p : ι → ℝ} (hμ : ∀ x ∈ Ω, 0 ≤ μ x) (hp : ∀ x ∈ Ω, p x ≤ 1) :
    falsePositiveRate Ω μ p (emtRule c (Lnew - c) p) ≤
      falsePositiveRate Ω μ p (emtRule c (Lold - c) p) :=
  falseAlarm_mono hc hcL hL hμ hp

/-- PROVED. Excess false-alarm mass of the old rule in the new environment. -/
theorem excess_falseAlarm {Ω : Finset ι} {c Lold Lnew : ℝ} (hc : 0 < c) (hn : 0 < Lnew)
    (hL : Lnew ≤ Lold) (μ p : ι → ℝ) :
    falsePositiveRate Ω μ p (emtRule c (Lold - c) p) -
        falsePositiveRate Ω μ p (emtRule c (Lnew - c) p) =
      ∑ x ∈ Ω, μ x * (1 - p x) * (if Excess c Lold Lnew (p x) then 1 else 0) := by
  have hmono : c / Lold ≤ c / Lnew := div_le_div_of_nonneg_left hc.le hn hL
  unfold falsePositiveRate emtRule
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [threshold_eq, threshold_eq]
  unfold Excess
  by_cases h1 : c / Lold ≤ p x <;> by_cases h2 : c / Lnew ≤ p x <;> simp [h1, h2]
  linarith

/-- PROVED. Excess expected cost of the old rule in the new environment, and its sign. -/
theorem excess_cost {Ω : Finset ι} {c Lold Lnew : ℝ} (hc : 0 < c) (hn : 0 < Lnew)
    (hL : Lnew ≤ Lold) {μ : ι → ℝ} (hμ : ∀ x ∈ Ω, 0 ≤ μ x) (p : ι → ℝ) :
    smokeCost Ω c Lnew μ p (emtRule c (Lold - c) p) -
        smokeCost Ω c Lnew μ p (emtRule c (Lnew - c) p) =
      ∑ x ∈ Ω, μ x * (if Excess c Lold Lnew (p x) then c - p x * Lnew else 0) ∧
    0 ≤ ∑ x ∈ Ω, μ x * (if Excess c Lold Lnew (p x) then c - p x * Lnew else 0) := by
  have hmono : c / Lold ≤ c / Lnew := div_le_div_of_nonneg_left hc.le hn hL
  constructor
  · unfold smokeCost emtRule
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [threshold_eq, threshold_eq]
    unfold Excess defenceCost
    by_cases h1 : c / Lold ≤ p x
    · by_cases h2 : c / Lnew ≤ p x
      · simp [h1, h2]
      · have h3 : p x < c / Lnew := not_le.mp h2
        simp only [h1, h2, h3, decide_true, decide_false, and_self, if_true, if_false,
          Bool.false_eq_true]
        ring
    · have h2 : ¬ c / Lnew ≤ p x := fun h => h1 (hmono.trans h)
      simp [h1, h2]
  · refine sum_nonneg fun x hx => mul_nonneg (hμ x hx) ?_
    unfold Excess
    split_ifs with h
    · have := h.2
      rw [lt_div_iff₀ hn] at this
      linarith
    · exact le_rfl

end

end Anthro.Mind.AnxietyCalibration
