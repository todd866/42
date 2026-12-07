/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy

/-!
# Shakespeare, *Measure for Measure*: Strict Enforcement of a Dormant Law

**CONJECTURE (`measureForMeasureConjecture`):** Reading *Measure for Measure* — where
Deputy Angelo revives Vienna's fourteen-year dormant capital statute against fornication
to execute Claudio, provoking informal workarounds (Escalus, the Provost, the disguised
Duke) and Angelo's own hypocritical extortion of Isabella — as an instance of the rule
lifecycle and corruption module (`FortyTwo.PoliticalEconomy`).

## What the Formal Model Proves

1. **Drift gap of a dormant statute (`dormant_statute_drift_gap_pos`):**
   A statute calibrated to founding condition `θ₀` incurs strictly positive quadratic
   welfare loss `k^2 * B^2 * (θ₁ - θ₀)^2 / (1 + k)` once Vienna drifts to `θ₁ ≠ θ₀`.
2. **Strict enforcement crosses into negative welfare (`angelo_strict_revival_negative_welfare`):**
   Once condition drift exceeds the good-region boundary, Angelo's literal revival of the
   frozen rule yields strictly negative multilevel welfare (`< 0`), making waiver/breaking
   of the dormant statute welfare-improving.
3. **Grease regime vs predatory extortion (`provost_workaround_vs_angelo_extortion`):**
   Low-friction informal overrides (the Provost's substitution, Escalus's mercy) strictly
   raise net welfare when `cCorr < γ * (2 - γ) * ruleDriftGap`, whereas high-extraction
   predatory corruption (Angelo demanding Isabella's chastity, `γ * (2 - γ) * ruleDriftGap < cExtort`)
   strictly lowers welfare even relative to the stale statute.
4. **Formal reset eliminates both drift and corruption surplus (`duke_act5_reset_closes_gap`):**
   Updating the rule to current conditions (`θ₀ ↦ θ₁`) drives `ruleDriftGap` back to `0`.
-/

namespace FortyTwo.Literature.MeasureForMeasure

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying *Measure for Measure* with the rule-lifecycle model is a conjecture. -/
def measureForMeasureConjecture : ClaimStatus := .conjecture

/-- Shared formal package for a rule frozen at founding condition `θ₀` and enforced in a
drifted world `θ₁` (reused across works, e.g., *Measure for Measure* and *Don Quixote*). -/
structure RuleLifecycleDrift where
  label : String
  status : ClaimStatus
  budget : ℝ
  budget_pos : 0 < budget
  sensitivity : ℝ
  sensitivity_pos : 0 < sensitivity
  foundingCondition : ℝ
  founding_pos : 0 < foundingCondition
  founding_lt_one : foundingCondition < 1
  currentCondition : ℝ
  current_pos : 0 < currentCondition
  current_lt_one : currentCondition < 1
  drifted : foundingCondition ≠ currentCondition

/-- **CONJECTURE:** Vienna's fourteen-year dormant fornication statute revived by Angelo. -/
def viennaDormantStatute (B k θ₀ θ₁ : ℝ) (hB : 0 < B) (hk : 0 < k)
    (h0a : 0 < θ₀) (h0b : θ₀ < 1) (h1a : 0 < θ₁) (h1b : θ₁ < 1) (hne : θ₀ ≠ θ₁) :
    RuleLifecycleDrift where
  label := "Vienna's 14-year dormant statute revived by Angelo (Shakespeare, Measure for Measure)"
  status := .conjecture
  budget := B
  budget_pos := hB
  sensitivity := k
  sensitivity_pos := hk
  foundingCondition := θ₀
  founding_pos := h0a
  founding_lt_one := h0b
  currentCondition := θ₁
  current_pos := h1a
  current_lt_one := h1b
  drifted := hne

/-- **Any drifted frozen rule incurs strictly positive quadratic welfare gap.** -/
theorem rule_lifecycle_drift_gap_pos (D : RuleLifecycleDrift) :
    0 < ruleDriftGap D.budget D.sensitivity D.foundingCondition D.currentCondition ∧
      ruleDriftGap D.budget D.sensitivity D.foundingCondition D.currentCondition =
        D.sensitivity ^ 2 * D.budget ^ 2 *
          (D.currentCondition - D.foundingCondition) ^ 2 / (1 + D.sensitivity) := by
  have hk := D.sensitivity_pos
  have hB := D.budget_pos
  have heq := ruleDriftGap_eq (B := D.budget) (k := D.sensitivity)
    (θ₀ := D.foundingCondition) (θ := D.currentCondition) (by linarith)
  refine ⟨?_, heq⟩
  rw [heq]
  have hne : D.currentCondition - D.foundingCondition ≠ 0 := sub_ne_zero.mpr D.drifted.symm
  exact div_pos
    (mul_pos (mul_pos (sq_pos_of_pos hk) (sq_pos_of_pos hB)) (sq_pos_of_ne_zero hne))
    (by linarith)

/-- **Angelo's strict revival of the dormant statute drives welfare strictly negative once
drift exceeds the good-region boundary.** -/
theorem angelo_strict_revival_negative_welfare (D : RuleLifecycleDrift)
    (hfar :
      goodOptimum D.budget D.sensitivity D.foundingCondition *
        (D.budget - goodOptimum D.budget D.sensitivity D.foundingCondition) <
      D.sensitivity *
        (goodOptimum D.budget D.sensitivity D.foundingCondition -
          D.currentCondition * D.budget) ^ 2) :
    multilevelWelfare D.budget D.sensitivity D.currentCondition
      (goodOptimum D.budget D.sensitivity D.foundingCondition) < 0 :=
  fixed_rule_exits_good_region hfar

/-- **Grease regime (Provost/Escalus) versus predatory extortion (Angelo's ransom):**
Under any partial override fraction `γ`, low-friction informal workarounds (`cGrease < γ*(2-γ)*gap`)
strictly improve welfare over rigid enforcement of the dormant statute, whereas predatory
extraction (`γ*(2-γ)*gap < cExtort`) strictly worsens welfare; formal code reset drives the
drift gap back to zero. -/
theorem provost_workaround_vs_angelo_extortion (D : RuleLifecycleDrift)
    {γ cGrease cExtort : ℝ}
    (hgrease : cGrease < γ * (2 - γ) *
      ruleDriftGap D.budget D.sensitivity D.foundingCondition D.currentCondition)
    (hextort : γ * (2 - γ) *
      ruleDriftGap D.budget D.sensitivity D.foundingCondition D.currentCondition < cExtort) :
    0 < informalOverrideNetGain D.budget D.sensitivity D.currentCondition
          D.foundingCondition γ cGrease ∧
      informalOverrideNetGain D.budget D.sensitivity D.currentCondition
          D.foundingCondition γ cExtort < 0 ∧
      ruleDriftGap D.budget D.sensitivity D.currentCondition D.currentCondition = 0 := by
  have hg := informal_override_grease_regime
    (B := D.budget) (k := D.sensitivity) (θ := D.currentCondition)
    (θ₀ := D.foundingCondition) (γ := γ) (cCorr := cGrease) D.sensitivity_pos.le
  have he := informal_override_gross_gain_eq
    (B := D.budget) (k := D.sensitivity) (θ := D.currentCondition)
    (θ₀ := D.foundingCondition) (γ := γ) (by linarith [D.sensitivity_pos])
  refine ⟨hg.1.mpr hgrease, ?_, hg.2⟩
  unfold informalOverrideNetGain
  rw [he]
  linarith

end

end FortyTwo.Literature.MeasureForMeasure
