/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Literature.MeasureForMeasure

/-!
# Miguel de Cervantes, *Don Quixote*: An Archaic Code Applied to a Drifted World

**CONJECTURE (`donQuixoteConjecture`):** Reading *Don Quixote* (John Ormsby 1885 PD
translation) — where Alonso Quixano rigidly applies the code of knight-errantry
(*caballería andante*, calibrated to an archaic/literary feudal world `θ₀`) to early-modern
La Mancha (`θ₁`: inns, windmills, merchants, galley slaves, the Santa Hermandad) — as an
instance of `RuleLifecycleDrift` (the exact same rule-lifecycle drift structure as
*Measure for Measure*, without state enforcement power).

## What the Formal Model Proves

1. **Archaic chivalry incurs strictly positive drift loss (`quixote_chivalry_drift_gap_pos`):**
   Applying a code pinned to `θ₀` in a drifted world `θ₁ ≠ θ₀` creates exact quadratic
   welfare gap `k^2 * B^2 * (θ₁ - θ₀)^2 / (1 + k) > 0`, growing strictly with world drift.
2. **Rigid fidelity exits the good region (`quixote_rigid_chivalry_exits_good_region`):**
   Once the gap between chivalric assumptions and early-modern reality exceeds the boundary
   (e.g., freeing the galley slaves or assaulting the windmills), strict adherence produces
   negative multilevel welfare (`< 0`).
3. **Sancho Panza's pragmatic mediation as low-friction informal override
   (`sancho_pragmatic_override_beats_literalism`):**
   Sancho's local adjustments (`informalOverrideAction`) strictly improve net welfare over
   pure Quixotic literalism whenever negotiation friction stays below `γ * (2 - γ) * gap`,
   while Alonso Quixano's final deathbed renunciation of chivalry (`θ₀ ↦ θ₁`) resets the
   drift gap to `0`.
-/

namespace FortyTwo.Literature.DonQuixote

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy
open FortyTwo.Literature.MeasureForMeasure

/-- Epistemic tag: identifying *Don Quixote* with `RuleLifecycleDrift` is a conjecture. -/
def donQuixoteConjecture : ClaimStatus := .conjecture

/-- **CONJECTURE:** The archaic code of knight-errantry applied rigidly in early-modern Spain. -/
def chivalryCodeDrift (B k θ₀ θ₁ : ℝ) (hB : 0 < B) (hk : 0 < k)
    (h0a : 0 < θ₀) (h0b : θ₀ < 1) (h1a : 0 < θ₁) (h1b : θ₁ < 1) (hne : θ₀ ≠ θ₁) :
    RuleLifecycleDrift where
  label := "Code of knight-errantry applied to early-modern Spain (Cervantes, Don Quixote)"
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

/-- **Applying archaic chivalry in a drifted world incurs strictly positive quadratic welfare loss.** -/
theorem quixote_chivalry_drift_gap_pos (Q : RuleLifecycleDrift) :
    0 < ruleDriftGap Q.budget Q.sensitivity Q.foundingCondition Q.currentCondition ∧
      ruleDriftGap Q.budget Q.sensitivity Q.foundingCondition Q.currentCondition =
        Q.sensitivity ^ 2 * Q.budget ^ 2 *
          (Q.currentCondition - Q.foundingCondition) ^ 2 / (1 + Q.sensitivity) :=
  rule_lifecycle_drift_gap_pos Q

/-- **Further historical drift strictly worsens the chivalry code's welfare gap.** -/
theorem quixote_further_drift_worsens_gap {B k θ₀ θ₁ θ₂ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hdrift : |θ₁ - θ₀| < |θ₂ - θ₀|) :
    ruleDriftGap B k θ₀ θ₁ < ruleDriftGap B k θ₀ θ₂ :=
  ruleDriftGap_strictMono_drift hB hk hdrift

/-- **Rigid adherence to the obsolete chivalry code exits the good region (negative welfare).** -/
theorem quixote_rigid_chivalry_exits_good_region (Q : RuleLifecycleDrift)
    (hfar :
      goodOptimum Q.budget Q.sensitivity Q.foundingCondition *
        (Q.budget - goodOptimum Q.budget Q.sensitivity Q.foundingCondition) <
      Q.sensitivity *
        (goodOptimum Q.budget Q.sensitivity Q.foundingCondition -
          Q.currentCondition * Q.budget) ^ 2) :
    multilevelWelfare Q.budget Q.sensitivity Q.currentCondition
      (goodOptimum Q.budget Q.sensitivity Q.foundingCondition) < 0 :=
  fixed_rule_exits_good_region hfar

/-- **Sancho Panza's pragmatic override beats Quixotic literalism, and deathbed reset closes the gap.** -/
theorem sancho_pragmatic_override_beats_literalism (Q : RuleLifecycleDrift)
    {γ cPrag : ℝ}
    (hlow : cPrag < γ * (2 - γ) *
      ruleDriftGap Q.budget Q.sensitivity Q.foundingCondition Q.currentCondition) :
    0 < informalOverrideNetGain Q.budget Q.sensitivity Q.currentCondition
          Q.foundingCondition γ cPrag ∧
      ruleDriftGap Q.budget Q.sensitivity Q.currentCondition Q.currentCondition = 0 := by
  have h := informal_override_grease_regime
    (B := Q.budget) (k := Q.sensitivity) (θ := Q.currentCondition)
    (θ₀ := Q.foundingCondition) (γ := γ) (cCorr := cPrag) Q.sensitivity_pos.le
  exact ⟨h.1.mpr hlow, h.2⟩

end

end FortyTwo.Literature.DonQuixote
