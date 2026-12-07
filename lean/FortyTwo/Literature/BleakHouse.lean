/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.DebtOverride
import FortyTwo.PoliticalEconomy
import FortyTwo.Literature.MeasureForMeasure

/-!
# Charles Dickens, *Bleak House*: Jarndyce and Enforcement Whose Process Outlives Its Purpose

**CONJECTURE (`bleakHouseConjecture`):** Reading *Jarndyce and Jarndyce* in the High Court
of Chancery (*"The one great principle of the English law is to make business for itself"*,
*"the whole estate is found to have been absorbed in costs"*, *"Suffer any wrong that can be
done you rather than come here!"*) through `FortyTwo.DebtOverride`,
`FortyTwo.PoliticalEconomy`, and `FortyTwo.Literature.MeasureForMeasure`.

## What the Formal Model Proves

1. **Unreset Chancery process eventually absorbs any finite estate
   (`jarndyce_unreset_process_exhausts_estate`):**
   Modeling per-term legal fee drain `r > 0` via `DebtOverride.unresetDrift`, any finite
   estate `S` is eventually exhausted (`driftWelfare S c (unresetDrift r t) < 0`), whereas a
   bounded periodic termination override (`PeriodicDebtOverride`) preserves strictly positive
   net estate value for all `t : ℕ`.
2. **Procedural drift grows strictly with historical distance
   (`chancery_procedure_drift_grows_quadratically`):**
   Instantiating `RuleLifecycleDrift` for a Chancery suit whose originating will sits at `θ₀`
   proves the quadratic welfare gap `k^2 * B^2 * (θ₁ - θ₀)^2 / (1 + k) > 0` grows strictly as
   generations pass (`ruleDriftGap_strictMono_drift`).
3. **Litigant compliance effort is strictly wasteful under an illegible self-perpetuating court
   (`richard_carstone_litigation_strictly_wasteful`):**
   Under an `IllegibleTribunal` (where *"no man alive knows what it means"*), every unit of
   effort Richard Carstone invests in pursuing the suit strictly lowers his payoff without
   improving the outcome.
-/

namespace FortyTwo.Literature.BleakHouse

noncomputable section

open FortyTwo.Primitives
open FortyTwo.DebtOverride
open FortyTwo.PoliticalEconomy
open FortyTwo.Literature.MeasureForMeasure

/-- Epistemic tag: identifying *Bleak House* (*Jarndyce and Jarndyce*) with an unreset
self-perpetuating enforcement process is a conjecture. -/
def bleakHouseConjecture : ClaimStatus := .conjecture

/-- A bounded procedural sunset / judicial termination rule capping suit duration at `T > 0`
terms (contrasted with Chancery's unreset perpetuation). -/
def boundedChancerySunset (T : ℕ) (hT : 0 < T) : PeriodicDebtOverride where
  name := "Bounded procedural sunset / settlement override (contrast to Jarndyce v. Jarndyce)"
  period := T
  period_pos := hT
  status := .conjecture

/-- **Jarndyce's unreset fee accumulation exhausts any finite estate, whereas a bounded
sunset preserves positive net value forever.** -/
theorem jarndyce_unreset_process_exhausts_estate (T : ℕ) (hT : 0 < T)
    {estate feeCoeff feeRate : ℝ} (hc : 0 < feeCoeff) (hr : 0 < feeRate)
    (hsafe : feeCoeff * driftCeiling (boundedChancerySunset T hT) feeRate < estate) :
    (∀ t : ℕ, 0 < driftWelfare estate feeCoeff
      (periodicResetDrift (boundedChancerySunset T hT) feeRate t)) ∧
    (∀ t : ℕ, T ≤ t →
      driftWelfare estate feeCoeff (unresetDrift feeRate t) <
        driftWelfare estate feeCoeff
          (periodicResetDrift (boundedChancerySunset T hT) feeRate t)) ∧
    (∃ t : ℕ, driftWelfare estate feeCoeff (unresetDrift feeRate t) < 0) :=
  periodic_reset_welfare_dominates_strict (boundedChancerySunset T hT) hc hr hsafe

/-- **CONJECTURE:** *Jarndyce and Jarndyce* instantiated as `RuleLifecycleDrift`:
a Chancery suit frozen at the originating testator's world `θ₀` and dragged across drifted
generations `θ₁`. -/
def jarndyceSuitDrift (B k θ₀ θ₁ : ℝ) (hB : 0 < B) (hk : 0 < k)
    (h0a : 0 < θ₀) (h0b : θ₀ < 1) (h1a : 0 < θ₁) (h1b : θ₁ < 1) (hne : θ₀ ≠ θ₁) :
    RuleLifecycleDrift where
  label := "Jarndyce and Jarndyce Chancery suit (Charles Dickens, Bleak House)"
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

/-- **Generational drift strictly worsens the Chancery gap, and formal termination/reset
eliminates it.** -/
theorem chancery_procedure_drift_grows_quadratically
    {B k θ₀ θ₁ θ₂ : ℝ} (hB : 0 < B) (hk : 0 < k)
    (h0a : 0 < θ₀) (h0b : θ₀ < 1) (h1a : 0 < θ₁) (h1b : θ₁ < 1) (hne : θ₀ ≠ θ₁)
    (hfurther : |θ₁ - θ₀| < |θ₂ - θ₀|) :
    let J := jarndyceSuitDrift B k θ₀ θ₁ hB hk h0a h0b h1a h1b hne
    0 < ruleDriftGap J.budget J.sensitivity J.foundingCondition J.currentCondition ∧
      ruleDriftGap B k θ₀ θ₁ < ruleDriftGap B k θ₀ θ₂ ∧
      ruleDriftGap B k θ₁ θ₁ = 0 := by
  dsimp only
  let J := jarndyceSuitDrift B k θ₀ θ₁ hB hk h0a h0b h1a h1b hne
  exact ⟨(rule_lifecycle_drift_gap_pos J).1,
    ruleDriftGap_strictMono_drift hB hk hfurther,
    (informal_override_grease_regime (B := B) (k := k) (θ := θ₁) (θ₀ := θ₀)
      (γ := 1) (cCorr := 0) hk.le).2⟩

/-- **Richard Carstone's compliance futility:** pouring effort `c > 0` into an illegible
Chancery process strictly reduces payoff by `c` with zero gain in verdict hazard. -/
theorem richard_carstone_litigation_strictly_wasteful (T : IllegibleTribunal)
    (endowment : ℝ) {c : ℝ} (hc : 0 < c) :
    illegiblePayoff T endowment c < illegiblePayoff T endowment 0 ∧
      illegiblePayoff T endowment 0 - illegiblePayoff T endowment c = c :=
  illegible_enforcement_zero_compliance_return T endowment hc

end

end FortyTwo.Literature.BleakHouse
