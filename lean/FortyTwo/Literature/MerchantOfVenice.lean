/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.DebtOverride
import FortyTwo.PoliticalEconomy

/-!
# Shakespeare, *The Merchant of Venice*: Strict Bond Enforcement and Portia's Mercy Override

**CONJECTURE (`merchantConjecture`):** Reading Act IV, Scene 1 of *The Merchant of Venice*
— Shylock demanding strict execution of the forfeit bond (*"a pound of flesh"*) after
Antonio's ships are lost, and Portia's *"quality of mercy"* speech plus her *"no jot of
blood"* override — as an instance of `FortyTwo.DebtOverride`:

1. **Strict debt enforcement collapses welfare (`shylock_strict_bond_collapses_welfare`):**
   Setting debt enforcement strength to the rigid extreme `e = B` with zero override drives
   `debtWelfare B k θ B < 0`, strictly below the interior optimum.
2. **Portia's "mercy seasons justice" is the interior optimum (`portia_mercy_is_interior_optimum`):**
   `optimalDebtEnforcement B k θ` lies strictly in `(0, B)` — preserving Venetian commercial
   credit (`0 < e`, avoiding the `e = 0` commercial collapse Portia warns against: *"Twill
   be recorded for a precedent"*) while strictly rejecting unseasoned literalism (`e < B`).
3. **Hardship override preserves Antonio's life (`portia_mercy_saves_antonio_under_shock`):**
   Instantiating `HardshipDebtOverride`, Portia's mercy override waives the lethal forfeit
   under Antonio's shipping shock (`endowment - shock - due ≤ 0 < endowment - shock`),
   matching the exact structure of Hammurabi §48 and Qur'an 2:280.
-/

namespace FortyTwo.Literature.MerchantOfVenice

noncomputable section

open FortyTwo.Primitives
open FortyTwo.DebtOverride
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying *The Merchant of Venice* with `DebtOverride` is a conjecture. -/
def merchantConjecture : ClaimStatus := .conjecture

/-- **CONJECTURE:** Portia's mercy / zero-blood override on the forfeit pound-of-flesh bond
as a full-waiver `HardshipDebtOverride`. -/
def portiaMercyOverride : HardshipDebtOverride where
  name := "Portia's quality-of-mercy / zero-blood bond override (Shakespeare, Merchant of Venice IV.1)"
  waiverFraction := 1
  waiver_pos := by norm_num
  waiver_le_one := by norm_num
  status := .conjecture

/-- **Shylock's strict bond enforcement (`e = B`) collapses multilevel debt welfare below zero.** -/
theorem shylock_strict_bond_collapses_welfare {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ1 : θ < 1) :
    debtWelfare B k θ B < 0 :=
  strict_debt_enforcement_collapses_welfare hB hk hθ1

/-- **Rejecting commercial contract law outright (`e = 0`) also collapses welfare:**
Captures Portia's warning against simply voiding Venetian decrees (*"There is no power in
Venice / Can alter a decree established"*): both `e = 0` and `e = B` lie outside the good region. -/
theorem abandoning_contract_law_also_collapses_welfare {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ0 : 0 < θ) :
    debtWelfare B k θ 0 < 0 := by
  unfold debtWelfare
  rw [total_rule_collapses_welfare]
  have hpos : 0 < k * (θ * B) ^ 2 := mul_pos hk (sq_pos_of_pos (mul_pos hθ0 hB))
  linarith

/-- **Portia's "mercy seasons justice" uniquely attains the interior debt optimum:**
For `B > 0`, `k > 0`, `θ ∈ (0, 1)`, `optimalDebtEnforcement B k θ` sits strictly inside
`(0, B)`, achieves strictly positive welfare, and strictly beats BOTH strict bond enforcement
(`e = B`) and lawless decree abolition (`e = 0`). -/
theorem portia_mercy_is_interior_optimum {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < optimalDebtEnforcement B k θ ∧
      optimalDebtEnforcement B k θ < B ∧
      debtWelfare B k θ B < debtWelfare B k θ (optimalDebtEnforcement B k θ) ∧
      debtWelfare B k θ 0 < debtWelfare B k θ (optimalDebtEnforcement B k θ) ∧
      0 < debtWelfare B k θ (optimalDebtEnforcement B k θ) := by
  have hopt := debtWelfare_unique_interior_optimum (e := B) hB hk.le hθ0 hθ1
  have hstrictB := shylock_strict_bond_collapses_welfare hB hk hθ1
  have hstrict0 := abandoning_contract_law_also_collapses_welfare hB hk hθ0
  have hposOpt : 0 < debtWelfare B k θ (optimalDebtEnforcement B k θ) := by
    have hdiff := debtWelfare_diff_from_optimum (B := B) (k := k) (θ := θ)
      (e := θ * B) (by linarith)
    have hposTheta : 0 < debtWelfare B k θ (θ * B) := by
      unfold debtWelfare multilevelWelfare
      have : θ * B * (B - θ * B) - k * (θ * B - θ * B) ^ 2 = θ * (1 - θ) * B ^ 2 := by ring
      rw [this]
      exact mul_pos (mul_pos hθ0 (sub_pos.mpr hθ1)) (sq_pos_of_pos hB)
    have hnn : 0 ≤ (1 + k) * (θ * B - optimalDebtEnforcement B k θ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  exact ⟨hopt.1, hopt.2.1, by linarith, by linarith, hposOpt⟩

/-- **Hardship override saves Antonio under shipping catastrophe:**
When Antonio's argosies miscarry (`shock` reduces endowment so strict forfeit `due` is
lethal: `endowment - shock - due ≤ 0 < endowment - shock`), activating `portiaMercyOverride`
preserves strictly positive livelihood/life while strict enforcement drives it nonpositive. -/
theorem portia_mercy_saves_antonio_under_shock {endowment shock due : ℝ}
    (hdue : 0 < due) (hsurvive : 0 < endowment - shock) (hlethal : endowment - shock ≤ due) :
    livelihoodAfterCollection portiaMercyOverride endowment shock due false ≤ 0 ∧
      0 < livelihoodAfterCollection portiaMercyOverride endowment shock due true ∧
      livelihoodAfterCollection portiaMercyOverride endowment shock due false <
        livelihoodAfterCollection portiaMercyOverride endowment shock due true := by
  have hpres := hardship_override_preserves_livelihood portiaMercyOverride (endowment := endowment)
    (shock := shock) hdue
  refine ⟨?_, ?_, hpres.1⟩
  · unfold livelihoodAfterCollection
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  · unfold livelihoodAfterCollection portiaMercyOverride
    simp only [↓reduceIte, sub_self, zero_mul, sub_zero]
    exact hsurvive

end

end FortyTwo.Literature.MerchantOfVenice
