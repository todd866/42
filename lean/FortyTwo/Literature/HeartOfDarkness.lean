/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy

/-!
# Joseph Conrad, *Heart of Darkness*: Code Collapse at the Periphery of the State

**CONJECTURE (`heartOfDarknessConjecture`):** Reading Joseph Conrad's *Heart of Darkness*
(1899/1902, Public Domain) — where Kurtz at the Inner Station (*"he had kicked himself loose
of the earth"*, *"hollow at the core"*, *"Exterminate all the brutes!"*, *"The horror! The
horror!"*) operates beyond metropolitan enforcement reliability and public visibility while
the Company preserves distant deniability — through `FortyTwo.PoliticalEconomy`.

## What the Formal Model Proves

1. **Collapse of metropolitan reliability (`r = 0`) and visibility (`visibility = 0`) breaks both
   rule-following and honour restraint (`periphery_breaks_rule_and_honour_restraint`):**
   * At `r = 0`, even maximal professed metropolitan legitimacy (`L = 1`, *"All Europe
     contributed to the making of Kurtz"*) leaves `bestStrategy = .honour` (self-help).
   * Once public visibility also vanishes (`visibility = 0`), even honour equilibrium vanishes
     (`no_honour_equilibrium_without_visibility`).
2. **Kurtz's unconstrained agency (`a = B`, *"kicked himself loose of the earth"*) collapses
   welfare strictly below zero (`kurtz_unconstrained_agency_collapses`):**
   Identical boundary collapse to `unconstrained_agency_collapses_welfare` at `a = B`.
3. **Relocating enforcement to an unrestrained predatory peripheral tier raises realized
   violence (`periphery_relocation_raises_violence_iff`):**
   Via `violence_rises_iff`: removing metropolitan state oversight raises realized violence iff
   `v .state < κ * lowerViolenceRate v w`.
4. **Metropolitan Company plausible deniability (`liabilityShare = 0`) incentivizes skipping
   oversight (`company_deniability_skips_oversight`):**
   Via `deniability_incentivizes_skipping_veto`: distant directors skip costly oversight even
   when stopping peripheral atrocity is overwhelmingly socially optimal.
-/

namespace FortyTwo.Literature.HeartOfDarkness

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying *Heart of Darkness* with peripheral code collapse is a
conjecture. -/
def heartOfDarknessConjecture : ClaimStatus := .conjecture

/-- **At the colonial periphery, losing both enforcement reliability (`r = 0`) and public
visibility (`visibility = 0`) breaks both rule-following and honour equilibrium.** -/
theorem periphery_breaks_rule_and_honour_restraint {Sit : Type*} [Nonempty Sit]
    {L cW cH sPen D η : ℝ} (hgain : cH < η * (D + cW))
    (rp : RepeatedHonourParams) (B : BeliefHierarchy Sit)
    (hHon : ∃ h₀ : History Sit, IsHonourable B h₀)
    (hvis : rp.visibility = 0)
    (hstrict : rp.deterrence * rp.stakes <
      rp.stateReliability * (rp.stateLegitimacy * rp.stakes + rp.stateSanction) + rp.conflictCost) :
    bestStrategy ⟨L, 0, cW, cH, sPen, D, η⟩ = .honour ∧
      ∀ π : Disposition Sit, ¬ IsHonourEquilibrium rp B π := by
  refine ⟨?_, no_honour_equilibrium_without_visibility rp B hHon hvis hstrict⟩
  unfold bestStrategy
  have hlt : lossHonour ⟨L, 0, cW, cH, sPen, D, η⟩ < lossRule ⟨L, 0, cW, cH, sPen, D, η⟩ := by
    rw [honour_beats_rule_iff]
    simp only [zero_mul, sub_pos]
    exact hgain
  simp [hlt]

/-- **Kurtz's unconstrained peripheral agency (`a = B`, *"kicked himself loose of the earth"*)
drives welfare strictly negative, symmetrically to rigid rule lockout (`a = 0`).** -/
theorem kurtz_unconstrained_agency_collapses {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ1 : θ < 1) :
    multilevelWelfare B k θ B < 0 ∧
      multilevelWelfare B k (1 / 2) 0 = multilevelWelfare B k (1 / 2) B ∧
      0 < multilevelWelfare B k (1 / 2) (B / 2) := by
  have hneg : multilevelWelfare B k θ B < 0 := by
    rw [unconstrained_agency_collapses_welfare]
    have hpos : 0 < k * ((1 - θ) * B) ^ 2 :=
      mul_pos hk (sq_pos_of_pos (mul_pos (sub_pos.mpr hθ1) hB))
    linarith
  have hsym : multilevelWelfare B k (1 / 2) 0 = multilevelWelfare B k (1 / 2) B := by
    unfold multilevelWelfare; ring
  have hmid : 0 < multilevelWelfare B k (1 / 2) (B / 2) := by
    unfold multilevelWelfare
    have : B / 2 * (B - B / 2) - k * (B / 2 - 1 / 2 * B) ^ 2 = B ^ 2 / 4 := by ring
    rw [this]
    exact div_pos (sq_pos_of_pos hB) (by norm_num)
  exact ⟨hneg, hsym, hmid⟩

/-- **Withdrawing metropolitan state enforcement into escalated peripheral agents strictly
raises realized violence iff `v .state < κ * lowerViolenceRate v w`.** -/
theorem periphery_relocation_raises_violence_iff {ι : Type*} {v : Tier → ℝ}
    {e : ι → Tier → ℝ} {w : Tier → ℝ} {κ : ℝ} {i : ι} (hpos : 0 < e i .state) :
    realizedViolence v e i < realizedViolence v (relocatedAlloc e w κ) i ↔
      v .state < κ * lowerViolenceRate v w :=
  violence_rises_iff hpos

/-- **Company plausible deniability (`liabilityShare = 0`) incentivizes skipping peripheral
oversight even when preventing atrocity is strictly socially optimal; full audited
accountability (`liabilityShare = 1`) reverses the incentive.** -/
theorem company_deniability_skips_oversight {Ctx Act Log : Type*}
    (L : AppendOnlyLog Ctx Act Log) (hist : EventLog Ctx Act)
    (harmOf : EventLog Ctx Act → ℝ)
    (ivoryValue cOversight hAtrocity hRestrained : ℝ)
    (hrev : 0 < cOversight) (hworth : cOversight < hAtrocity - hRestrained)
    (hrec : harmOf hist = hAtrocity) :
    commanderPayoff ivoryValue cOversight 0 hRestrained <
        commanderPayoff ivoryValue 0 0 hAtrocity ∧
      socialPayoff ivoryValue 0 hAtrocity <
        socialPayoff ivoryValue cOversight hRestrained ∧
      commanderPayoff ivoryValue 0 1 (harmOf (L.read (L.replay hist))) <
        commanderPayoff ivoryValue cOversight 1 hRestrained := by
  have hd := deniability_incentivizes_skipping_veto ivoryValue cOversight hAtrocity hRestrained
    hrev hworth
  have ha := accountability_with_audit_log L hist harmOf ivoryValue cOversight hAtrocity
    hRestrained hrec hworth
  exact ⟨hd.1, hd.2, ha⟩

end

end FortyTwo.Literature.HeartOfDarkness
