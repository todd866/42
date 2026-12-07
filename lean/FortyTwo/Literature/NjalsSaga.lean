/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy

/-!
# *Njáls saga*: Feud, Law-Speaking, and Arbitration (Honour vs Rule Culture)

**CONJECTURE (`njalsSagaConjecture`):** Reading *Njáls saga* — the Icelandic Commonwealth's
Alþingi, Lawspeaker (*lögsögumaður*), wergild settlements, and blood-feud escalation ending
in the burning of Njáll at Bergþórshvoll — as an instance of `FortyTwo.PoliticalEconomy`
honour-versus-rule culture parameters (`HonourParams`).

## What the Formal Model Proves

1. **Legitimacy without executive enforcement remains an honour game
   (`high_legitimacy_without_enforcement_remains_honour`):**
   Even when the law carries maximal normative legitimacy (`L = 1`: *"with law shall our
   land be built up"*), if state enforcement reliability is zero (`r = 0`, no executive arm
   at the Alþingi), rational actors still select `.honour` whenever personal deterrence
   exceeds immediate conflict cost (`cH < η * (D + cW)`).
2. **Arbitration coalitions can flip actors to `.rule` (`arbitration_coalition_flips_to_rule`):**
   When respected chieftains (*goðar*) and kinsmen pool backing so effective enforcement
   reliability `r` exceeds `reliabilityThreshold`, the exact same individuals switch from
   feud to legal settlement (`bestStrategy = .rule`).
3. **Escalating public insults destabilizes settlement (`insult_escalation_destabilizes_settlement`):**
   Public taunts raise the reputational cost of being read as weak (`cW₁ < cW₂`), which
   strictly raises `reliabilityThreshold` — pushing a previously peaceful settlement back
   into the honour-feud regime.
-/

namespace FortyTwo.Literature.NjalsSaga

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying *Njáls saga* with `HonourParams` thresholds is a conjecture. -/
def njalsSagaConjecture : ClaimStatus := .conjecture

/-- Icelandic Commonwealth parameters: high legal legitimacy `L`, zero state executive
enforcement `r = 0`. -/
def statelessLawParams (L cW cH sPen D η : ℝ) : HonourParams where
  legitimacy := L
  reliability := 0
  weaknessCost := cW
  conflictCost := cH
  stateSanction := sPen
  stakes := D
  deterrence := η

/-- **Law-speaking without executive enforcement remains an honour culture:**
Even at `legitimacy = 1` (maximal respect for law), `reliability = 0` forces
`bestStrategy = .honour` whenever `cH < η * (D + cW)`. -/
theorem high_legitimacy_without_enforcement_remains_honour
    {L cW cH sPen D η : ℝ} (hgain : cH < η * (D + cW)) :
    bestStrategy (statelessLawParams L cW cH sPen D η) = .honour := by
  unfold bestStrategy
  have hlt : lossHonour (statelessLawParams L cW cH sPen D η) <
      lossRule (statelessLawParams L cW cH sPen D η) := by
    rw [honour_beats_rule_iff]
    unfold statelessLawParams
    simp only [zero_mul, sub_pos]
    exact hgain
  simp [hlt]

/-- **Arbitration / coalition backing flips the same household from feud to settlement:**
Holding `(L, cW, cH, sPen, D, η)` fixed, raising effective enforcement reliability from `0`
to `r ≥ reliabilityThreshold` flips `bestStrategy` from `.honour` to `.rule`. -/
theorem arbitration_coalition_flips_to_rule
    {L r cW cH sPen D η : ℝ}
    (hgain : cH < η * (D + cW))
    (hden : 0 < L * (D + cW) + sPen)
    (hr : reliabilityThreshold L cW cH sPen D η ≤ r) :
    let pNoExec : HonourParams := ⟨L, 0, cW, cH, sPen, D, η⟩
    let pBacked : HonourParams := ⟨L, r, cW, cH, sPen, D, η⟩
    bestStrategy pNoExec = .honour ∧ bestStrategy pBacked = .rule := by
  dsimp only
  refine ⟨high_legitimacy_without_enforcement_remains_honour hgain, ?_⟩
  unfold bestStrategy
  have hnot : ¬ lossHonour ⟨L, r, cW, cH, sPen, D, η⟩ < lossRule ⟨L, r, cW, cH, sPen, D, η⟩ := by
    rw [honour_iff_reliability_below_threshold _ hden, not_lt]
    exact hr
  simp [hnot]

/-- **Public insult escalation raises the enforcement threshold needed to keep peace:**
Raising weakness-reputation cost from `cW₁` to `cW₂ > cW₁` strictly increases
`reliabilityThreshold` whenever `0 < η * sPen + L * cH`. -/
theorem insult_escalation_raises_threshold
    {L cW₁ cW₂ cH sPen D η : ℝ}
    (hden₁ : 0 < L * (D + cW₁) + sPen) (hden₂ : 0 < L * (D + cW₂) + sPen)
    (hnum : 0 < η * sPen + L * cH) (hW : cW₁ < cW₂) :
    reliabilityThreshold L cW₁ cH sPen D η < reliabilityThreshold L cW₂ cH sPen D η := by
  unfold reliabilityThreshold
  rw [div_lt_div_iff₀ hden₁ hden₂]
  nlinarith

/-- **Insult escalation breaks a fragile settlement:**
If coalition enforcement reliability `r` sits strictly between the pre-insult threshold
and the post-insult threshold, raising `cW₁` to `cW₂` flips the household from `.rule`
(peaceful wergild arbitration) back to `.honour` (blood feud). -/
theorem insult_escalation_destabilizes_settlement
    {L r cW₁ cW₂ cH sPen D η : ℝ}
    (hden₁ : 0 < L * (D + cW₁) + sPen) (hden₂ : 0 < L * (D + cW₂) + sPen)
    (hpeace : reliabilityThreshold L cW₁ cH sPen D η ≤ r)
    (hfeud : r < reliabilityThreshold L cW₂ cH sPen D η) :
    let pBefore : HonourParams := ⟨L, r, cW₁, cH, sPen, D, η⟩
    let pAfter : HonourParams := ⟨L, r, cW₂, cH, sPen, D, η⟩
    bestStrategy pBefore = .rule ∧ bestStrategy pAfter = .honour := by
  dsimp only
  constructor
  · unfold bestStrategy
    have hnot : ¬ lossHonour ⟨L, r, cW₁, cH, sPen, D, η⟩ < lossRule ⟨L, r, cW₁, cH, sPen, D, η⟩ := by
      rw [honour_iff_reliability_below_threshold _ hden₁, not_lt]
      exact hpeace
    simp [hnot]
  · unfold bestStrategy
    have hlt : lossHonour ⟨L, r, cW₂, cH, sPen, D, η⟩ < lossRule ⟨L, r, cW₂, cH, sPen, D, η⟩ := by
      rw [honour_iff_reliability_below_threshold _ hden₂]
      exact hfeud
    simp [hlt]

end

end FortyTwo.Literature.NjalsSaga
