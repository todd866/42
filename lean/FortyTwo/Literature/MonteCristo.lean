/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy
import Anthro.Honour.Feud

/-!
# Alexandre Dumas, *The Count of Monte Cristo*: Vengeance where the Magistrate is the Wrongdoer

**THESIS (`monteCristoConjecture`, tagged `ClaimStatus.conjecture`):** the reading below is a thesis; each cited theorem is PROVED or BRIDGE only in the model it states, as labelled. Reading Edmond Dantès's choice between law and
private vengeance through the honour-versus-rule parameters of `FortyTwo.PoliticalEconomy`
(`HonourParams`). Danglars and Fernand denounce him anonymously (Ch. 4); the deputy
procureur Villefort, who could clear him, buries him in the Château d'If to protect himself
(Ch. 7–8). For Dantès the reliability of lawful redress is not low but zero: the person
charged with enforcing the law is one of the people who wronged him.

## What the formal model proves

1. **A corrupt magistrate leaves only vengeance (`corrupt_magistrate_leaves_vengeance`).**
   With enforcement reliability `r = 0`, private retaliation beats lawful redress whenever its
   direct cost is below the deterrence it buys, however legitimate the law is in principle
   (`L` is unrestricted).
2. **An honest magistrate would have kept him to the law
   (`honest_magistrate_keeps_the_rule`).** Holding everything else fixed, raising reliability
   to the threshold flips the same man from vengeance to the law.
3. **Villefort's choice decides Dantès's (`villefort_decides`).** The two cases together: the
   same Dantès, with the same grievance, takes the law under an honest magistrate and
   vengeance under Villefort.

## Where the formal reading stops

The model compares two expected losses at one moment; the novel spans twenty-five years and
turns on what vengeance does to the avenger. It does not capture the count's doubt after the
death of Edouard de Villefort (*"God grant I may not have done too much already"*, Ch. 111),
his mercy to Danglars, or the closing *"Wait and hope"* (Ch. 117). The feud model of
`Anthro.Honour.Feud` (`a_feud_answered_with_probability_rho`, `compensation_shortens_the_feud`)
gives the expected length of a feud in which each blow is answered with probability `ρ`, and
shows that compensation shortens it exactly when some is paid and some blow would be answered;
the novel's vengeance is one-sided and secret, so this is a bound on the feud the count avoids
rather than a description of his. One pairing is stated as a NAMED PREMISE in prose: that trust
is asymmetric (one betrayal lowers trust more than one kept promise raises it, so a single
denunciation outweighs years of friendship). The Château d'If, Faria's treasure and the Roman
bandits are outside the model.
-/

namespace FortyTwo.Literature.MonteCristo

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying Dantès's choice with `HonourParams` thresholds is a
conjecture. -/
def monteCristoConjecture : ClaimStatus := .conjecture

/-- Dantès's position: legitimacy `L`, enforcement reliability `r`, and the costs and stakes of
his grievance. -/
def dantesParams (L r cW cH sPen D η : ℝ) : HonourParams where
  legitimacy := L
  reliability := r
  weaknessCost := cW
  conflictCost := cH
  stateSanction := sPen
  stakes := D
  deterrence := η

/-- **A corrupt magistrate leaves only vengeance:** with `r = 0`, private retaliation is the
best strategy whenever `cH < η·(D + cW)`, for any legitimacy `L` (`honour_beats_rule_iff`). -/
theorem corrupt_magistrate_leaves_vengeance {L cW cH sPen D η : ℝ}
    (hgain : cH < η * (D + cW)) :
    bestStrategy (dantesParams L 0 cW cH sPen D η) = .honour := by
  unfold bestStrategy
  have hlt : lossHonour (dantesParams L 0 cW cH sPen D η) <
      lossRule (dantesParams L 0 cW cH sPen D η) := by
    rw [honour_beats_rule_iff]
    unfold dantesParams
    simp only [zero_mul, sub_pos]
    exact hgain
  simp [hlt]

/-- **An honest magistrate keeps him to the law:** if reliability reaches the threshold,
lawful redress is the best strategy (`honour_iff_reliability_below_threshold`). -/
theorem honest_magistrate_keeps_the_rule {L r cW cH sPen D η : ℝ}
    (hden : 0 < L * (D + cW) + sPen) (hr : reliabilityThreshold L cW cH sPen D η ≤ r) :
    bestStrategy (dantesParams L r cW cH sPen D η) = .rule := by
  unfold bestStrategy
  have hnot : ¬ lossHonour (dantesParams L r cW cH sPen D η) <
      lossRule (dantesParams L r cW cH sPen D η) := by
    rw [honour_iff_reliability_below_threshold _ hden, not_lt]
    exact hr
  simp [hnot]

/-- **Villefort decides:** the same grievance leads to vengeance under a magistrate with `r = 0`
and to the law under one with `r` at or above the threshold. -/
theorem villefort_decides {L r cW cH sPen D η : ℝ} (hgain : cH < η * (D + cW))
    (hden : 0 < L * (D + cW) + sPen) (hr : reliabilityThreshold L cW cH sPen D η ≤ r) :
    bestStrategy (dantesParams L 0 cW cH sPen D η) = .honour ∧
      bestStrategy (dantesParams L r cW cH sPen D η) = .rule :=
  ⟨corrupt_magistrate_leaves_vengeance hgain, honest_magistrate_keeps_the_rule hden hr⟩

/-- **A feud answered with probability `ρ`:** its expected number of blows is `1 / (1 - ρ)`
(`Anthro.Honour.Feud.expected_length`). -/
theorem a_feud_answered_with_probability_rho {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * Unification.Anthro.Honour.Feud.lengthProb ρ n)
      (1 / (1 - ρ)) :=
  Unification.Anthro.Honour.Feud.expected_length h0 h1

/-- **Compensation shortens the feud** iff some blow would be answered (`0 < ρ`) and some
compensation `w` is paid (`Anthro.Honour.Feud.wergild_shortens_iff`). -/
theorem compensation_shortens_the_feud {ρ w : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) : 1 / (1 - ρ * (1 - w)) < 1 / (1 - ρ) ↔ 0 < ρ ∧ 0 < w :=
  Unification.Anthro.Honour.Feud.wergild_shortens_iff h0 h1 hw0 hw1

end

end FortyTwo.Literature.MonteCristo
