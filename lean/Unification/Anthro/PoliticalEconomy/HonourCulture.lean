/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.PoliticalEconomy.Tiers

/-!
# Module 2: Honour Versus Rule Culture

An individual in a multilevel polity faces an affront or dispute of value `D > 0`
carrying a reputational cost `cW ≥ 0` of being read as weak if it goes unanswered.
The local institutional environment is parameterized purely by structural variables —
perceived state-tier legitimacy `L`, state enforcement reliability `r`, personal
deterrence efficacy `η`, retaliation conflict cost `cH`, and state sanction penalty
`sPen` — never by primitive group identity.

## Main results

1. **Exact decision threshold (`honour_beats_rule_iff`,
   `honour_iff_reliability_below_threshold`,
   `honour_iff_legitimacy_below_threshold`):**
   Reputation-for-violence (honour) strictly beats deference to the state (rule-following)
   if and only if `r * (L * (D + cW) + sPen) < η * (D + cW) - cH`, equivalently
   `r < reliabilityThreshold` (when the denominator is positive) or
   `L < legitimacyThreshold` (when `r > 0` and `D + cW > 0`).
2. **Comparative statics (`reliabilityThreshold_strictMono_weakness_cost`,
   `legitimacyThreshold_strictMono_weakness_cost`,
   `honour_advantage_strictAnti_legitimacy`,
   `honour_advantage_strictAnti_reliability`):**
   Raising the cost of being read as weak (`cW`) raises the state legitimacy and
   enforcement reliability needed to sustain rule-following (when `L < η` or `sPen > 0`).
   Raising state legitimacy or enforcement reliability strictly reduces honour advantage.
3. **Parameter invariance — legitimacy/enforcement, not identity
   (`same_parameters_same_strategy`, `same_individual_flips_under_parameters`):**
   Any two individuals (in the same or distinct cells of `Polity s`) facing identical
   structural parameters have identical optimal strategies; conversely, a single fixed
   individual strictly flips from rule-following to honour (and back) when `(L, r)`
   crosses the threshold while all individual attributes stay fixed.

## Verified references and epistemic status

* R. E. Nisbett & D. Cohen (1996), *Culture of Honor: The Psychology of Violence in
  the South* (Westview Press); D. Cohen, R. E. Nisbett, B. F. Bowdle & N. Schwarz
  (1996), *Insult, aggression, and the southern culture of honor: An "experimental
  ethnography"*, Journal of Personality and Social Psychology **70**(5), 945–960,
  doi `10.1037/0022-3514.70.5.945`.
* E. Anderson (1999), *Code of the Street: Decency, Violence, and the Moral Life of
  the Inner City* (W. W. Norton).
* R. Roth (2009), *American Homicide* (Belknap Press / Harvard University Press).
* M. Weber (1919), *Politik als Beruf* (*Politics as a Vocation*).
* N. Elias (1939), *Über den Prozess der Zivilisation* (*The Civilizing Process*).

**CONJECTURE (`honourLiteratureConjecture`):** Mapping historical regional or
neighborhood homicide differences (Nisbett & Cohen 1996; Anderson 1999; Roth 2009;
Elias 1939) onto changes in `(L, r, cW, sPen)` is an empirical parameterisation,
not a theorem of this module.
-/

namespace Unification.Anthro.PoliticalEconomy.HonourCulture

noncomputable section

open Finset BigOperators

/-- Institutional and payoff parameters faced by an individual. No group-identity field
exists: cells of a polity enter solely through these structural numbers. -/
structure HonourParams where
  /-- Perceived legitimacy of the state tier (`L ∈ [0, 1]`). -/
  legitimacy : ℝ
  /-- Enforcement reliability of the state tier (`r ∈ [0, 1]`). -/
  reliability : ℝ
  /-- Cost of being read as weak if an affront goes unanswered (`cW ≥ 0`). -/
  weaknessCost : ℝ
  /-- Direct physical/conflict cost of honour retaliation (`cH ≥ 0`). -/
  conflictCost : ℝ
  /-- State sanction penalty if caught retaliating (`sPen ≥ 0`). -/
  stateSanction : ℝ
  /-- Baseline dispute stakes at risk (`D > 0`). -/
  stakes : ℝ
  /-- Personal deterrence efficacy of honour retaliation (`η ∈ (0, 1]`). -/
  deterrence : ℝ

/-- Individual strategy choice: deference to the state (rule) or self-help retaliation (honour). -/
inductive Strategy : Type
  | rule
  | honour
  deriving DecidableEq, Repr

/-- Expected loss from rule-following (deference to state tier):
`(1 - L * r) * (D + cW)`. -/
def lossRule (p : HonourParams) : ℝ :=
  (1 - p.legitimacy * p.reliability) * (p.stakes + p.weaknessCost)

/-- Expected loss from an honour (reputation-for-violence) strategy:
`(1 - η) * (D + cW) + cH + r * sPen`. -/
def lossHonour (p : HonourParams) : ℝ :=
  (1 - p.deterrence) * (p.stakes + p.weaknessCost) + p.conflictCost +
    p.reliability * p.stateSanction

/-- Net advantage of honour over rule-following (`lossRule - lossHonour`).
Positive values mean honour strictly beats rule-following. -/
def honourAdvantage (p : HonourParams) : ℝ :=
  lossRule p - lossHonour p

/-- Optimal strategy chosen by an individual facing parameters `p`. -/
def bestStrategy (p : HonourParams) : Strategy :=
  if lossHonour p < lossRule p then .honour else .rule

/-- Reliability threshold below which honour strictly beats rule-following. -/
def reliabilityThreshold (L cW cH sPen D η : ℝ) : ℝ :=
  (η * (D + cW) - cH) / (L * (D + cW) + sPen)

/-- Legitimacy threshold below which honour strictly beats rule-following. -/
def legitimacyThreshold (r cW cH sPen D η : ℝ) : ℝ :=
  (η * (D + cW) - cH - r * sPen) / (r * (D + cW))

/-- Epistemic status tag for empirical identifications (Nisbett & Cohen 1996,
Anderson 1999, Roth 2009, Weber 1919, Elias 1939). -/
def honourLiteratureConjecture : ClaimStatus := .conjecture

/-- Exact algebraic form of the net advantage of honour over rule-following. -/
theorem honourAdvantage_eq (p : HonourParams) :
    honourAdvantage p =
      (p.deterrence * (p.stakes + p.weaknessCost) - p.conflictCost) -
        p.reliability * (p.legitimacy * (p.stakes + p.weaknessCost) + p.stateSanction) := by
  unfold honourAdvantage lossRule lossHonour
  ring

/-- **Core threshold characterization:**
Honour strictly beats rule-following if and only if effective state deterrence plus
expected state sanction falls below net personal deterrence gain. -/
theorem honour_beats_rule_iff (p : HonourParams) :
    lossHonour p < lossRule p ↔
      p.reliability * (p.legitimacy * (p.stakes + p.weaknessCost) + p.stateSanction) <
        p.deterrence * (p.stakes + p.weaknessCost) - p.conflictCost := by
  have h := honourAdvantage_eq p
  unfold honourAdvantage at h
  constructor <;> intro hlt <;> linarith

/-- **Reliability threshold theorem:**
When `L * (D + cW) + sPen > 0`, honour strictly beats rule-following if and only if
state enforcement reliability `r` sits strictly below `reliabilityThreshold`. -/
theorem honour_iff_reliability_below_threshold (p : HonourParams)
    (hden : 0 < p.legitimacy * (p.stakes + p.weaknessCost) + p.stateSanction) :
    lossHonour p < lossRule p ↔
      p.reliability <
        reliabilityThreshold p.legitimacy p.weaknessCost p.conflictCost
          p.stateSanction p.stakes p.deterrence := by
  rw [honour_beats_rule_iff, reliabilityThreshold, lt_div_iff₀ hden]

/-- **Legitimacy threshold theorem:**
When `r > 0` and `D + cW > 0`, honour strictly beats rule-following if and only if
perceived state legitimacy `L` sits strictly below `legitimacyThreshold`. -/
theorem honour_iff_legitimacy_below_threshold (p : HonourParams)
    (hr : 0 < p.reliability) (hS : 0 < p.stakes + p.weaknessCost) :
    lossHonour p < lossRule p ↔
      p.legitimacy <
        legitimacyThreshold p.reliability p.weaknessCost p.conflictCost
          p.stateSanction p.stakes p.deterrence := by
  have hden : 0 < p.reliability * (p.stakes + p.weaknessCost) := mul_pos hr hS
  rw [honour_beats_rule_iff, legitimacyThreshold, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Increasing perceived state legitimacy strictly lowers the advantage of honour
whenever enforcement reliability and total stakes are positive. -/
theorem honour_advantage_strictAnti_legitimacy {p₁ p₂ : HonourParams}
    (hr : p₁.reliability = p₂.reliability) (hW : p₁.weaknessCost = p₂.weaknessCost)
    (hH : p₁.conflictCost = p₂.conflictCost) (hS : p₁.stateSanction = p₂.stateSanction)
    (hD : p₁.stakes = p₂.stakes) (hη : p₁.deterrence = p₂.deterrence)
    (hrpos : 0 < p₁.reliability) (hstake : 0 < p₁.stakes + p₁.weaknessCost)
    (hL : p₁.legitimacy < p₂.legitimacy) :
    honourAdvantage p₂ < honourAdvantage p₁ := by
  rw [honourAdvantage_eq, honourAdvantage_eq, ← hr, ← hW, ← hH, ← hS, ← hD, ← hη]
  have hprod : 0 < p₁.reliability * (p₁.stakes + p₁.weaknessCost) := mul_pos hrpos hstake
  nlinarith

/-- Increasing state enforcement reliability strictly lowers the advantage of honour
whenever `L * (D + cW) + sPen > 0`. -/
theorem honour_advantage_strictAnti_reliability {p₁ p₂ : HonourParams}
    (hL : p₁.legitimacy = p₂.legitimacy) (hW : p₁.weaknessCost = p₂.weaknessCost)
    (hH : p₁.conflictCost = p₂.conflictCost) (hS : p₁.stateSanction = p₂.stateSanction)
    (hD : p₁.stakes = p₂.stakes) (hη : p₁.deterrence = p₂.deterrence)
    (hden : 0 < p₁.legitimacy * (p₁.stakes + p₁.weaknessCost) + p₁.stateSanction)
    (hr : p₁.reliability < p₂.reliability) :
    honourAdvantage p₂ < honourAdvantage p₁ := by
  rw [honourAdvantage_eq, honourAdvantage_eq, ← hL, ← hW, ← hH, ← hS, ← hD, ← hη]
  nlinarith

/-- Higher cost of being read as weak (`cW`) raises the legitimacy threshold needed to
sustain rule-following whenever `cH + r * sPen > 0` and `r > 0`. -/
theorem legitimacyThreshold_strictMono_weakness_cost
    {r cW₁ cW₂ cH sPen D η : ℝ}
    (hr : 0 < r) (hS₁ : 0 < D + cW₁) (hcost : 0 < cH + r * sPen) (hW : cW₁ < cW₂) :
    legitimacyThreshold r cW₁ cH sPen D η < legitimacyThreshold r cW₂ cH sPen D η := by
  have hS₂ : 0 < D + cW₂ := by linarith
  have h1 : 0 < r * (D + cW₁) := mul_pos hr hS₁
  have h2 : 0 < r * (D + cW₂) := mul_pos hr hS₂
  unfold legitimacyThreshold
  rw [div_lt_div_iff₀ h1 h2]
  have hprod : 0 < r * (cH + r * sPen) * (cW₂ - cW₁) :=
    mul_pos (mul_pos hr hcost) (sub_pos.mpr hW)
  linarith

/-- Higher cost of being read as weak (`cW`) raises the reliability threshold whenever
`η * sPen + L * cH > 0`. -/
theorem reliabilityThreshold_strictMono_weakness_cost
    {L cW₁ cW₂ cH sPen D η : ℝ}
    (hden₁ : 0 < L * (D + cW₁) + sPen) (hden₂ : 0 < L * (D + cW₂) + sPen)
    (hnum : 0 < η * sPen + L * cH) (hW : cW₁ < cW₂) :
    reliabilityThreshold L cW₁ cH sPen D η < reliabilityThreshold L cW₂ cH sPen D η := by
  unfold reliabilityThreshold
  rw [div_lt_div_iff₀ hden₁ hden₂]
  nlinarith

/-- **Identity-free invariance:**
In any multilevel polity `M : Polity s`, if individuals `i` and `j` face the same
structural parameter tuple `params i = params j`, they select the exact same optimal
strategy regardless of which cells they belong to. -/
theorem same_parameters_same_strategy {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (_M : Polity s) (params : ι → HonourParams) {i j : ι}
    (hpar : params i = params j) :
    bestStrategy (params i) = bestStrategy (params j) := by
  rw [hpar]

/-- **Same individual flips when parameters flip:**
Fix a single individual with stakes `D > 0`, weakness cost `cW ≥ 0`, deterrence `η > 0`,
conflict cost `cH` satisfying `0 ≤ cH < η * (D + cW)`, and sanction `sPen ≥ 0`.
Under low institutional state presence (`L = 0, r = 0`) the individual strictly chooses
`.honour`; under full legitimacy and reliability (`L = 1, r = 1`) with `η ≤ 1` and
`0 < cH + sPen` (or `η < 1`), the exact same individual strictly chooses `.rule`. -/
theorem same_individual_flips_under_parameters {cW cH sPen D η : ℝ}
    (hgain : cH < η * (D + cW))
    (hstrict : (1 - η) * (D + cW) + cH + sPen ≥ 0) :
    let pLow : HonourParams := ⟨0, 0, cW, cH, sPen, D, η⟩
    let pHigh : HonourParams := ⟨1, 1, cW, cH, sPen, D, η⟩
    bestStrategy pLow = .honour ∧ bestStrategy pHigh = .rule := by
  dsimp only
  constructor
  · unfold bestStrategy
    have hlt : lossHonour ⟨0, 0, cW, cH, sPen, D, η⟩ < lossRule ⟨0, 0, cW, cH, sPen, D, η⟩ := by
      rw [honour_beats_rule_iff]
      simp only [zero_mul, sub_pos]
      exact hgain
    simp [hlt]
  · unfold bestStrategy
    have hge : ¬ lossHonour ⟨1, 1, cW, cH, sPen, D, η⟩ < lossRule ⟨1, 1, cW, cH, sPen, D, η⟩ := by
      rw [honour_beats_rule_iff, not_lt]
      simp only [one_mul]
      linarith
    simp [hge]

/-- Population honour-strategy prevalence across individuals decomposes exactly across the
cells of any tier `t` of `Polity s`. -/
theorem honour_count_tier_decomposition {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (M : Polity s) (t : Tier) (params : ι → HonourParams) :
    ∑ i ∈ s, (if bestStrategy (params i) = .honour then (1 : ℝ) else 0) =
      ∑ c ∈ (M.tierPartition t).parts,
        ∑ i ∈ c, (if bestStrategy (params i) = .honour then (1 : ℝ) else 0) :=
  M.sum_eq_sum_tier_parts t (fun i => if bestStrategy (params i) = .honour then (1 : ℝ) else 0)

end

end Unification.Anthro.PoliticalEconomy.HonourCulture
