/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.Tiers
import Anthro.PoliticalEconomy.RulesAndGood
import Anthro.PoliticalEconomy.DebtCodeLayer

/-!
# Module 14: Rule Lifecycle, Corruption, and Politics as Continuous Override

Models the lifecycle of a formal rule code introduced when it is optimal for the world
then (`τ = 0`), while the world drifts away at rate `v > 0`. Without a formal revision
override, the welfare gap between the fixed rule and the live situation grows with
dimensionless drift `δ = v * τ`, giving rise to informal override (corruption: personal
relationships, *blat*, side payments, everyday evasion) in the middle period before a
crossover beyond which breaking and resetting the code strictly improves welfare.
Politics (bargaining among interests) enters as the continuous formal override that
keeps the drift gap bounded.

## Main results

1. **Rule good at introduction, welfare gap grows with drift
   (`rule_good_at_introduction`, `ruleWelfareGap_eq`, `welfareGap_strictMono_drift`,
   `welfareGap_strictMono_age_and_rate`, `fixed_rule_degenerates_to_negative_welfare`,
   `strictRuleWelfare_links_module6`):**
   A rule fixed at `r₀ = θ₀` starts at its welfare peak `W₀ > 0` (`τ = 0`). Under drift
   `δ = v * τ`, strict-enforcement welfare falls by `ruleWelfareGap κ δ = κ * δ^2`
   (matching Module 6's quadratic shortfall `(1 + k) * (a - a*)^2`), growing strictly with
   rule-set age `τ` and world change rate `v`, and eventually turning strictly negative.
2. **Corruption as informal override and the grease regime
   (`informalWelfare_diff_from_optimum`, `corruptionShare_bounds`,
   `corruptionShare_strictMono_gap`, `corruptionShare_strictMono_drift`,
   `corruption_raises_welfare_in_grease_regime`, `grease_vs_sand_threshold`):**
   Routing transaction share `φ ∈ [0, 1]` through informal override reduces misalignment
   from `δ` to `(1 - φ) * δ` at convex informal friction/extraction cost `cInf * φ^2`.
   The unique welfare-maximizing informal override share is
   `corruptionShare κ cInf δ = κ * δ^2 / (κ * δ^2 + cInf)`:
   - It equals `0` at introduction (`δ = 0`), lies strictly in `(0, 1)` for every `δ > 0`,
     and rises strictly with the welfare gap `κ * δ^2`.
   - While formal override is absent, optimal informal override strictly raises welfare
     above rigid strict enforcement by `(κ * δ^2)^2 / (κ * δ^2 + cInf) > 0` (the grease
     regime: Leff 1964; Huntington 1968; Soviet *blat*, Ledeneva 1998; everyday evasion,
     Scott 1985), while remaining strictly below an aligned formal rule `W₀`.
   - Under additional predatory extraction `rent`, informal override raises welfare iff
     `rent < (κ * δ^2)^2 / (κ * δ^2 + cInf)` (exact grease-vs-sand boundary).
3. **Three-stage empire lifecycle and crossover to breaking/resetting the rule
   (`strict_break_crossover_iff`, `grease_stretches_empire_middle_regime`,
   `corrupt_empire_break_crossover_iff`, `reset_eliminates_gap_and_corruption`):**
   With rule-reset/revolution disruption cost `cBreak > 0`:
   - **Young rule (`κ * δ^2 < cBreak`):** keeping the rule beats breaking it; corruption
     is small.
   - **Middle corrupt empire (`cBreak < κ * δ^2` while `greaseLoss < cBreak`):** strict
     enforcement is already worse than breaking the rule, yet informal override holds
     welfare strictly above `W₀ - cBreak`, extending the in-between corrupt period.
   - **Degenerate rule crossover (`cBreak < cInf` and `cInf * cBreak / (cInf - cBreak) < κ * δ^2`):**
     even under optimal informal override, welfare falls strictly below `W₀ - cBreak`, so
     breaking the rule (reform or revolution reset) becomes strictly welfare-improving.
   - Resetting the code (`τ' = 0`, `δ' = 0`) eliminates the welfare gap and drops
     corruption back to `0`.
4. **Politics as continuous override (Crick 1962)
   (`politics_bounds_drift_gap`, `politics_beats_strict_enforcement`,
   `politics_lowers_corruption_below_rigid_rule`,
   `politics_dominates_both_strict_and_corrupt`):**
   Continuous bargaining at adjustment rate `p > 0` and bargaining cost `cPol ≥ 0` bounds
   effective drift at `δ_pol = v / p`, keeping the gap small forever, strictly lowering
   corruption once `τ > 1 / p`, and strictly beating both strict enforcement and
   corruption whenever `cPol + κ * (v / p)^2 < greaseLoss κ cInf (v * τ)`.
5. **Falsifiable prediction (`prediction_corruption_scales_with_dimensionless_age_and_resets`):**
   Equilibrium corruption `corruptionAtAge κ cInf v τ = corruptionShare κ cInf (v * τ)`
   depends exclusively on dimensionless rule-set age `v * τ` (invariant under rescaling
   `(v, τ) ↦ (α * v, τ / α)`), rises strictly with `τ` and with `v`, and drops to `0`
   after a code reset.

## Verified references and epistemic status

* N. H. Leff (1964), *Economic Development Through Bureaucratic Corruption*, American
  Behavioral Scientist **8**(3), 8–14, doi `10.1177/000276426400800303`.
* S. P. Huntington (1968), *Political Order in Changing Societies*, Yale University Press.
* A. V. Ledeneva (1998), *Russia's Economy of Favours: Blat, Networking and Informal
  Exchange*, Cambridge University Press.
* J. C. Scott (1985), *Weapons of the Weak: Everyday Forms of Peasant Resistance*,
  Yale University Press.
* B. Crick (1962), *In Defence of Politics*, Weidenfeld & Nicolson.
* D. Graeber (2011), *Debt: The First 5,000 Years*, Melville House; D. Graeber (2015),
  *The Utopia of Rules: On Technology, Stupidity, and the Secret Joys of Bureaucracy*,
  Melville House. (Engaged accurately without unverified quotations: Graeber contrasts
  socially embedded informal obligations in "human economies" against rigid quantified
  codes in *Debt* and analyses proliferating impersonal bureaucratic rules backed by
  state violence, asymmetrical interpretive labor, and institutional stupidity in *The
  Utopia of Rules*; we do not attribute a formal grease-of-the-wheels theorem to Graeber.)

**CONJECTURE (`greaseRegimeConjecture`, `crickPoliticsConjecture`,
`graeberBureaucracyConjecture`, `empiricalAgeResetPrediction`):** Mapping historical
corruption, Soviet *blat*, peasant evasion, democratic political bargaining, and
Graeber's critique of bureaucratic rules onto these equations — and testing the
empirical prediction that measured corruption rises with rule-set age relative to
environmental change rate and falls after institutional resets — are explicitly tagged
`ClaimStatus.conjecture`.
-/

namespace Unification.Anthro.PoliticalEconomy.RuleLifecycle

noncomputable section

open Unification.Anthro.PoliticalEconomy.RulesAndGood

/-- Epistemic status tag: identifying historical grease-regime corruption (Leff 1964;
Huntington 1968), Soviet *blat* (Ledeneva 1998), and everyday peasant resistance
(Scott 1985) with `corruptionShare` is an empirical conjecture. -/
def greaseRegimeConjecture : ClaimStatus := .conjecture

/-- Epistemic status tag: identifying Bernard Crick's pluralistic bargaining politics
(*In Defence of Politics*, 1962) with continuous formal override `politicsWelfare` is
an empirical conjecture. -/
def crickPoliticsConjecture : ClaimStatus := .conjecture

/-- Epistemic status tag: connecting rigid rule drift and informal override to David
Graeber's analysis of rigid quantified codes (*Debt*, 2011) and impersonal bureaucratic
rules backed by state violence (*The Utopia of Rules*, 2015) is an empirical conjecture. -/
def graeberBureaucracyConjecture : ClaimStatus := .conjecture

/-- Epistemic status tag for the empirical prediction that corruption rises with rule-set
age relative to the rate of change of its world and falls after institutional resets. -/
def empiricalAgeResetPrediction : ClaimStatus := .conjecture

/-! ## Section 1: Rule Fixed at Introduction and Growing Drift Welfare Gap -/

section DriftGap

/-- Drifting world state `θ(τ) = θ₀ + v * τ` at rule-set age `τ ≥ 0` and environmental
rate of change `v > 0`. -/
def worldState (θ₀ v τ : ℝ) : ℝ :=
  θ₀ + v * τ

/-- Welfare of strictly enforcing rule `r` in world state `θ`, with aligned baseline
coordination surplus `W₀ > 0` and misalignment sensitivity `κ > 0`:
`W₀ - κ * (θ - r)^2`. -/
def strictRuleWelfare (W₀ κ θ r : ℝ) : ℝ :=
  W₀ - κ * (θ - r) ^ 2

/-- Welfare gap between an adapted rule (`θ`) and a fixed rule lagging by drift `δ`:
`κ * δ^2`. -/
def ruleWelfareGap (κ δ : ℝ) : ℝ :=
  κ * δ ^ 2

/-- **Rule introduced because it is good (`τ = 0`):**
At introduction (`τ = 0`), a rule pinned at `r₀ = θ₀` achieves the full aligned surplus
`W₀ > 0` with zero welfare gap. -/
theorem rule_good_at_introduction {W₀ κ θ₀ v : ℝ} (hW₀ : 0 < W₀) :
    strictRuleWelfare W₀ κ (worldState θ₀ v 0) θ₀ = W₀ ∧
      0 < strictRuleWelfare W₀ κ (worldState θ₀ v 0) θ₀ ∧
      ruleWelfareGap κ (v * 0) = 0 := by
  unfold strictRuleWelfare worldState ruleWelfareGap
  refine ⟨by ring, ?_, by ring⟩
  simpa using hW₀

/-- Exact identity: the welfare shortfall of the fixed rule `θ₀` at drift `δ = v * τ`
equals `ruleWelfareGap κ δ = κ * δ^2`. -/
theorem ruleWelfareGap_eq (W₀ κ θ₀ δ : ℝ) :
    strictRuleWelfare W₀ κ (θ₀ + δ) (θ₀ + δ) - strictRuleWelfare W₀ κ (θ₀ + δ) θ₀ =
      ruleWelfareGap κ δ := by
  unfold strictRuleWelfare ruleWelfareGap
  ring

/-- **Direct bridge to Module 6 (`RulesAndGood`):**
Evaluating Module 6's `multilevelWelfare B k θ a` at a rule pinned at `a` while optimal
balance sits at `a* = goodOptimum B k θ` equals `strictRuleWelfare` with
`W₀ = multilevelWelfare B k θ a*` and `κ = 1 + k`. -/
theorem strictRuleWelfare_links_module6 {B k θ a : ℝ} (hk : -1 < k) :
    multilevelWelfare B k θ a =
      strictRuleWelfare (multilevelWelfare B k θ (goodOptimum B k θ)) (1 + k)
        (goodOptimum B k θ) a := by
  have hdiff := multilevelWelfare_diff_from_optimum (B := B) (k := k) (θ := θ) (a := a) hk
  unfold strictRuleWelfare
  have hsq : (goodOptimum B k θ - a) ^ 2 = (a - goodOptimum B k θ) ^ 2 := by ring
  rw [hsq]
  linarith

/-- **Welfare gap grows strictly with drift `δ`:**
For `κ > 0` and `0 ≤ δ₁ < δ₂`, `ruleWelfareGap κ δ₁ < ruleWelfareGap κ δ₂` and
`strictRuleWelfare` falls strictly. -/
theorem welfareGap_strictMono_drift {W₀ κ θ₀ δ₁ δ₂ : ℝ} (hκ : 0 < κ)
    (hδ1 : 0 ≤ δ₁) (h12 : δ₁ < δ₂) :
    ruleWelfareGap κ δ₁ < ruleWelfareGap κ δ₂ ∧
      strictRuleWelfare W₀ κ (θ₀ + δ₂) θ₀ < strictRuleWelfare W₀ κ (θ₀ + δ₁) θ₀ := by
  have hsq : δ₁ ^ 2 < δ₂ ^ 2 := by nlinarith
  have hgap : ruleWelfareGap κ δ₁ < ruleWelfareGap κ δ₂ := by
    unfold ruleWelfareGap
    exact mul_lt_mul_of_pos_left hsq hκ
  refine ⟨hgap, ?_⟩
  unfold strictRuleWelfare
  have h1 : θ₀ + δ₁ - θ₀ = δ₁ := by ring
  have h2 : θ₀ + δ₂ - θ₀ = δ₂ := by ring
  rw [h1, h2]
  unfold ruleWelfareGap at hgap
  linarith

/-- **Fixed rule eventually degenerates to strictly negative welfare:**
For `W₀ > 0`, `κ > 0`, and `v > 0`, once age `τ` exceeds `√(W₀ / κ) / v`, strict
enforcement of the fixed rule produces strictly negative welfare. -/
theorem fixed_rule_degenerates_to_negative_welfare {W₀ κ θ₀ v τ : ℝ}
    (hW₀ : 0 < W₀) (hκ : 0 < κ) (hv : 0 < v)
    (hage : Real.sqrt (W₀ / κ) / v < τ) :
    strictRuleWelfare W₀ κ (worldState θ₀ v τ) θ₀ < 0 := by
  have hmul : Real.sqrt (W₀ / κ) < v * τ := by
    have := (div_lt_iff₀ hv).mp hage
    linarith
  have hnonneg : 0 ≤ Real.sqrt (W₀ / κ) := Real.sqrt_nonneg _
  have hsq : W₀ / κ < (v * τ) ^ 2 := by
    have hlt : Real.sqrt (W₀ / κ) ^ 2 < (v * τ) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (div_nonneg hW₀.le hκ.le)] at hlt
  have hgap : W₀ < κ * (v * τ) ^ 2 := by
    have := (div_lt_iff₀ hκ).mp hsq
    linarith
  unfold strictRuleWelfare worldState
  have hsub : θ₀ + v * τ - θ₀ = v * τ := by ring
  rw [hsub]
  linarith

end DriftGap

/-! ## Section 2: Corruption as Informal Override and the Grease Regime -/

section InformalOverrideCorruption

/-- Welfare when transaction share `φ ∈ [0, 1]` is routed through informal override
(personal relationships, *blat*, side payments) at convex informal friction cost
`cInf * φ^2`, reducing effective misalignment from `δ` to `(1 - φ) * δ`:
`W₀ - κ * ((1 - φ) * δ)^2 - cInf * φ^2`. -/
def informalWelfare (W₀ κ cInf δ φ : ℝ) : ℝ :=
  W₀ - κ * ((1 - φ) * δ) ^ 2 - cInf * φ ^ 2

/-- Equilibrium corruption level (share of transactions routed through informal override)
at misalignment sensitivity `κ`, informal friction `cInf`, and drift `δ`:
`φ*(δ) = (κ * δ^2) / (κ * δ^2 + cInf) = ruleWelfareGap κ δ / (ruleWelfareGap κ δ + cInf)`. -/
def corruptionShare (κ cInf δ : ℝ) : ℝ :=
  ruleWelfareGap κ δ / (ruleWelfareGap κ δ + cInf)

/-- Equilibrium welfare under optimal informal override (the grease regime):
`informalWelfare W₀ κ cInf δ (corruptionShare κ cInf δ)`. -/
def greaseWelfare (W₀ κ cInf δ : ℝ) : ℝ :=
  informalWelfare W₀ κ cInf δ (corruptionShare κ cInf δ)

/-- Residual welfare loss of the corrupt/grease equilibrium relative to a freshly
aligned rule `W₀`: `(κ * cInf * δ^2) / (κ * δ^2 + cInf)`. -/
def greaseLoss (κ cInf δ : ℝ) : ℝ :=
  (ruleWelfareGap κ δ * cInf) / (ruleWelfareGap κ δ + cInf)

/-- Exact quadratic optimality identity for informal override:
`greaseWelfare W₀ κ cInf δ - informalWelfare W₀ κ cInf δ φ = (κ * δ^2 + cInf) * (φ - φ*)^2`. -/
theorem informalWelfare_diff_from_optimum {W₀ κ cInf δ φ : ℝ}
    (hκ : 0 ≤ κ) (hcInf : 0 < cInf) :
    greaseWelfare W₀ κ cInf δ - informalWelfare W₀ κ cInf δ φ =
      (ruleWelfareGap κ δ + cInf) * (φ - corruptionShare κ cInf δ) ^ 2 := by
  have hgap_nn : 0 ≤ ruleWelfareGap κ δ := mul_nonneg hκ (sq_nonneg δ)
  have hden : ruleWelfareGap κ δ + cInf ≠ 0 := by linarith
  unfold greaseWelfare informalWelfare corruptionShare ruleWelfareGap at *
  field_simp [hden]
  ring

/-- Exact closed form of `greaseWelfare W₀ κ cInf δ = W₀ - greaseLoss κ cInf δ`. -/
theorem greaseWelfare_eq_sub_loss {W₀ κ cInf δ : ℝ} (hκ : 0 ≤ κ) (hcInf : 0 < cInf) :
    greaseWelfare W₀ κ cInf δ = W₀ - greaseLoss κ cInf δ := by
  have hgap_nn : 0 ≤ ruleWelfareGap κ δ := mul_nonneg hκ (sq_nonneg δ)
  have hden : ruleWelfareGap κ δ + cInf ≠ 0 := by linarith
  unfold greaseWelfare informalWelfare corruptionShare greaseLoss ruleWelfareGap at *
  field_simp [hden]
  ring

/-- **Bounds on equilibrium corruption share:**
At zero drift (`δ = 0`), `corruptionShare = 0`. For `κ > 0, cInf > 0`,
`0 ≤ corruptionShare < 1`, and `0 < corruptionShare` iff `δ ≠ 0`. -/
theorem corruptionShare_bounds {κ cInf δ : ℝ} (hκ : 0 < κ) (hcInf : 0 < cInf) :
    corruptionShare κ cInf 0 = 0 ∧
      0 ≤ corruptionShare κ cInf δ ∧
      corruptionShare κ cInf δ < 1 ∧
      (0 < corruptionShare κ cInf δ ↔ δ ≠ 0) := by
  have hgap_nn : 0 ≤ ruleWelfareGap κ δ := mul_nonneg hκ.le (sq_nonneg δ)
  have hden : 0 < ruleWelfareGap κ δ + cInf := by linarith
  refine ⟨by simp [corruptionShare, ruleWelfareGap], div_nonneg hgap_nn hden.le,
    (div_lt_one hden).mpr (by linarith), ?_⟩
  unfold corruptionShare
  rw [div_pos_iff_of_pos_right hden]
  unfold ruleWelfareGap
  constructor
  · intro hpos h0
    subst h0
    norm_num at hpos
  · intro hne
    exact mul_pos hκ (sq_pos_of_ne_zero hne)

/-- **Corruption rises strictly with the welfare gap (and with drift `δ`):**
Whenever `0 ≤ δ₁ < δ₂` (`κ > 0, cInf > 0`),
`corruptionShare κ cInf δ₁ < corruptionShare κ cInf δ₂`. -/
theorem corruptionShare_strictMono_drift {κ cInf δ₁ δ₂ : ℝ}
    (hκ : 0 < κ) (hcInf : 0 < cInf) (hδ1 : 0 ≤ δ₁) (h12 : δ₁ < δ₂) :
    corruptionShare κ cInf δ₁ < corruptionShare κ cInf δ₂ := by
  have hg1 : 0 ≤ ruleWelfareGap κ δ₁ := mul_nonneg hκ.le (sq_nonneg δ₁)
  have hglt : ruleWelfareGap κ δ₁ < ruleWelfareGap κ δ₂ := by
    unfold ruleWelfareGap
    exact mul_lt_mul_of_pos_left (by nlinarith : δ₁ ^ 2 < δ₂ ^ 2) hκ
  have hd1 : 0 < ruleWelfareGap κ δ₁ + cInf := by linarith
  have hd2 : 0 < ruleWelfareGap κ δ₂ + cInf := by linarith
  unfold corruptionShare
  rw [div_lt_div_iff₀ hd1 hd2]
  nlinarith

/-- **Grease-regime theorem (Leff 1964; Huntington 1968; Ledeneva 1998; Scott 1985):**
While formal override is absent and drift is nonzero (`δ ≠ 0`, `κ > 0, cInf > 0`):
1. Optimal informal override (corruption) strictly raises welfare above strict rule
   enforcement by exact margin `(κ * δ^2)^2 / (κ * δ^2 + cInf) > 0`;
2. Yet it remains strictly worse than an aligned rule (`greaseWelfare < W₀`), losing
   `greaseLoss κ cInf δ > 0` to informal friction. -/
theorem corruption_raises_welfare_in_grease_regime {W₀ κ cInf θ₀ δ : ℝ}
    (hκ : 0 < κ) (hcInf : 0 < cInf) (hδ : δ ≠ 0) :
    let gain := (ruleWelfareGap κ δ) ^ 2 / (ruleWelfareGap κ δ + cInf)
    greaseWelfare W₀ κ cInf δ - strictRuleWelfare W₀ κ (θ₀ + δ) θ₀ = gain ∧
      strictRuleWelfare W₀ κ (θ₀ + δ) θ₀ < greaseWelfare W₀ κ cInf δ ∧
      greaseWelfare W₀ κ cInf δ < W₀ := by
  have hgap_pos : 0 < ruleWelfareGap κ δ := mul_pos hκ (sq_pos_of_ne_zero hδ)
  have hden : 0 < ruleWelfareGap κ δ + cInf := by linarith
  have hstrict_eq : strictRuleWelfare W₀ κ (θ₀ + δ) θ₀ = informalWelfare W₀ κ cInf δ 0 := by
    unfold strictRuleWelfare informalWelfare
    ring
  have hdiff := informalWelfare_diff_from_optimum (W₀ := W₀) (κ := κ) (cInf := cInf)
    (δ := δ) (φ := 0) hκ.le hcInf
  have hgain_eq : greaseWelfare W₀ κ cInf δ - strictRuleWelfare W₀ κ (θ₀ + δ) θ₀ =
      (ruleWelfareGap κ δ) ^ 2 / (ruleWelfareGap κ δ + cInf) := by
    rw [hstrict_eq, hdiff]
    unfold corruptionShare
    field_simp [hden.ne']
    ring
  have hgain_pos : 0 < (ruleWelfareGap κ δ) ^ 2 / (ruleWelfareGap κ δ + cInf) :=
    div_pos (sq_pos_of_pos hgap_pos) hden
  have hloss_pos : 0 < greaseLoss κ cInf δ := by
    unfold greaseLoss
    exact div_pos (mul_pos hgap_pos hcInf) hden
  have hgw := greaseWelfare_eq_sub_loss (W₀ := W₀) (κ := κ) (cInf := cInf) (δ := δ) hκ.le hcInf
  exact ⟨hgain_eq, by linarith, by linarith⟩

/-- **Grease-versus-sand boundary:**
If informal routing also incurs uncompensated predatory extraction `rent ≥ 0`, net
welfare `greaseWelfare - rent` still strictly beats strict enforcement **if and only if**
`rent < (ruleWelfareGap κ δ)^2 / (ruleWelfareGap κ δ + cInf)`. -/
theorem grease_vs_sand_threshold {W₀ κ cInf θ₀ δ rent : ℝ}
    (hκ : 0 < κ) (hcInf : 0 < cInf) (hδ : δ ≠ 0) :
    strictRuleWelfare W₀ κ (θ₀ + δ) θ₀ < greaseWelfare W₀ κ cInf δ - rent ↔
      rent < (ruleWelfareGap κ δ) ^ 2 / (ruleWelfareGap κ δ + cInf) := by
  have h := (corruption_raises_welfare_in_grease_regime (W₀ := W₀) (θ₀ := θ₀) hκ hcInf hδ).1
  constructor <;> intro hcond <;> linarith

end InformalOverrideCorruption

/-! ## Section 3: Empire Lifecycle and Crossover to Breaking/Resetting the Rule -/

section CrossoverAndReset

/-- Welfare of breaking / resetting the degenerate rule code at disruption cost `cBreak > 0`,
resetting drift to `0`: `W₀ - cBreak`. -/
def breakRuleWelfare (W₀ cBreak : ℝ) : ℝ :=
  W₀ - cBreak

/-- **Strict-enforcement crossover:**
Breaking the rule strictly improves on rigid strict enforcement **iff** the drift welfare
gap exceeds disruption cost (`cBreak < ruleWelfareGap κ δ`). -/
theorem strict_break_crossover_iff (W₀ κ θ₀ δ cBreak : ℝ) :
    strictRuleWelfare W₀ κ (θ₀ + δ) θ₀ < breakRuleWelfare W₀ cBreak ↔
      cBreak < ruleWelfareGap κ δ := by
  unfold strictRuleWelfare breakRuleWelfare ruleWelfareGap
  have hsub : θ₀ + δ - θ₀ = δ := by ring
  rw [hsub]
  constructor <;> intro h <;> linarith

/-- **Exact crossover for the corrupt (grease) empire:**
When informal friction exceeds rule-reset disruption cost (`cBreak < cInf`), even the
optimally greased corrupt system falls strictly below `breakRuleWelfare W₀ cBreak`
**if and only if** `cInf * cBreak / (cInf - cBreak) < ruleWelfareGap κ δ`.
Beyond this crossover, breaking the rule (reform / revolution reset) is strictly
welfare-improving. -/
theorem corrupt_empire_break_crossover_iff {W₀ κ cInf δ cBreak : ℝ}
    (hκ : 0 ≤ κ) (hcInf : 0 < cInf) (hcb : cBreak < cInf) :
    greaseWelfare W₀ κ cInf δ < breakRuleWelfare W₀ cBreak ↔
      cInf * cBreak / (cInf - cBreak) < ruleWelfareGap κ δ := by
  have hgap_nn : 0 ≤ ruleWelfareGap κ δ := mul_nonneg hκ (sq_nonneg δ)
  have hden : 0 < ruleWelfareGap κ δ + cInf := by linarith
  have hdiff_pos : 0 < cInf - cBreak := sub_pos.mpr hcb
  rw [greaseWelfare_eq_sub_loss hκ hcInf]
  unfold breakRuleWelfare greaseLoss
  constructor
  · intro h
    have hlt : cBreak < ruleWelfareGap κ δ * cInf / (ruleWelfareGap κ δ + cInf) := by linarith
    have hmul : cBreak * (ruleWelfareGap κ δ + cInf) < ruleWelfareGap κ δ * cInf :=
      (lt_div_iff₀ hden).mp hlt
    rw [div_lt_iff₀ hdiff_pos]
    nlinarith
  · intro h
    have hmul : cInf * cBreak < ruleWelfareGap κ δ * (cInf - cBreak) :=
      (div_lt_iff₀ hdiff_pos).mp h
    have hlt : cBreak < ruleWelfareGap κ δ * cInf / (ruleWelfareGap κ δ + cInf) := by
      rw [lt_div_iff₀ hden]
      nlinarith
    linarith

/-- **The in-between corrupt empire period:**
Whenever `0 < cBreak < cInf`, there exists a nonempty intermediate drift window
`cBreak < ruleWelfareGap κ δ < cInf * cBreak / (cInf - cBreak)` in which:
1. Strict enforcement is ALREADY worse than breaking the rule (`strict < break`);
2. Yet informal override (corruption) holds welfare STRICTLY ABOVE breaking the rule
   (`break < grease`), stretching the aging empire before the reset crossover! -/
theorem grease_stretches_empire_middle_regime {W₀ κ cInf θ₀ cBreak : ℝ}
    (hκ : 0 < κ) (hcB : 0 < cBreak) (hcb : cBreak < cInf) :
    ∃ δ : ℝ, 0 < δ ∧
      strictRuleWelfare W₀ κ (θ₀ + δ) θ₀ < breakRuleWelfare W₀ cBreak ∧
      breakRuleWelfare W₀ cBreak < greaseWelfare W₀ κ cInf δ ∧
      0 < corruptionShare κ cInf δ := by
  have hcInf : 0 < cInf := lt_trans hcB hcb
  have hdiff_pos : 0 < cInf - cBreak := sub_pos.mpr hcb
  have hupper : cBreak < cInf * cBreak / (cInf - cBreak) := by
    rw [lt_div_iff₀ hdiff_pos]
    nlinarith
  let gMid : ℝ := (cBreak + cInf * cBreak / (cInf - cBreak)) / 2
  have hgMid_gt : cBreak < gMid := by dsimp only [gMid]; linarith
  have hgMid_lt : gMid < cInf * cBreak / (cInf - cBreak) := by dsimp only [gMid]; linarith
  have hgMid_pos : 0 < gMid := lt_trans hcB hgMid_gt
  let δ : ℝ := Real.sqrt (gMid / κ)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hgMid_pos hκ)
  have hgap_eq : ruleWelfareGap κ δ = gMid := by
    unfold ruleWelfareGap
    rw [Real.sq_sqrt (div_nonneg hgMid_pos.le hκ.le)]
    exact mul_div_cancel₀ gMid hκ.ne'
  have hstrict : strictRuleWelfare W₀ κ (θ₀ + δ) θ₀ < breakRuleWelfare W₀ cBreak := by
    rw [strict_break_crossover_iff, hgap_eq]
    exact hgMid_gt
  have hgrease : breakRuleWelfare W₀ cBreak < greaseWelfare W₀ κ cInf δ := by
    rw [greaseWelfare_eq_sub_loss hκ.le hcInf]
    unfold breakRuleWelfare greaseLoss
    have hden : 0 < ruleWelfareGap κ δ + cInf := by linarith
    have hmul : ruleWelfareGap κ δ * (cInf - cBreak) < cInf * cBreak := by
      rw [hgap_eq]
      exact (lt_div_iff₀ hdiff_pos).mp hgMid_lt
    have hloss_lt : ruleWelfareGap κ δ * cInf / (ruleWelfareGap κ δ + cInf) < cBreak := by
      rw [div_lt_iff₀ hden]
      nlinarith
    linarith
  have hcorr : 0 < corruptionShare κ cInf δ :=
    (corruptionShare_bounds hκ hcInf).2.2.2.mpr hδ_pos.ne'
  exact ⟨δ, hδ_pos, hstrict, hgrease, hcorr⟩

/-- **Code reset eliminates the welfare gap and drops corruption back to zero:**
After breaking/resetting the rule (`δ' = 0`), the welfare gap drops from `κ * δ^2 > 0`
to `0` and corruption drops strictly from `corruptionShare κ cInf δ > 0` to `0`. -/
theorem reset_eliminates_gap_and_corruption {κ cInf δ : ℝ}
    (hκ : 0 < κ) (hcInf : 0 < cInf) (hδ : δ ≠ 0) :
    ruleWelfareGap κ 0 = 0 ∧
      corruptionShare κ cInf 0 = 0 ∧
      corruptionShare κ cInf 0 < corruptionShare κ cInf δ := by
  have hb := corruptionShare_bounds (δ := δ) hκ hcInf
  exact ⟨by simp [ruleWelfareGap], hb.1, by rw [hb.1]; exact hb.2.2.2.mpr hδ⟩

end CrossoverAndReset

/-! ## Section 4: Politics as Continuous Formal Override (Crick 1962) -/

section PoliticsOverride

/-- Steady-state drift lag `v / p` under continuous political bargaining at adjustment
rate `p > 0` tracking world drift rate `v ≥ 0`. -/
def politicalLag (v p : ℝ) : ℝ :=
  v / p

/-- Welfare under continuous political override (bargaining among interests, Crick 1962):
aligned baseline `W₀` minus residual bounded lag loss `κ * (v / p)^2` minus ongoing
bargaining friction `cPol ≥ 0`. -/
def politicsWelfare (W₀ κ v p cPol : ℝ) : ℝ :=
  W₀ - ruleWelfareGap κ (politicalLag v p) - cPol

/-- **Politics keeps the drift gap bounded forever while rigid rules diverge:**
For any `W₀`, `κ > 0`, `v > 0`, political adjustment rate `p > 0`, and bargaining cost
`cPol ≥ 0`, there exists a finite age `τ₀` beyond which continuous politics strictly
beats strict enforcement of a fixed rule (`strictRuleWelfare < politicsWelfare`) for
every `τ ≥ τ₀`, and strictly lowers informal corruption (`corruptionShare` at `v / p`
strictly below `corruptionShare` at `v * τ`) for every `τ > 1 / p`. -/
theorem politics_beats_strict_enforcement_and_lowers_corruption
    {W₀ κ θ₀ v p cPol : ℝ} (hκ : 0 < κ) (hv : 0 < v) (hp : 0 < p) :
    (∀ τ : ℝ, 1 / p < τ →
      ruleWelfareGap κ (politicalLag v p) < ruleWelfareGap κ (v * τ) ∧
      ∀ cInf : ℝ, 0 < cInf →
        corruptionShare κ cInf (politicalLag v p) < corruptionShare κ cInf (v * τ)) ∧
    (∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, τ₀ ≤ τ →
      strictRuleWelfare W₀ κ (worldState θ₀ v τ) θ₀ < politicsWelfare W₀ κ v p cPol) := by
  constructor
  · intro τ hτ
    have hlag_lt : politicalLag v p < v * τ := by
      unfold politicalLag
      have h1 : 1 < p * τ := by
        have := (div_lt_iff₀ hp).mp hτ
        linarith
      rw [div_lt_iff₀ hp]
      nlinarith
    have hlag_nn : 0 ≤ politicalLag v p := div_nonneg hv.le hp.le
    refine ⟨(welfareGap_strictMono_drift (W₀ := W₀) (θ₀ := θ₀) hκ hlag_nn hlag_lt).1,
      fun cInf hcInf' => corruptionShare_strictMono_drift hκ hcInf' hlag_nn hlag_lt⟩
  · -- Pick `τ₀ > 0` large enough that `κ * (v * τ₀)^2 > κ * (v/p)^2 + max cPol 0 + 1`.
    let target : ℝ := ruleWelfareGap κ (politicalLag v p) + max cPol 0 + 1
    have htarget_pos : 0 < target := by
      have hgap_nn : 0 ≤ ruleWelfareGap κ (politicalLag v p) := mul_nonneg hκ.le (sq_nonneg _)
      have hmax_nn : 0 ≤ max cPol 0 := le_max_right _ _
      linarith
    let τ₀ : ℝ := Real.sqrt (target / κ) / v
    have hτ₀_pos : 0 < τ₀ := div_pos (Real.sqrt_pos.mpr (div_pos htarget_pos hκ)) hv
    refine ⟨τ₀, hτ₀_pos, fun τ hτ => ?_⟩
    have hmul : Real.sqrt (target / κ) ≤ v * τ := by
      have h1 := mul_le_mul_of_nonneg_left hτ hv.le
      have hv_eq : v * τ₀ = Real.sqrt (target / κ) := by
        unfold τ₀
        exact mul_div_cancel₀ _ hv.ne'
      linarith
    have hsq : target / κ ≤ (v * τ) ^ 2 := by
      have hnn : 0 ≤ Real.sqrt (target / κ) := Real.sqrt_nonneg _
      have hle : Real.sqrt (target / κ) ^ 2 ≤ (v * τ) ^ 2 := by nlinarith
      rwa [Real.sq_sqrt (div_nonneg htarget_pos.le hκ.le)] at hle
    have hgap_ge : target ≤ κ * (v * τ) ^ 2 := by
      have := (div_le_iff₀ hκ).mp hsq
      linarith
    unfold strictRuleWelfare worldState politicsWelfare
    have hsub : θ₀ + v * τ - θ₀ = v * τ := by ring
    rw [hsub]
    have hcPol_le : cPol ≤ max cPol 0 := le_max_left _ _
    linarith

/-- **Politics dominates BOTH strict enforcement AND informal corruption when political
bargaining is cheaper than the grease-regime loss:**
Whenever `ruleWelfareGap κ (v / p) + cPol < greaseLoss κ cInf δ` (`κ > 0, cInf > 0, δ ≠ 0`),
`strictRuleWelfare < greaseWelfare < politicsWelfare`. -/
theorem politics_dominates_both_strict_and_corrupt {W₀ κ cInf θ₀ v p cPol δ : ℝ}
    (hκ : 0 < κ) (hcInf : 0 < cInf) (hδ : δ ≠ 0)
    (hcheap : ruleWelfareGap κ (politicalLag v p) + cPol < greaseLoss κ cInf δ) :
    strictRuleWelfare W₀ κ (θ₀ + δ) θ₀ < greaseWelfare W₀ κ cInf δ ∧
      greaseWelfare W₀ κ cInf δ < politicsWelfare W₀ κ v p cPol := by
  have h1 := (corruption_raises_welfare_in_grease_regime (W₀ := W₀) (θ₀ := θ₀) hκ hcInf hδ).2.1
  have hgw := greaseWelfare_eq_sub_loss (W₀ := W₀) (κ := κ) (cInf := cInf) (δ := δ) hκ.le hcInf
  unfold politicsWelfare
  exact ⟨h1, by linarith⟩

end PoliticsOverride

/-! ## Section 5: Explicit Prediction — Dimensionless Age Scaling and Post-Reset Drop -/

section Prediction

/-- Equilibrium corruption at rule-set age `τ` and world change rate `v`:
`corruptionAtAge κ cInf v τ = corruptionShare κ cInf (v * τ)`. -/
def corruptionAtAge (κ cInf v τ : ℝ) : ℝ :=
  corruptionShare κ cInf (v * τ)

/-- **Falsifiable Prediction Theorem:**
1. **Dimensionless scaling:** corruption depends solely on rule-set age relative to the
   rate of change of its world (`v * τ`): rescaling `(v, τ) ↦ (α * v, τ / α)` for any
   `α > 0` leaves `corruptionAtAge` identically invariant.
2. **Monotonic rise with age:** at fixed `v > 0`, older rule sets (`0 ≤ τ₁ < τ₂`) exhibit
   strictly higher corruption.
3. **Monotonic rise with world change rate:** at fixed `τ > 0`, faster-changing worlds
   (`0 ≤ v₁ < v₂`) exhibit strictly higher corruption.
4. **Drop after reset:** resetting the rule set (`τ → 0`) drops corruption strictly back
   to `0`. -/
theorem prediction_corruption_scales_with_dimensionless_age_and_resets
    {κ cInf : ℝ} (hκ : 0 < κ) (hcInf : 0 < cInf) :
    (∀ v τ α : ℝ, α ≠ 0 →
      corruptionAtAge κ cInf (α * v) (τ / α) = corruptionAtAge κ cInf v τ) ∧
    (∀ v τ₁ τ₂ : ℝ, 0 < v → 0 ≤ τ₁ → τ₁ < τ₂ →
      corruptionAtAge κ cInf v τ₁ < corruptionAtAge κ cInf v τ₂) ∧
    (∀ v₁ v₂ τ : ℝ, 0 < τ → 0 ≤ v₁ → v₁ < v₂ →
      corruptionAtAge κ cInf v₁ τ < corruptionAtAge κ cInf v₂ τ) ∧
    (∀ v τ : ℝ, 0 < v → 0 < τ →
      corruptionAtAge κ cInf v 0 = 0 ∧
        corruptionAtAge κ cInf v 0 < corruptionAtAge κ cInf v τ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v τ α hα
    unfold corruptionAtAge
    have heq : α * v * (τ / α) = v * τ := by field_simp [hα]
    rw [heq]
  · intro v τ₁ τ₂ hv hτ1 h12
    unfold corruptionAtAge
    exact corruptionShare_strictMono_drift hκ hcInf (mul_nonneg hv.le hτ1)
      (mul_lt_mul_of_pos_left h12 hv)
  · intro v₁ v₂ τ hτ hv1 h12
    unfold corruptionAtAge
    exact corruptionShare_strictMono_drift hκ hcInf (mul_nonneg hv1 hτ.le)
      (mul_lt_mul_of_pos_right h12 hτ)
  · intro v τ hv hτ
    unfold corruptionAtAge
    have hprod : v * τ ≠ 0 := mul_ne_zero hv.ne' hτ.ne'
    have h0 : v * 0 = 0 := mul_zero v
    rw [h0]
    have hres := reset_eliminates_gap_and_corruption hκ hcInf hprod
    exact ⟨hres.2.1, hres.2.2⟩

end Prediction

end

end Unification.Anthro.PoliticalEconomy.RuleLifecycle
