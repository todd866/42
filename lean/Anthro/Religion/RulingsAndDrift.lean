/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.Tiers
import Anthro.PoliticalEconomy.RulesAndGood
import Anthro.PoliticalEconomy.RuleLifecycle
import Anthro.Religion.UndefinedGood

/-!
# Religion Module 2: Rulings from Projections plus Circumstances, Drift Decay, and Interpretive Override

Derives legal rulings as optimal for a tradition's fixed **pedagogical projections**
(articulated ends such as the five *maqāṣid al-sharīʿa*, which remain projections of the
undefined good from Module 1 rather than definitions of it) under live **circumstances**,
and links frozen ruling codes to `Unification.Anthro.PoliticalEconomy.RuleLifecycle`.

## Main results

1. **Rulings change with circumstances while projections stay fixed
   (`ruling_changes_with_circumstances_fixed_projections`,
   `quadraticFit_diff_from_derived`, `derivedOptimalRuling_unique_maximizer`,
   `derivedOptimalRuling_strictMono_circumstances`, `derivedOptimalRuling_affine_shift`):**
   * *Discrete setting*: for a fixed weighted projection family `w : Fin k → ℝ`, if candidate
     ruling `r₁` strictly maximizes weighted fit under circumstance `c₁` while `r₂` beats `r₁`
     under circumstance `c₂`, then the optimal ruling changes (`r₁ ≠ r₂`) with `w` unchanged.
   * *Continuous multi-projection setting*: minimizing weighted quadratic shortfall
     `∑ j, w j * (r - target j c)^2` across `k` projections (`W = ∑ j, w j > 0`) yields the
     unique optimal ruling `derivedOptimalRuling w target c = (∑ j, w j * target j c) / W`,
     satisfying the exact parallel-axis identity
     `fit(r*) - fit(r) = W * (r - r*)^2`, and shifting strictly monotonically with
     circumstance shifts while weights `w` remain fixed.
2. **Exact bridge to `PoliticalEconomy.RuleLifecycle` (`quadraticFit_links_rule_lifecycle`):**
   Evaluating multi-projection `quadraticFit` at a frozen ruling `r` equals
   `RuleLifecycle.strictRuleWelfare` with aligned peak `W₀_eff = quadraticFit ... r*` and
   sensitivity `κ = ∑ j, w j`.
3. **Frozen ruling fit decays under circumstance drift
   (`frozen_ruling_fit_decays_with_drift`, `frozen_ruling_degenerates_negative`):**
   Pinning rulings at `τ = 0` (`r = θ₀`) while circumstances drift as `θ(τ) = θ₀ + v * τ`
   (`v > 0`) causes fit to fall strictly by `κ * (v * τ)^2` and eventually turn strictly
   negative once `τ > √(W₀ / κ) / v`.
4. **Removing the override ("closing the gates of *ijtihād*") versus active interpretive
   override (`removing_override_raises_informal_workarounds`,
   `active_override_beats_frozen_rulings`, `active_override_dominates_workarounds`,
   `reform_reset_restores_fit`):**
   * Reusing `RuleLifecycle`, removing formal interpretive override drives up informal
     workarounds (`informalWorkaroundShare = corruptionShare κ cWork (v * τ)`) strictly with
     dimensionless age `v * τ`, which mitigate rigid-code loss (`frozen < workaround < W₀`)
     without reaching aligned fit.
   * Maintaining active formal override at adjustment rate `p > 0` and deliberation cost
     `cIjt ≥ 0` bounds lag at `v / p` forever, strictly beats a frozen code for all `τ ≥ τ₀`,
     strictly lowers informal workarounds for all `τ > 1 / p`, and dominates both frozen
     rulings and informal workarounds whenever deliberation plus bounded lag cost lies below
     `greaseLoss`.

## Historiographical note on "closing the gates of *ijtihād*" (`CONJECTURE`)

**CONJECTURE (`closingGatesIjtihadConjecture`, `informalWorkaroundConjecture`):**
Connecting the structural counterfactual of removing formal override (`frozenRulingFit`) to
the historiographical debate over *insidād bāb al-ijtihād* ("closing the gate of
*ijtihād*") is an explicit conjecture, not a historical assertion that Islamic law actually
froze:

* Earlier twentieth-century Orientalist scholarship — notably J. Schacht (*An Introduction
  to Islamic Law*, Oxford University Press, 1964) and N. J. Coulson (*A History of Islamic
  Law*, Edinburgh University Press, 1964) — argued that Sunni jurisprudence declared the
  gate of independent legal reasoning (*ijtihād*) closed around the 4th/10th century,
  leaving later jurists confined to *taqlīd* (precedent-following).
* **W. B. Hallaq (1984)**, *"Was the Gate of Ijtihad Closed?"*, *International Journal of
  Middle East Studies* **16**(1), 3–41, doi `10.1017/S0020743800027598`, challenged and
  largely overturned that thesis using primary *uṣūl al-fiqh* and *fatwā* sources,
  demonstrating that *ijtihād* remained active in both legal theory and juristic practice
  across subsequent centuries; discussions of the absence of *mujtahid*s emerged only in the
  6th/12th century and never terminated contextual legal adaptation.
* The theorems here therefore formalize the **structural counterfactual**: *if* a legal
  tradition removes its interpretive override while circumstances drift, fit decays
  quadratically and informal workarounds (*ḥiyal* / customary bypass) rise — which helps
  explain *why* living traditions in practice retained mechanisms of ongoing *ijtihād* and
  contextual adaptation rather than remaining strictly frozen.
-/

namespace Unification.Anthro.Religion.RulingsAndDrift

noncomputable section

open Finset BigOperators
open Unification.Anthro.PoliticalEconomy
open Unification.Anthro.PoliticalEconomy.RuleLifecycle

/-! ## Epistemic Status Tags -/

/-- CONJECTURE: Identifying the structural counterfactual of removing formal override
(`frozenRulingFit` vs `openOverrideFit`) with the historiographical debate over
*insidād bāb al-ijtihād* (Schacht 1964; Coulson 1964; overturned by Hallaq 1984,
*IJMES* 16(1): 3–41, doi `10.1017/S0020743800027598`). -/
def closingGatesIjtihadConjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Identifying `informalWorkaroundShare` under a frozen code with informal
legal stratagems (*ḥiyal*) or customary evasion when formal interpretive override is
blocked. -/
def informalWorkaroundConjecture : ClaimStatus := .conjecture

/-! ## Section 1: Discrete Rulings Derived from Fixed Projections plus Circumstances -/

section DiscreteRulings

/-- A system of `k` fixed pedagogical projections weighted by `w : Fin k → ℝ`, scoring
candidate rulings `R` under circumstances `C`. The weights `w` represent a tradition's
articulated ends (projections toward the undefined good), held fixed as circumstances vary. -/
structure ProjectionSystem (C R : Type*) (k : ℕ) where
  w : Fin k → ℝ
  eval : Fin k → C → R → ℝ

/-- Weighted projection score of candidate ruling `r` under circumstance `c`. -/
def rulingScore {C R : Type*} {k : ℕ} (sys : ProjectionSystem C R k) (c : C) (r : R) : ℝ :=
  ∑ j : Fin k, sys.w j * sys.eval j c r

/-- `rStar` is an optimal ruling for `sys` under circumstance `c`. -/
def IsOptimalRuling {C R : Type*} {k : ℕ} (sys : ProjectionSystem C R k) (c : C) (rStar : R) :
    Prop :=
  ∀ r : R, rulingScore sys c r ≤ rulingScore sys c rStar

/-- `rStar` is the strictly unique optimal ruling for `sys` under circumstance `c`. -/
def IsStrictOptimalRuling {C R : Type*} {k : ℕ} (sys : ProjectionSystem C R k) (c : C)
    (rStar : R) : Prop :=
  ∀ r : R, r ≠ rStar → rulingScore sys c r < rulingScore sys c rStar

/-- Every strictly optimal ruling is optimal. -/
theorem isOptimalRuling_of_strict {C R : Type*} {k : ℕ} {sys : ProjectionSystem C R k}
    {c : C} {rStar : R} (h : IsStrictOptimalRuling sys c rStar) :
    IsOptimalRuling sys c rStar := by
  intro r
  by_cases hr : r = rStar
  · subst hr; exact le_rfl
  · exact (h r hr).le

/-- **Rulings change with circumstances while projections remain fixed:**
For the exact same projection system `sys` (identical fixed weights `sys.w`), if `r₁` is
optimal under `c₁` and `r₂` is optimal under `c₂`, and `r₂` strictly outperforms `r₁` under
`c₂`, then `r₁ ≠ r₂`. -/
theorem ruling_changes_with_circumstances_fixed_projections {C R : Type*} {k : ℕ}
    (sys : ProjectionSystem C R k) {c₁ c₂ : C} {r₁ r₂ : R}
    (_hopt1 : IsOptimalRuling sys c₁ r₁)
    (hopt2 : IsOptimalRuling sys c₂ r₂)
    (hshift : rulingScore sys c₂ r₁ < rulingScore sys c₂ r₂) :
    r₁ ≠ r₂ ∧ rulingScore sys c₂ r₁ < rulingScore sys c₂ r₂ ∧
      IsOptimalRuling sys c₂ r₂ := by
  refine ⟨?_, hshift, hopt2⟩
  intro heq
  subst heq
  exact lt_irrefl _ hshift

/-- **Symmetric two-circumstance reversal under fixed projections:**
If `r₁` strictly beats `r₂` under `c₁` while `r₂` strictly beats `r₁` under `c₂` for the same
fixed weights `sys.w`, then any optimal ruling under `c₁` differs from `r₂`, any optimal
ruling under `c₂` differs from `r₁`, and `r₁ ≠ r₂`. -/
theorem ruling_reversal_under_circumstance_shift {C R : Type*} {k : ℕ}
    (sys : ProjectionSystem C R k) {c₁ c₂ : C} {r₁ r₂ : R}
    (h1 : rulingScore sys c₁ r₂ < rulingScore sys c₁ r₁)
    (h2 : rulingScore sys c₂ r₁ < rulingScore sys c₂ r₂) :
    r₁ ≠ r₂ ∧ ¬ IsOptimalRuling sys c₁ r₂ ∧ ¬ IsOptimalRuling sys c₂ r₁ := by
  refine ⟨fun heq => lt_irrefl _ (heq ▸ h1), ?_, ?_⟩
  · intro hopt
    have hle := hopt r₁
    linarith
  · intro hopt
    have hle := hopt r₂
    linarith

end DiscreteRulings

/-! ## Section 2: Continuous Multi-Projection Optimal Ruling and Circumstance Monotonicity -/

section ContinuousRulings

/-- Total projection weight `∑ j, w j`. -/
def totalWeight {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, w j

/-- Unique optimal continuous ruling derived from `k` fixed pedagogical projection weights
`w` and circumstance-dependent projection targets `target j c`:
`(∑ j, w j * target j c) / (∑ j, w j)`. -/
def derivedOptimalRuling {C : Type*} {k : ℕ} (w : Fin k → ℝ) (target : Fin k → C → ℝ)
    (c : C) : ℝ :=
  (∑ j : Fin k, w j * target j c) / totalWeight w

/-- Multi-projection quadratic fit of candidate ruling `r` under circumstance `c` with
baseline aligned surplus `W₀`: `W₀ - ∑ j, w j * (r - target j c)^2`. -/
def quadraticFit {C : Type*} {k : ℕ} (W₀ : ℝ) (w : Fin k → ℝ) (target : Fin k → C → ℝ)
    (c : C) (r : ℝ) : ℝ :=
  W₀ - ∑ j : Fin k, w j * (r - target j c) ^ 2

/-- **Exact parallel-axis optimality identity across `k` projections:**
When `totalWeight w ≠ 0`, the fit shortfall of any candidate ruling `r` relative to
`r* = derivedOptimalRuling w target c` is exactly `(totalWeight w) * (r - r*)^2`. -/
theorem quadraticFit_diff_from_derived {C : Type*} {k : ℕ} (W₀ : ℝ) (w : Fin k → ℝ)
    (target : Fin k → C → ℝ) (c : C) (r : ℝ) (hW : totalWeight w ≠ 0) :
    quadraticFit W₀ w target c (derivedOptimalRuling w target c) -
        quadraticFit W₀ w target c r =
      totalWeight w * (r - derivedOptimalRuling w target c) ^ 2 := by
  set rStar := derivedOptimalRuling w target c
  have hcross : ∑ j : Fin k, w j * (rStar - target j c) = 0 := by
    have h1 : ∑ j : Fin k, w j * (rStar - target j c) =
        rStar * (∑ j : Fin k, w j) - ∑ j : Fin k, w j * target j c := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1]
    have hr : rStar * totalWeight w = ∑ j : Fin k, w j * target j c :=
      div_mul_cancel₀ _ hW
    unfold totalWeight at hr
    linarith
  have hexpand : ∑ j : Fin k, w j * (r - target j c) ^ 2 -
      ∑ j : Fin k, w j * (rStar - target j c) ^ 2 =
      totalWeight w * (r - rStar) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin k,
        w j * (r - target j c) ^ 2 - w j * (rStar - target j c) ^ 2 =
          w j * (r - rStar) ^ 2 + 2 * (r - rStar) * (w j * (rStar - target j c)) := fun j => by
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hcross]
    unfold totalWeight
    ring
  unfold quadraticFit
  linarith

/-- **`derivedOptimalRuling` is the unique global maximizer of `quadraticFit`:**
Whenever `0 < totalWeight w`, every ruling `r ≠ r*` achieves strictly lower fit than `r*`. -/
theorem derivedOptimalRuling_unique_maximizer {C : Type*} {k : ℕ} (W₀ : ℝ) (w : Fin k → ℝ)
    (target : Fin k → C → ℝ) (c : C) (hW : 0 < totalWeight w) :
    (∀ r : ℝ, quadraticFit W₀ w target c r ≤
      quadraticFit W₀ w target c (derivedOptimalRuling w target c)) ∧
    (∀ r : ℝ, r ≠ derivedOptimalRuling w target c →
      quadraticFit W₀ w target c r <
        quadraticFit W₀ w target c (derivedOptimalRuling w target c)) := by
  constructor
  · intro r
    have hdiff := quadraticFit_diff_from_derived W₀ w target c r hW.ne'
    have hnn : 0 ≤ totalWeight w * (r - derivedOptimalRuling w target c) ^ 2 :=
      mul_nonneg hW.le (sq_nonneg _)
    linarith
  · intro r hne
    have hdiff := quadraticFit_diff_from_derived W₀ w target c r hW.ne'
    have hpos : 0 < totalWeight w * (r - derivedOptimalRuling w target c) ^ 2 :=
      mul_pos hW (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith

/-- **Derived ruling shifts strictly with circumstances while projection weights are fixed:**
If `w j ≥ 0` for all `j` (`totalWeight w > 0`), all projection targets move weakly upward
from `c₁` to `c₂`, and at least one positively weighted projection `j₀` moves strictly
upward, then `derivedOptimalRuling w target c₁ < derivedOptimalRuling w target c₂`. -/
theorem derivedOptimalRuling_strictMono_circumstances {C : Type*} {k : ℕ} (w : Fin k → ℝ)
    (target : Fin k → C → ℝ) {c₁ c₂ : C}
    (hw : ∀ j : Fin k, 0 ≤ w j) (hW : 0 < totalWeight w)
    (hle : ∀ j : Fin k, target j c₁ ≤ target j c₂)
    (hstrict : ∃ j₀ : Fin k, 0 < w j₀ ∧ target j₀ c₁ < target j₀ c₂) :
    derivedOptimalRuling w target c₁ < derivedOptimalRuling w target c₂ := by
  unfold derivedOptimalRuling
  rw [div_lt_div_iff_of_pos_right hW]
  obtain ⟨j₀, hw0, hlt0⟩ := hstrict
  refine Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hw j)) ?_
  exact ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left hlt0 hw0⟩

/-- Under affine circumstance targets `target j c = a j + b j * c`, shifting circumstance
by `Δc` shifts `derivedOptimalRuling` by `((∑ j, w j * b j) / totalWeight w) * Δc`. -/
theorem derivedOptimalRuling_affine_shift {k : ℕ} (w a b : Fin k → ℝ) (c₁ c₂ : ℝ) :
    derivedOptimalRuling w (fun j c => a j + b j * c) c₂ -
        derivedOptimalRuling w (fun j c => a j + b j * c) c₁ =
      ((∑ j : Fin k, w j * b j) / totalWeight w) * (c₂ - c₁) := by
  unfold derivedOptimalRuling
  have hnum : (∑ j : Fin k, w j * (a j + b j * c₂)) -
      (∑ j : Fin k, w j * (a j + b j * c₁)) =
      (∑ j : Fin k, w j * b j) * (c₂ - c₁) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← sub_div, hnum, mul_div_right_comm]

/-- **Exact bridge from multi-projection `quadraticFit` to `RuleLifecycle.strictRuleWelfare`:**
Evaluating `quadraticFit` at any frozen ruling `r` equals `RuleLifecycle.strictRuleWelfare`
with aligned baseline `W₀_eff = quadraticFit W₀ w target c r*`, sensitivity `κ = totalWeight w`,
and live world state `θ = r*`. -/
theorem quadraticFit_links_rule_lifecycle {C : Type*} {k : ℕ} (W₀ : ℝ) (w : Fin k → ℝ)
    (target : Fin k → C → ℝ) (c : C) (r : ℝ) (hW : totalWeight w ≠ 0) :
    quadraticFit W₀ w target c r =
      strictRuleWelfare
        (quadraticFit W₀ w target c (derivedOptimalRuling w target c))
        (totalWeight w)
        (derivedOptimalRuling w target c)
        r := by
  have hdiff := quadraticFit_diff_from_derived W₀ w target c r hW
  unfold strictRuleWelfare
  have hsq : (derivedOptimalRuling w target c - r) ^ 2 =
      (r - derivedOptimalRuling w target c) ^ 2 := by ring
  rw [hsq]
  linarith

end ContinuousRulings

/-! ## Section 3: Frozen Ruling Drift Decay and Interpretive Override Lifecycle -/

section OverrideLifecycle

/-- Fit of a frozen ruling set pinned at initial optimum `θ₀` (`τ = 0`) while circumstances
drift as `θ(τ) = θ₀ + v * τ` (`v > 0`). Directly reuses `RuleLifecycle.strictRuleWelfare`. -/
def frozenRulingFit (W₀ κ θ₀ v τ : ℝ) : ℝ :=
  strictRuleWelfare W₀ κ (worldState θ₀ v τ) θ₀

/-- Fit shortfall of a frozen ruling set after age `τ` at drift rate `v`: `κ * (v * τ)^2`. -/
def frozenRulingShortfall (κ v τ : ℝ) : ℝ :=
  ruleWelfareGap κ (v * τ)

/-- Equilibrium share of cases routed through informal workarounds (customary bypass /
legal stratagems) when formal interpretive override is removed. Reuses
`RuleLifecycle.corruptionAtAge`. -/
def informalWorkaroundShare (κ cWork v τ : ℝ) : ℝ :=
  corruptionAtAge κ cWork v τ

/-- Fit under optimal informal workarounds when formal override is blocked. Reuses
`RuleLifecycle.greaseWelfare`. -/
def informalWorkaroundFit (W₀ κ cWork v τ : ℝ) : ℝ :=
  greaseWelfare W₀ κ cWork (v * τ)

/-- Fit under an active formal interpretive override (ongoing juristic reasoning at
adjustment rate `p > 0` and deliberation cost `cIjt ≥ 0`). Reuses
`RuleLifecycle.politicsWelfare`. -/
def openOverrideFit (W₀ κ v p cIjt : ℝ) : ℝ :=
  politicsWelfare W₀ κ v p cIjt

/-- **Frozen ruling set starts optimal at `τ = 0`, then decays strictly as circumstances
drift (`v > 0, κ > 0`):**
Reuses `RuleLifecycle.rule_good_at_introduction` and `welfareGap_strictMono_drift`. -/
theorem frozen_ruling_fit_decays_with_drift {W₀ κ θ₀ v τ₁ τ₂ : ℝ}
    (hW₀ : 0 < W₀) (hκ : 0 < κ) (hv : 0 < v) (hτ1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) :
    frozenRulingFit W₀ κ θ₀ v 0 = W₀ ∧
      frozenRulingShortfall κ v τ₁ < frozenRulingShortfall κ v τ₂ ∧
      frozenRulingFit W₀ κ θ₀ v τ₂ < frozenRulingFit W₀ κ θ₀ v τ₁ := by
  have h0 := (rule_good_at_introduction (κ := κ) (θ₀ := θ₀) (v := v) hW₀).1
  have hd1 : 0 ≤ v * τ₁ := mul_nonneg hv.le hτ1
  have hlt : v * τ₁ < v * τ₂ := mul_lt_mul_of_pos_left h12 hv
  have hdecay := welfareGap_strictMono_drift (W₀ := W₀) (θ₀ := θ₀) hκ hd1 hlt
  exact ⟨h0, hdecay.1, hdecay.2⟩

/-- **A frozen ruling set eventually degenerates to strictly negative fit:**
Once age `τ > √(W₀ / κ) / v`, strict enforcement of the frozen ruling set produces strictly
negative fit. Reuses `RuleLifecycle.fixed_rule_degenerates_to_negative_welfare`. -/
theorem frozen_ruling_degenerates_negative {W₀ κ θ₀ v τ : ℝ}
    (hW₀ : 0 < W₀) (hκ : 0 < κ) (hv : 0 < v)
    (hage : Real.sqrt (W₀ / κ) / v < τ) :
    frozenRulingFit W₀ κ θ₀ v τ < 0 :=
  fixed_rule_degenerates_to_negative_welfare hW₀ hκ hv hage

/-- **Removing the formal override raises informal workarounds as drift accumulates:**
For `κ > 0, cWork > 0, v > 0`:
1. Informal workarounds scale solely with dimensionless drift `v * τ` and rise strictly
   with age `0 ≤ τ₁ < τ₂`;
2. At any positive age `τ > 0`, informal workarounds strictly beat rigid enforcement of
   the frozen code while remaining strictly below an aligned ruling `W₀`. -/
theorem removing_override_raises_informal_workarounds {W₀ κ cWork θ₀ v τ₁ τ₂ : ℝ}
    (hκ : 0 < κ) (hcW : 0 < cWork) (hv : 0 < v) (hτ1 : 0 ≤ τ₁) (h12 : τ₁ < τ₂) :
    informalWorkaroundShare κ cWork v τ₁ < informalWorkaroundShare κ cWork v τ₂ ∧
      frozenRulingFit W₀ κ θ₀ v τ₂ < informalWorkaroundFit W₀ κ cWork v τ₂ ∧
      informalWorkaroundFit W₀ κ cWork v τ₂ < W₀ := by
  have hpred := prediction_corruption_scales_with_dimensionless_age_and_resets hκ hcW
  have hshare : informalWorkaroundShare κ cWork v τ₁ < informalWorkaroundShare κ cWork v τ₂ :=
    hpred.2.1 v τ₁ τ₂ hv hτ1 h12
  have hτ2_pos : 0 < τ₂ := lt_of_le_of_lt hτ1 h12
  have hδ : v * τ₂ ≠ 0 := mul_ne_zero hv.ne' hτ2_pos.ne'
  have hgrease := corruption_raises_welfare_in_grease_regime (W₀ := W₀) (θ₀ := θ₀) hκ hcW hδ
  exact ⟨hshare, hgrease.2.1, hgrease.2.2⟩

/-- **Keeping formal interpretive override open beats a frozen ruling set and lowers
informal workarounds:**
Directly reuses `RuleLifecycle.politics_beats_strict_enforcement_and_lowers_corruption`.
1. For every age `τ > 1 / p`, active override keeps drift shortfall strictly below the
   frozen shortfall and informal workaround share strictly below the frozen code's share.
2. There exists a finite age `τ₀ > 0` beyond which active override strictly beats the
   frozen ruling set forever (`frozenRulingFit < openOverrideFit`). -/
theorem active_override_beats_frozen_rulings {W₀ κ θ₀ v p cIjt : ℝ}
    (hκ : 0 < κ) (hv : 0 < v) (hp : 0 < p) :
    (∀ τ : ℝ, 1 / p < τ →
      ruleWelfareGap κ (politicalLag v p) < frozenRulingShortfall κ v τ ∧
      ∀ cWork : ℝ, 0 < cWork →
        corruptionShare κ cWork (politicalLag v p) < informalWorkaroundShare κ cWork v τ) ∧
    (∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, τ₀ ≤ τ →
      frozenRulingFit W₀ κ θ₀ v τ < openOverrideFit W₀ κ v p cIjt) :=
  politics_beats_strict_enforcement_and_lowers_corruption hκ hv hp

/-- **Active interpretive override dominates BOTH frozen enforcement and informal workarounds**
whenever bounded lag loss plus scholarly deliberation cost lies below `greaseLoss`.
Reuses `RuleLifecycle.politics_dominates_both_strict_and_corrupt`. -/
theorem active_override_dominates_workarounds {W₀ κ cWork θ₀ v p cIjt τ : ℝ}
    (hκ : 0 < κ) (hcW : 0 < cWork) (hv : 0 < v) (hτ : 0 < τ)
    (hcheap : ruleWelfareGap κ (politicalLag v p) + cIjt < greaseLoss κ cWork (v * τ)) :
    frozenRulingFit W₀ κ θ₀ v τ < informalWorkaroundFit W₀ κ cWork v τ ∧
      informalWorkaroundFit W₀ κ cWork v τ < openOverrideFit W₀ κ v p cIjt :=
  politics_dominates_both_strict_and_corrupt hκ hcW (mul_ne_zero hv.ne' hτ.ne') hcheap

/-- **Re-deriving / resetting rulings restores aligned fit and eliminates workarounds:**
Reuses `RuleLifecycle.reset_eliminates_gap_and_corruption`. -/
theorem reform_reset_restores_fit {W₀ κ cWork θ₀ v τ : ℝ}
    (hW₀ : 0 < W₀) (hκ : 0 < κ) (hcW : 0 < cWork) (hv : 0 < v) (hτ : 0 < τ) :
    frozenRulingFit W₀ κ θ₀ v 0 = W₀ ∧
      frozenRulingShortfall κ v 0 = 0 ∧
      informalWorkaroundShare κ cWork v 0 = 0 ∧
      informalWorkaroundShare κ cWork v 0 < informalWorkaroundShare κ cWork v τ := by
  have h0 := (rule_good_at_introduction (κ := κ) (θ₀ := θ₀) (v := v) hW₀).1
  have hres := reset_eliminates_gap_and_corruption hκ hcW (mul_ne_zero hv.ne' hτ.ne')
  have hgap0 : frozenRulingShortfall κ v 0 = 0 := by
    unfold frozenRulingShortfall ruleWelfareGap
    ring
  have hshare0 : informalWorkaroundShare κ cWork v 0 = 0 := by
    unfold informalWorkaroundShare corruptionAtAge
    rw [mul_zero]
    exact hres.2.1
  have hsharelt : informalWorkaroundShare κ cWork v 0 < informalWorkaroundShare κ cWork v τ := by
    unfold informalWorkaroundShare corruptionAtAge
    rw [mul_zero]
    exact hres.2.2
  exact ⟨h0, hgap0, hshare0, hsharelt⟩

end OverrideLifecycle

end

end Unification.Anthro.Religion.RulingsAndDrift
