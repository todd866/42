/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Selectorate.Loyalty
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Selectorate theory: survival in office

B. Bueno de Mesquita, A. Smith, R. M. Siverson and J. D. Morrow (2003), *The Logic of Political
Survival*, MIT Press, doi 10.7551/mitpress/4292.001.0001; B. Bueno de Mesquita, J. D. Morrow,
R. M. Siverson and A. Smith (2002), "Political institutions, policy choice and the survival of
leaders", *British Journal of Political Science* 32(4):559–590, doi 10.1017/S0007123402000236.
The challenger model below is a stylised one, not the book's.

## Challenger model (NAMED PREMISES)

* **Challenger's promise.** Each period a challenger promises out of the full potential revenue
  `R`, as in `Loyalty.min_loyalty_cost`; the incumbent keeps her coalition iff she can pay the
  least loyalty cost `loyaltyCost p W S R`.
* **Revenue shock.** The incumbent's realised revenue in a period is `ρ·R`, with `ρ` uniform on
  `[0, 1]` (Lebesgue measure on `[0, 1]`). Revenue fluctuates; the challenger's promise does not.
* **Independent periods.** Shocks are independent across periods, so tenure (periods in office,
  counting the period of removal) is geometric: `P(T = n + 1) = qⁿ·(1 - q)` with `q` the
  one-period survival probability. `expectedTenure q` is defined as the mean of that law.

## Results

* `survivalProb_eq`: the survival probability, the Lebesgue measure of the set of shocks `ρ` with
  `loyaltyCost ≤ ρ·R`, equals `1 - min p W / min S p` (for `R > 0`, `0 < W ≤ S`). It is the slack
  per unit of revenue.
* `expectedTenure_eq`: the mean of the geometric tenure law is `1/(1 - q)`.
* `survival_private_regime`: when `W ≤ S ≤ p` the survival probability is `1 - W/S` and expected
  tenure is exactly `S/W` periods.
* `small_ratio_survives_longer`: two leaders with the **same revenue** `R` and price `p`, both in
  the private-goods regime: the smaller `W/S` survives a period with strictly higher probability
  and has strictly longer expected tenure.
* `survival_anti_W`, `survival_mono_S`: in any regime, survival weakly falls with `W` and weakly
  rises with `S`.
* `large_coalition_no_survival`: boundary. If `p ≤ W ≤ S`, the loyalty cost is all of `R`, the
  survival probability is `0` and expected tenure is one period.

The reading "bad policy is good politics" (leaders who supply few public goods last longer
*because* their policy is bad for most people) is a THESIS: the model proves only the
comparison of survival across `W/S`, together with `Core` (small `W` makes private goods the
efficient currency).
-/

namespace Unification.Anthro.Selectorate.Survival

open MeasureTheory Unification.Anthro.Selectorate.Loyalty

noncomputable section

/-- Loyalty cost per unit of revenue, `min p W / min S p`. -/
def costShare (p W S : ℝ) : ℝ := loyaltyCost p W S 1

theorem loyaltyCost_eq_mul (p W S R : ℝ) : loyaltyCost p W S R = R * costShare p W S := by
  unfold costShare loyaltyCost; ring

/-- Shocks `ρ ∈ [0, 1]` under which realised revenue `ρ·R` covers the least loyalty cost. -/
def survivalEvent (p W S R : ℝ) : Set ℝ :=
  {ρ | ρ ∈ Set.Icc (0 : ℝ) 1 ∧ loyaltyCost p W S R ≤ ρ * R}

/-- One-period survival probability: Lebesgue measure of the survival event. -/
def survivalProb (p W S R : ℝ) : ℝ := (volume (survivalEvent p W S R)).toReal

/-- Expected tenure under the geometric law `P(T = n + 1) = qⁿ·(1 - q)`. -/
def expectedTenure (q : ℝ) : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * (q ^ n * (1 - q))

theorem costShare_bounds {p W S : ℝ} (hp : 0 < p) (hW : 0 < W) (hWS : W ≤ S) :
    0 ≤ costShare p W S ∧ costShare p W S ≤ 1 := by
  obtain ⟨h0, h1⟩ := slack_bounds hp hW hWS zero_le_one
  unfold slack at h0 h1
  unfold costShare
  constructor <;> linarith

theorem survivalEvent_eq {p W S R : ℝ} (hp : 0 < p) (hW : 0 < W) (hWS : W ≤ S) (hR : 0 < R) :
    survivalEvent p W S R = Set.Icc (costShare p W S) 1 := by
  obtain ⟨h0, -⟩ := costShare_bounds hp hW hWS
  ext ρ
  simp only [survivalEvent, Set.mem_Icc, Set.mem_ofPred_eq, loyaltyCost_eq_mul]
  constructor
  · rintro ⟨⟨-, h1⟩, h⟩
    exact ⟨by nlinarith, h1⟩
  · rintro ⟨hc, h1⟩
    exact ⟨⟨h0.trans hc, h1⟩, by nlinarith⟩

/-- **Survival probability.** For `p > 0`, `0 < W ≤ S`, `R > 0`, the probability that the
realised revenue covers the least loyalty cost is `1 - min p W / min S p`; equivalently, slack per
unit of revenue. -/
theorem survivalProb_eq {p W S R : ℝ} (hp : 0 < p) (hW : 0 < W) (hWS : W ≤ S) (hR : 0 < R) :
    survivalProb p W S R = 1 - costShare p W S ∧ survivalProb p W S R = slack p W S 1 := by
  obtain ⟨-, h1⟩ := costShare_bounds hp hW hWS
  have e : survivalProb p W S R = 1 - costShare p W S := by
    unfold survivalProb
    rw [survivalEvent_eq hp hW hWS hR, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  exact ⟨e, by rw [e]; rfl⟩

/-- **Mean of the geometric tenure law.** For `0 ≤ q < 1`, `expectedTenure q = 1/(1 - q)`. -/
theorem expectedTenure_eq {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    expectedTenure q = 1 / (1 - q) := by
  have hn : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * q ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have hs2 : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one h0 h1
  have e : (fun n : ℕ => ((n : ℝ) + 1) * (q ^ n * (1 - q))) =
      fun n : ℕ => ((n : ℝ) * q ^ n + q ^ n) * (1 - q) := by
    funext n; ring
  unfold expectedTenure
  rw [e, tsum_mul_right, hs1.tsum_add hs2, tsum_coe_mul_geometric_of_norm_lt_one hn,
    tsum_geometric_of_lt_one h0 h1]
  have : (1 - q) ≠ 0 := by linarith
  field_simp
  ring

/-- **Private-goods regime.** For `R > 0` and `0 < W ≤ S ≤ p`: survival probability `1 - W/S` and
expected tenure `S/W` periods. -/
theorem survival_private_regime {p W S R : ℝ} (hR : 0 < R) (hW : 0 < W) (hWS : W ≤ S)
    (hSp : S ≤ p) :
    survivalProb p W S R = 1 - W / S ∧ expectedTenure (survivalProb p W S R) = S / W := by
  have hp : 0 < p := hW.trans_le (hWS.trans hSp)
  have hS : 0 < S := hW.trans_le hWS
  have hc : costShare p W S = W / S := by
    unfold costShare; rw [(slack_private_regime hWS hSp).1]; ring
  have hq : survivalProb p W S R = 1 - W / S := by
    rw [(survivalProb_eq hp hW hWS hR).1, hc]
  refine ⟨hq, ?_⟩
  have hr0 : 0 < W / S := div_pos hW hS
  have hr1 : W / S ≤ 1 := (div_le_one hS).2 hWS
  rw [hq, expectedTenure_eq (by linarith) (by linarith), sub_sub_cancel, one_div_div]

/-- **Small `W/S` survives longer (same revenue).** Two leaders with the same revenue `R > 0` and
the same public-good price `p`, each with `0 < W ≤ S ≤ p`: if `W₁/S₁ < W₂/S₂`, leader 1 survives
a period with strictly higher probability and has strictly longer expected tenure. -/
theorem small_ratio_survives_longer {p R W₁ S₁ W₂ S₂ : ℝ} (hR : 0 < R)
    (hW₁ : 0 < W₁) (h₁ : W₁ ≤ S₁) (hp₁ : S₁ ≤ p) (hW₂ : 0 < W₂) (h₂ : W₂ ≤ S₂) (hp₂ : S₂ ≤ p)
    (hr : W₁ / S₁ < W₂ / S₂) :
    survivalProb p W₂ S₂ R < survivalProb p W₁ S₁ R ∧
      expectedTenure (survivalProb p W₂ S₂ R) < expectedTenure (survivalProb p W₁ S₁ R) := by
  obtain ⟨q₁, t₁⟩ := survival_private_regime hR hW₁ h₁ hp₁
  obtain ⟨q₂, t₂⟩ := survival_private_regime hR hW₂ h₂ hp₂
  refine ⟨by rw [q₁, q₂]; linarith, ?_⟩
  rw [t₁, t₂]
  have hS₁ : 0 < S₁ := hW₁.trans_le h₁
  have hS₂ : 0 < S₂ := hW₂.trans_le h₂
  have e₁ : S₁ / W₁ = 1 / (W₁ / S₁) := by field_simp
  have e₂ : S₂ / W₂ = 1 / (W₂ / S₂) := by field_simp
  rw [e₁, e₂]
  exact one_div_lt_one_div_of_lt (div_pos hW₁ hS₁) hr

/-- **Survival weakly falls with coalition size** (any regime, same `R > 0`, `0 < W₁ ≤ W₂ ≤ S`). -/
theorem survival_anti_W {p S R W₁ W₂ : ℝ} (hp : 0 < p) (hR : 0 < R) (hW₁ : 0 < W₁)
    (h : W₁ ≤ W₂) (hW₂S : W₂ ≤ S) : survivalProb p W₂ S R ≤ survivalProb p W₁ S R := by
  have hS : 0 < S := hW₁.trans_le (h.trans hW₂S)
  rw [(survivalProb_eq hp (hW₁.trans_le h) hW₂S hR).2,
    (survivalProb_eq hp hW₁ (h.trans hW₂S) hR).2]
  exact slack_anti_W hp hS zero_le_one h

/-- **Survival weakly rises with selectorate size** (any regime, same `R > 0`, `0 < W ≤ S₁ ≤ S₂`). -/
theorem survival_mono_S {p W R S₁ S₂ : ℝ} (hp : 0 < p) (hR : 0 < R) (hW : 0 < W)
    (hWS : W ≤ S₁) (h : S₁ ≤ S₂) : survivalProb p W S₁ R ≤ survivalProb p W S₂ R := by
  rw [(survivalProb_eq hp hW hWS hR).2, (survivalProb_eq hp hW (hWS.trans h) hR).2]
  exact slack_mono_S hp hW (hW.trans_le hWS) zero_le_one h

/-- **Boundary: a coalition at least as large as the public-good price.** If `0 < p ≤ W ≤ S` and
`R > 0`, the loyalty cost is all of `R`: survival probability `0`, expected tenure one period. -/
theorem large_coalition_no_survival {p W S R : ℝ} (hp : 0 < p) (hpW : p ≤ W) (hWS : W ≤ S)
    (hR : 0 < R) :
    loyaltyCost p W S R = R ∧ survivalProb p W S R = 0 ∧
      expectedTenure (survivalProb p W S R) = 1 := by
  have hW : 0 < W := hp.trans_le hpW
  have hl : loyaltyCost p W S R = R := by
    unfold loyaltyCost
    rw [min_eq_left hpW, min_eq_right (hpW.trans hWS)]
    field_simp
  have hc : costShare p W S = 1 := by
    unfold costShare loyaltyCost
    rw [min_eq_left hpW, min_eq_right (hpW.trans hWS)]
    field_simp
  have hq : survivalProb p W S R = 0 := by
    rw [(survivalProb_eq hp hW hWS hR).1, hc]; ring
  refine ⟨hl, hq, ?_⟩
  rw [hq, expectedTenure_eq le_rfl zero_lt_one]
  norm_num

end

end Unification.Anthro.Selectorate.Survival


open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
