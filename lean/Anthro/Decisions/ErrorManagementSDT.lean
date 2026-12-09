/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Probability.Distributions.Gaussian.Real
import Unification.Anthro.ErrorManagement

/-!
# Error management in equal-variance Gaussian signal detection

Upstream `Unification.Anthro.ErrorManagement` proves, for asymmetric error costs
(M. G. Haselton, D. M. Buss (2000), *Error management theory: A new perspective on biases
in cross-sex mind reading*, JPSP **78**(1), 81–91):

* `emt_act_optimal_iff`: acting minimises expected cost iff the posterior is at least
  `cFP / (cFP + cFN)`;
* `emtThreshold_eq_half_iff`: that threshold is `1 / 2` iff `cFP = cFN`;
* `emt_likelihood_ratio_threshold`: equivalently the likelihood ratio is at least
  `(cFP / cFN) · ((1 - π) / π)`, the cost ratio times the prior odds of absence;
* `accuracy_misclassifies_emt_optimum`: when some cue mass lies between the two
  thresholds, the cost-optimal rule has a strictly higher error rate than the
  accuracy rule.

This module puts that threshold on the observation axis of the standard
equal-variance Gaussian signal-detection model (D. M. Green, J. A. Swets (1966),
*Signal Detection Theory and Psychophysics*, Wiley [verify edition]): the observation
`x` has density `gaussianPDFReal μ₀ v` when the state is absent and
`gaussianPDFReal μ₁ v` when present, `μ₀ < μ₁`, `v > 0`.

## Main results

* `gaussian_likelihood_ratio` (PROVED): the likelihood ratio is
  `exp ((μ₁ - μ₀) (x - (μ₀ + μ₁) / 2) / v)`.
* `sdt_optimal_criterion` (BRIDGE: Haselton & Buss 2000 on the Green & Swets axis): the
  posterior of presence is at least `emtThreshold cFP cFN` iff
  `x ≥ (μ₀ + μ₁) / 2 + v · log ((cFP / cFN) · ((1 - π) / π)) / (μ₁ - μ₀)`. With the
  imported `emt_act_optimal_iff`, acting then has expected cost at most not acting.
* `criterionShift` (DEFINITION): the optimal criterion minus the midpoint
  `(μ₀ + μ₁) / 2`. In the equal-variance model this offset is what the standard bias
  index `c` measures (in units of the standard deviation when `v = 1`) [verify against
  N. A. Macmillan, C. D. Creelman, *Detection Theory: A User's Guide*].
* `criterionShift_eq_zero_iff`, `criterionShift_neg_iff` (PROVED): the optimal
  criterion is unshifted iff `cFP (1 - π) = cFN π`, and `criterionShift < 0` iff
  `cFP (1 - π) < cFN π`.
* `equal_prior_biased_iff_costs_differ` (PROVED): with equal priors, the expected-cost
  optimal judge has a nonzero criterion shift iff `cFP ≠ cFN`, and the shift is
  negative iff `cFP < cFN`.
-/

namespace Unification.Anthro.Decisions.ErrorManagementSDT

open Real ProbabilityTheory Unification.Anthro.ErrorManagement
open scoped NNReal

noncomputable section

/-- PROVED. Likelihood ratio of two equal-variance Gaussian densities. -/
theorem gaussian_likelihood_ratio (μ₀ μ₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal μ₁ v x / gaussianPDFReal μ₀ v x =
      exp ((μ₁ - μ₀) * (x - (μ₀ + μ₁) / 2) / v) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hc : (√(2 * π * v))⁻¹ ≠ 0 := by
    apply inv_ne_zero
    apply Real.sqrt_ne_zero'.mpr
    have : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm hv')
    positivity
  rw [gaussianPDFReal, gaussianPDFReal, mul_div_mul_left _ _ hc, ← Real.exp_sub]
  congr 1
  field_simp
  ring

/-- DEFINITION. Cost-weighted prior odds: the likelihood-ratio criterion
`(cFP / cFN) · ((1 - π) / π)`. -/
def lrCriterion (cFP cFN pi : ℝ) : ℝ := (cFP / cFN) * ((1 - pi) / pi)

/-- DEFINITION. Offset of the optimal observation criterion from the midpoint of the two
means. -/
def criterionShift (μ₀ μ₁ v cFP cFN pi : ℝ) : ℝ :=
  v * Real.log (lrCriterion cFP cFN pi) / (μ₁ - μ₀)

/-- BRIDGE (Haselton & Buss 2000; Green & Swets 1966). Equal-variance Gaussian signal
detection: the posterior of presence is at least the EMT threshold iff the observation is
at least the midpoint plus `criterionShift` (with `emt_act_optimal_iff`, acting then has
expected cost at most not acting). -/
theorem sdt_optimal_criterion {cFP cFN pi μ₀ μ₁ : ℝ} {v : ℝ≥0}
    (hFP : 0 < cFP) (hFN : 0 < cFN) (hpi0 : 0 < pi) (hpi1 : pi < 1)
    (hμ : μ₀ < μ₁) (hv : v ≠ 0) (x : ℝ) :
    emtThreshold cFP cFN ≤
        bayesPosterior pi (gaussianPDFReal μ₀ v x) (gaussianPDFReal μ₁ v x) ↔
      (μ₀ + μ₁) / 2 + criterionShift μ₀ μ₁ v cFP cFN pi ≤ x := by
  have hvpos : (0 : ℝ) < v := lt_of_le_of_ne v.2 (Ne.symm (by exact_mod_cast hv))
  rw [emt_likelihood_ratio_threshold hFP hFN hpi0 hpi1 (gaussianPDFReal_pos _ _ _ hv)
    (gaussianPDFReal_pos _ _ _ hv), gaussian_likelihood_ratio μ₀ μ₁ hv x]
  have hβ : 0 < lrCriterion cFP cFN pi :=
    mul_pos (div_pos hFP hFN) (div_pos (by linarith) hpi0)
  change lrCriterion cFP cFN pi ≤ _ ↔ _
  rw [← Real.log_le_iff_le_exp hβ, le_div_iff₀ hvpos]
  unfold criterionShift
  have hd : 0 < μ₁ - μ₀ := by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ hd]
  constructor <;> intro h <;> linarith

lemma lrCriterion_pos {cFP cFN pi : ℝ} (hFP : 0 < cFP) (hFN : 0 < cFN) (hpi0 : 0 < pi)
    (hpi1 : pi < 1) : 0 < lrCriterion cFP cFN pi :=
  mul_pos (div_pos hFP hFN) (div_pos (by linarith) hpi0)

lemma lrCriterion_lt_one_iff {cFP cFN pi : ℝ} (hFN : 0 < cFN) (hpi0 : 0 < pi) :
    lrCriterion cFP cFN pi < 1 ↔ cFP * (1 - pi) < cFN * pi := by
  unfold lrCriterion
  rw [div_mul_div_comm, div_lt_one (mul_pos hFN hpi0)]

lemma lrCriterion_eq_one_iff {cFP cFN pi : ℝ} (hFN : 0 < cFN) (hpi0 : 0 < pi) :
    lrCriterion cFP cFN pi = 1 ↔ cFP * (1 - pi) = cFN * pi := by
  unfold lrCriterion
  rw [div_mul_div_comm, div_eq_one_iff_eq (mul_pos hFN hpi0).ne']

/-- PROVED. The optimal criterion sits at the midpoint iff `cFP (1 - π) = cFN π`. -/
theorem criterionShift_eq_zero_iff {cFP cFN pi μ₀ μ₁ v : ℝ}
    (hFP : 0 < cFP) (hFN : 0 < cFN) (hpi0 : 0 < pi) (hpi1 : pi < 1)
    (hμ : μ₀ < μ₁) (hv : 0 < v) :
    criterionShift μ₀ μ₁ v cFP cFN pi = 0 ↔ cFP * (1 - pi) = cFN * pi := by
  unfold criterionShift
  have hd : μ₁ - μ₀ ≠ 0 := by linarith
  have hβ := lrCriterion_pos hFP hFN hpi0 hpi1
  rw [div_eq_zero_iff, or_iff_left hd, mul_eq_zero, or_iff_right hv.ne',
    Real.log_eq_zero, ← lrCriterion_eq_one_iff hFN hpi0]
  constructor
  · rintro (h | h | h)
    · linarith
    · exact h
    · linarith
  · intro h; exact Or.inr (Or.inl h)

/-- PROVED. The criterion shift is negative iff `cFP (1 - π) < cFN π`. -/
theorem criterionShift_neg_iff {cFP cFN pi μ₀ μ₁ v : ℝ}
    (hFP : 0 < cFP) (hFN : 0 < cFN) (hpi0 : 0 < pi) (hpi1 : pi < 1)
    (hμ : μ₀ < μ₁) (hv : 0 < v) :
    criterionShift μ₀ μ₁ v cFP cFN pi < 0 ↔ cFP * (1 - pi) < cFN * pi := by
  unfold criterionShift
  have hd : 0 < μ₁ - μ₀ := by linarith
  have hβ := lrCriterion_pos hFP hFN hpi0 hpi1
  rw [div_neg_iff, ← lrCriterion_lt_one_iff hFN hpi0, ← Real.log_neg_iff hβ]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · linarith
    · exact lt_of_not_ge fun hl => absurd h (not_lt.mpr (mul_nonneg hv.le hl))
  · intro h
    exact Or.inr ⟨mul_neg_of_pos_of_neg hv h, hd⟩

/-- PROVED. Equal priors: the expected-cost-optimal judge shows a nonzero criterion shift
iff the two error costs differ, and the shift is negative iff `cFP < cFN`. -/
theorem equal_prior_biased_iff_costs_differ {cFP cFN μ₀ μ₁ v : ℝ}
    (hFP : 0 < cFP) (hFN : 0 < cFN) (hμ : μ₀ < μ₁) (hv : 0 < v) :
    (criterionShift μ₀ μ₁ v cFP cFN (1 / 2) ≠ 0 ↔ cFP ≠ cFN) ∧
      (criterionShift μ₀ μ₁ v cFP cFN (1 / 2) < 0 ↔ cFP < cFN) := by
  have h0 := criterionShift_eq_zero_iff hFP hFN (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hμ hv
  have h1 := criterionShift_neg_iff hFP hFN (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hμ hv
  refine ⟨?_, ?_⟩
  · rw [Ne, h0]
    constructor <;> intro h <;> intro h' <;> apply h <;> linarith
  · rw [h1]
    constructor <;> intro h <;> linarith

end

end Unification.Anthro.Decisions.ErrorManagementSDT
