/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.PoliticalEconomy.Tiers

/-!
# Module 7: Authority Gradient and the Learner

An individual learner updates its estimate from `m ≥ 1` definitional cuts
`y : Fin m → ℝ` of the same underlying data, where cut `0` is the authority cut and
`g ≥ 0` is the authority gradient (extra weight placed on cut `0`).

## Main results

1. **Exact simplex weights (`cutWeight_nonneg`, `cutWeight_sum_one`):**
   Weight `(1 + g) / (m + g)` on cut `0` and `1 / (m + g)` on each alternative cut
   `j ≠ 0` are nonnegative and sum to `1`.
2. **Exact convex decomposition (`authorityTarget_eq_convex_combo`,
   `authorityTarget_sub_balancedMean`, `authorityTarget_sub_authorityCut`):**
   The weighted target equals `(m / (m + g)) * balancedMean y + (g / (m + g)) * y 0`,
   shifting away from the multi-cut mean by `(g / (m + g)) * (y 0 - balancedMean y)`.
3. **Attractor dynamics (`learnerIter_sub_target`, `learnerIter_abs_sub_target`):**
   Iterative weighted updating `x_{t+1} = (1 - α) * x_t + α * target` (`0 < α ≤ 1`)
   contracts geometrically at rate `(1 - α)^t` onto `authorityTarget y g`.
4. **Steep gradient traps the learner in the authority cut
   (`steep_gradient_traps_near_authority_cut`, `bias_error_strictMono_gradient`):**
   As `g` grows, the attractor moves arbitrarily close to the single cut `y 0` and the
   structural error `|authorityTarget y g - balancedMean y|` rises strictly with `g`.
5. **Shallow gradient sees the cut as one projection (`shallow_gradient_recovers_structure`):**
   At `g = 0`, `authorityTarget y 0 = balancedMean y` recovers the balanced multi-cut
   structure exactly.
6. **Certainty on inferences, not definitions (`singleCutMSE_bounded_below_by_bias`,
   `balancedCutMSE_lt_singleCutMSE`, `certainty_on_inferences_recovers_structure`):**
   Repeating `n` inferences inside a fixed biased cut (`δ ≠ 0`) cannot reduce mean
   squared error below `δ^2 > 0`, whereas placing certainty on inferences (`n` large)
   while keeping a shallow gradient across balanced definitional cuts drives MSE below
   any `ε > 0`.
-/

namespace Unification.Anthro.PoliticalEconomy.AuthorityGradient

noncomputable section

open Finset BigOperators

section WeightedCuts

/-- Authority-gradient weight on definitional cut `j : Fin m` for `m ≥ 1` cuts and
authority gradient `g ≥ 0`: cut `0` receives `(1 + g) / (m + g)`, every other cut
receives `1 / (m + g)`. -/
def cutWeight (m : ℕ) (g : ℝ) (j : Fin m) : ℝ :=
  if j.val = 0 then (1 + g) / ((m : ℝ) + g) else 1 / ((m : ℝ) + g)

/-- Unweighted (shallow-gradient) average across all `m` definitional cuts. -/
def balancedMean {m : ℕ} (y : Fin m → ℝ) : ℝ :=
  (∑ j : Fin m, y j) / (m : ℝ)

/-- Authority-gradient weighted target estimate across `m` definitional cuts. -/
def authorityTarget {m : ℕ} (y : Fin m → ℝ) (g : ℝ) : ℝ :=
  ∑ j : Fin m, cutWeight m g j * y j

/-- Each cut weight is nonnegative when `m ≥ 1` and `g ≥ 0`. -/
theorem cutWeight_nonneg {m : ℕ} (hm : 0 < m) {g : ℝ} (hg : 0 ≤ g) (j : Fin m) :
    0 ≤ cutWeight m g j := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : 0 < (m : ℝ) + g := by linarith
  unfold cutWeight
  split_ifs
  · exact div_nonneg (by linarith) hden.le
  · exact div_nonneg zero_le_one hden.le

/-- The `m` authority-gradient weights sum to `1` for any `m ≥ 1` and `g ≥ 0`. -/
theorem cutWeight_sum_one {m : ℕ} (hm : 0 < m) {g : ℝ} (hg : 0 ≤ g) :
    ∑ j : Fin m, cutWeight m g j = 1 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : (m : ℝ) + g ≠ 0 := by linarith
  have hsplit : ∑ j : Fin m, cutWeight m g j =
      (∑ j : Fin m, (1 : ℝ) / ((m : ℝ) + g)) +
        ∑ j : Fin m, (if j.val = 0 then g / ((m : ℝ) + g) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cutWeight
    split_ifs <;> ring
  rw [hsplit]
  have hconst : ∑ _j : Fin m, (1 : ℝ) / ((m : ℝ) + g) = (m : ℝ) / ((m : ℝ) + g) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hzero : ∑ j : Fin m, (if j.val = 0 then g / ((m : ℝ) + g) else 0) =
      g / ((m : ℝ) + g) := by
    have heq : ∀ j : Fin m, (if j.val = 0 then g / ((m : ℝ) + g) else 0) =
        (if j = ⟨0, hm⟩ then g / ((m : ℝ) + g) else 0) := fun j => by
      by_cases hj : j = ⟨0, hm⟩
      · subst hj; simp
      · have hval : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [hj, hval]
    simp_rw [heq]
    simp
  rw [hconst, hzero]
  field_simp [hden]

/-- **Exact convex-combination decomposition of `authorityTarget`:**
`authorityTarget y g = (m / (m + g)) * balancedMean y + (g / (m + g)) * y 0`. -/
theorem authorityTarget_eq_convex_combo {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {g : ℝ} (hg : 0 ≤ g) :
    authorityTarget y g =
      ((m : ℝ) / ((m : ℝ) + g)) * balancedMean y +
        (g / ((m : ℝ) + g)) * y ⟨0, hm⟩ := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : (m : ℝ) + g ≠ 0 := by linarith
  unfold authorityTarget balancedMean
  have hsplit : ∑ j : Fin m, cutWeight m g j * y j =
      (∑ j : Fin m, (1 / ((m : ℝ) + g)) * y j) +
        ∑ j : Fin m, (if j = ⟨0, hm⟩ then (g / ((m : ℝ) + g)) * y j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cutWeight
    by_cases hj : j = ⟨0, hm⟩
    · subst hj; simp; ring
    · have hval : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [hj, hval]
  rw [hsplit, ← Finset.mul_sum, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  field_simp [hmR.ne', hden]

/-- Exact deviation of the learner's attractor from the balanced multi-cut mean:
`authorityTarget y g - balancedMean y = (g / (m + g)) * (y 0 - balancedMean y)`. -/
theorem authorityTarget_sub_balancedMean {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {g : ℝ} (hg : 0 ≤ g) :
    authorityTarget y g - balancedMean y =
      (g / ((m : ℝ) + g)) * (y ⟨0, hm⟩ - balancedMean y) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : (m : ℝ) + g ≠ 0 := by linarith
  rw [authorityTarget_eq_convex_combo hm y hg]
  field_simp [hden]
  ring

/-- Exact distance from the single authority cut `y 0`:
`authorityTarget y g - y 0 = (m / (m + g)) * (balancedMean y - y 0)`. -/
theorem authorityTarget_sub_authorityCut {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {g : ℝ} (hg : 0 ≤ g) :
    authorityTarget y g - y ⟨0, hm⟩ =
      ((m : ℝ) / ((m : ℝ) + g)) * (balancedMean y - y ⟨0, hm⟩) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : (m : ℝ) + g ≠ 0 := by linarith
  rw [authorityTarget_eq_convex_combo hm y hg]
  field_simp [hden]
  ring

/-- **Shallow gradient recovers the balanced multi-cut structure exactly (`g = 0`).** -/
theorem shallow_gradient_recovers_structure {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ) :
    authorityTarget y 0 = balancedMean y := by
  have h := authorityTarget_sub_balancedMean hm y le_rfl
  simp only [zero_div, zero_mul] at h
  linarith

/-- **Steep gradient traps the attractor arbitrarily close to the authority cut `y 0`:**
For any `ε > 0`, any gradient `g > m * |balancedMean y - y 0| / ε` (and `g ≥ 0`) places
the learner's attractor strictly within `ε` of `y 0`. -/
theorem steep_gradient_traps_near_authority_cut {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 < ε)
    (hsteep : (m : ℝ) * |balancedMean y - y ⟨0, hm⟩| / ε < g) :
    |authorityTarget y g - y ⟨0, hm⟩| < ε := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hden : 0 < (m : ℝ) + g := by linarith
  rw [authorityTarget_sub_authorityCut hm y hg, abs_mul,
    abs_of_pos (div_pos hmR hden), div_mul_eq_mul_div, div_lt_iff₀ hden]
  have h1 : (m : ℝ) * |balancedMean y - y ⟨0, hm⟩| < g * ε :=
    (div_lt_iff₀ hε).mp hsteep
  have h2 : 0 < (m : ℝ) * ε := mul_pos hmR hε
  linarith

/-- Whenever the authority cut differs from the balanced mean (`y 0 ≠ balancedMean y`),
the structural estimation error `|authorityTarget y g - balancedMean y|` is strictly
increasing in the authority gradient `g ≥ 0`. -/
theorem bias_error_strictMono_gradient {m : ℕ} (hm : 0 < m) (y : Fin m → ℝ)
    {g₁ g₂ : ℝ} (hg₁ : 0 ≤ g₁) (hg : g₁ < g₂)
    (hbias : y ⟨0, hm⟩ ≠ balancedMean y) :
    |authorityTarget y g₁ - balancedMean y| < |authorityTarget y g₂ - balancedMean y| := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hg₂ : 0 ≤ g₂ := le_trans hg₁ hg.le
  have hd₁ : 0 < (m : ℝ) + g₁ := by linarith
  have hd₂ : 0 < (m : ℝ) + g₂ := by linarith
  rw [authorityTarget_sub_balancedMean hm y hg₁, authorityTarget_sub_balancedMean hm y hg₂,
    abs_mul, abs_mul, abs_of_nonneg (div_nonneg hg₁ hd₁.le),
    abs_of_nonneg (div_nonneg hg₂ hd₂.le)]
  have hpos : 0 < |y ⟨0, hm⟩ - balancedMean y| := abs_pos.mpr (sub_ne_zero.mpr hbias)
  have hfrac : g₁ / ((m : ℝ) + g₁) < g₂ / ((m : ℝ) + g₂) := by
    rw [div_lt_div_iff₀ hd₁ hd₂]
    nlinarith
  exact mul_lt_mul_of_pos_right hfrac hpos

end WeightedCuts

section LearnerLoop

/-- One weighted learning update step toward `target` with step size `α`. -/
def learnerStep (α target x : ℝ) : ℝ :=
  (1 - α) * x + α * target

/-- State of the learner after `t` update iterations starting from `x₀`. -/
def learnerIter (α target x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 => learnerStep α target (learnerIter α target x₀ t)

/-- **Exact geometric contraction onto the authority-gradient attractor:**
After `t` steps, `x_t - target = (1 - α)^t * (x₀ - target)`. -/
theorem learnerIter_sub_target (α target x₀ : ℝ) (t : ℕ) :
    learnerIter α target x₀ t - target = (1 - α) ^ t * (x₀ - target) := by
  induction t with
  | zero => simp [learnerIter]
  | succ t ih =>
    unfold learnerIter learnerStep
    calc
      (1 - α) * learnerIter α target x₀ t + α * target - target
          = (1 - α) * (learnerIter α target x₀ t - target) := by ring
      _ = (1 - α) * ((1 - α) ^ t * (x₀ - target)) := by rw [ih]
      _ = (1 - α) ^ (t + 1) * (x₀ - target) := by rw [pow_succ']; ring

/-- For `0 ≤ α ≤ 1`, distance to `target` shrinks monotonically as `(1 - α)^t * |x₀ - target|`. -/
theorem learnerIter_abs_sub_target {α : ℝ} (hα1 : α ≤ 1) (target x₀ : ℝ) (t : ℕ) :
    |learnerIter α target x₀ t - target| = (1 - α) ^ t * |x₀ - target| := by
  rw [learnerIter_sub_target, abs_mul, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hα1) t)]

end LearnerLoop

section InferenceVsDefinition

/-- Mean squared error of repeating `n` inferences inside a single fixed definitional cut
carrying definitional bias `δ` and within-cut sampling variance `sampleVar`:
`δ^2 + sampleVar / n`. -/
def singleCutMSE (δ sampleVar : ℝ) (n : ℕ) : ℝ :=
  δ ^ 2 + sampleVar / (n : ℝ)

/-- Mean squared error of repeating `n` inferences across `m` balanced definitional cuts
whose cut-specific biases average to zero (shallow gradient `g = 0`):
`sampleVar / (m * n)`. -/
def balancedCutMSE (sampleVar : ℝ) (m n : ℕ) : ℝ :=
  sampleVar / ((m : ℝ) * (n : ℝ))

/-- **Certainty on inferences inside a fixed biased definition cannot remove bias:**
For every sample size `n ≥ 1` and `sampleVar ≥ 0`, `singleCutMSE δ sampleVar n ≥ δ^2`. -/
theorem singleCutMSE_bounded_below_by_bias {δ sampleVar : ℝ} {n : ℕ}
    (hvar : 0 ≤ sampleVar) (hn : 0 < n) :
    δ ^ 2 ≤ singleCutMSE δ sampleVar n := by
  unfold singleCutMSE
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : 0 ≤ sampleVar / (n : ℝ) := div_nonneg hvar hnR.le
  linarith

/-- Whenever the fixed cut has nonzero definitional bias `δ ≠ 0`, balancing across
`m ≥ 1` cuts strictly beats staying inside the single cut for every sample size `n ≥ 1`. -/
theorem balancedCutMSE_lt_singleCutMSE {δ sampleVar : ℝ} {m n : ℕ}
    (hδ : δ ≠ 0) (hvar : 0 ≤ sampleVar) (hm : 0 < m) (hn : 0 < n) :
    balancedCutMSE sampleVar m n < singleCutMSE δ sampleVar n := by
  have hmR : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmn : (n : ℝ) ≤ (m : ℝ) * (n : ℝ) := by nlinarith
  have hle : sampleVar / ((m : ℝ) * (n : ℝ)) ≤ sampleVar / (n : ℝ) :=
    div_le_div_of_nonneg_left hvar hnR hmn
  have hδpos : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  unfold balancedCutMSE singleCutMSE
  linarith

/-- **Certainty on inferences, not definitions, recovers the structure:**
For any tolerance `ε > 0`, within-cut variance `sampleVar ≥ 0`, and `m ≥ 1` balanced cuts,
there exists a finite sample count `N` such that for every `n ≥ N`,
`balancedCutMSE sampleVar m n < ε`. -/
theorem certainty_on_inferences_recovers_structure {sampleVar ε : ℝ} {m : ℕ}
    (hε : 0 < ε) (hm : 0 < m) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → balancedCutMSE sampleVar m n < ε := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨K, hK⟩ := exists_nat_gt (sampleVar / ((m : ℝ) * ε))
  refine ⟨max K 1, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1), fun n hn => ?_⟩
  have hnK : (K : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left K 1) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right K 1)) hn)
  have hgt : sampleVar / ((m : ℝ) * ε) < (n : ℝ) := lt_of_lt_of_le hK hnK
  have hmul : sampleVar < (n : ℝ) * ((m : ℝ) * ε) := (div_lt_iff₀ (mul_pos hmR hε)).mp hgt
  unfold balancedCutMSE
  rw [div_lt_iff₀ (mul_pos hmR hn_pos)]
  linarith

end InferenceVsDefinition

end

end Unification.Anthro.PoliticalEconomy.AuthorityGradient
