/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The Kermack–McKendrick final size and the herd-immunity threshold

Kermack & McKendrick (1927, *A contribution to the mathematical theory of epidemics*,
Proceedings of the Royal Society of London A 115, 700–721 [verify]).

## Model

In the SIR model in a large closed population, with basic reproduction number `R₀` and an
epidemic started by a vanishingly small number of infectives, the fraction `z` eventually
infected satisfies the final-size relation

  `z = 1 - exp(-R₀ z)`.

The derivation from the SIR differential equations is classical and is not formalised here:
the relation is the stated model (NAMED PREMISE), and this module proves the properties of its
roots. With a fraction `p` immune, the effective reproduction number is `R₀ (1 - p)`.

## Main results (BRIDGE)

* `final_size_existsUnique`: for `R₀ > 1` there is exactly one positive root, and it lies in
  `(0, 1)` (`finalSize_mem`).
* `finalSize_strictMono`: the root rises strictly with `R₀`.
* `finalSize_gt_herd`: the root exceeds the herd-immunity threshold `1 - 1/R₀` (overshoot).
* `finalSize_tendsto_one`: the root tends to `1` as `R₀ → ∞`.
* `herd_immunity_iff`: an introduced infection cannot grow (`R₀ (1 - p) ≤ 1`) iff
  `p ≥ 1 - 1/R₀`.
-/

namespace Anthro.Epidemics.FinalSize

open Real Set Filter Topology

noncomputable section

/-- DEFINITION. `F R z = 1 - exp(-R z) - z`; its zeros are the roots of the final-size
relation. -/
def F (R z : ℝ) : ℝ := 1 - exp (-(R * z)) - z

/-- PROVED (helper). For `R > 0` there are no two positive roots. -/
lemma no_two_roots {R z₁ z₂ : ℝ} (hR : 0 < R) (h1 : 0 < z₁) (h12 : z₁ < z₂)
    (hf1 : F R z₁ = 0) (hf2 : F R z₂ = 0) : False := by
  have hz2 : 0 < z₂ := by linarith
  set a := z₁ / z₂
  have ha : 0 < a := div_pos h1 hz2
  have ha1 : a < 1 := (div_lt_one hz2).mpr h12
  have hx : -(R * z₂) ≠ 0 := by have := mul_pos hR hz2; linarith
  have key := strictConvexOn_exp.2 (mem_univ (-(R * z₂))) (mem_univ 0) hx ha
    (by linarith : 0 < 1 - a)
    (by ring : a + (1 - a) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at key
  have e : a * -(R * z₂) = -(R * z₁) := by
    simp only [a]; field_simp
  rw [e] at key
  unfold F at hf1 hf2
  have : a * z₂ = z₁ := by simp only [a]; field_simp
  nlinarith

/-- PROVED (helper). For `R > 1`, `F R z > 0` when `0 < z < (R - 1)/R`. -/
lemma pos_near_zero {R z : ℝ} (hR : 1 < R) (hz : 0 < z) (hz' : z < (R - 1) / R) : 0 < F R z := by
  have hR0 : 0 < R := by linarith
  have hRz : 0 < R * z := mul_pos hR0 hz
  have h1 := add_one_lt_exp hRz.ne'
  have hlt : exp (-(R * z)) < 1 / (1 + R * z) := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hz'' : R * z < R - 1 := by rwa [lt_div_iff₀ hR0, mul_comm] at hz'
  have : z < 1 - 1 / (1 + R * z) := by
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ (by linarith)]
    nlinarith
  unfold F; linarith

/-- PROVED (helper). If `a ≤ 1` and `F R a > 0`, there is a root in `(a, 1)`. -/
lemma root_above {R a : ℝ} (ha1 : a ≤ 1) (hf : 0 < F R a) :
    ∃ z, a < z ∧ z < 1 ∧ F R z = 0 := by
  have hcont : ContinuousOn (F R) (Icc a 1) := by unfold F; fun_prop
  have h1 : F R 1 < 0 := by unfold F; have := exp_pos (-(R * 1)); linarith
  obtain ⟨z, ⟨hza, hz1⟩, hz⟩ := intermediate_value_Icc' ha1 hcont ⟨h1.le, hf.le⟩
  refine ⟨z, lt_of_le_of_ne hza ?_, lt_of_le_of_ne hz1 ?_, hz⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-- BRIDGE (Kermack–McKendrick 1927). For `R₀ > 1` the final-size relation has exactly one
positive root. -/
theorem final_size_existsUnique {R : ℝ} (hR : 1 < R) : ∃! z, 0 < z ∧ F R z = 0 := by
  have hR0 : 0 < R := by linarith
  set a := (R - 1) / (2 * R)
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have ha' : a < (R - 1) / R := by
    simp only [a]; rw [div_lt_div_iff₀ (by linarith) hR0]; nlinarith
  have ha1 : a ≤ 1 := by
    simp only [a]; rw [div_le_one (by linarith)]; linarith
  obtain ⟨z, hza, -, hz⟩ := root_above ha1 (pos_near_zero hR ha ha')
  refine ⟨z, ⟨by linarith, hz⟩, fun w ⟨hw, hfw⟩ => ?_⟩
  rcases lt_trichotomy w z with h | h | h
  · exact (no_two_roots hR0 hw h hfw hz).elim
  · exact h
  · exact (no_two_roots hR0 (by linarith) h hz hfw).elim

/-- DEFINITION. The final size: the unique positive root for `R₀ > 1`, and `0` otherwise. -/
def finalSize (R : ℝ) : ℝ :=
  if h : 1 < R then (final_size_existsUnique h).exists.choose else 0

/-- PROVED (helper). The defining property of `finalSize`. -/
lemma finalSize_spec {R : ℝ} (hR : 1 < R) : 0 < finalSize R ∧ F R (finalSize R) = 0 := by
  unfold finalSize; rw [dite_eq_left_of_eq_true (eq_true hR)]; exact (final_size_existsUnique hR).exists.choose_spec

/-- PROVED (helper). Any positive root is the final size. -/
lemma finalSize_eq {R z : ℝ} (hR : 1 < R) (hz : 0 < z) (hf : F R z = 0) : finalSize R = z :=
  (final_size_existsUnique hR).unique (finalSize_spec hR) ⟨hz, hf⟩

/-- BRIDGE. For `R₀ > 1` the final size lies in `(0, 1)`. -/
theorem finalSize_mem {R : ℝ} (hR : 1 < R) : 0 < finalSize R ∧ finalSize R < 1 := by
  obtain ⟨h0, hf⟩ := finalSize_spec hR
  refine ⟨h0, ?_⟩
  unfold F at hf; have := exp_pos (-(R * finalSize R)); linarith

/-- BRIDGE. The final size rises strictly with `R₀` on `R₀ > 1`. -/
theorem finalSize_strictMono {R₁ R₂ : ℝ} (h1 : 1 < R₁) (h12 : R₁ < R₂) :
    finalSize R₁ < finalSize R₂ := by
  have h2 : 1 < R₂ := by linarith
  obtain ⟨hz, hf⟩ := finalSize_spec h1
  obtain ⟨hz0, hz1⟩ := finalSize_mem h1
  set z := finalSize R₁
  have hpos : 0 < F R₂ z := by
    have : exp (-(R₂ * z)) < exp (-(R₁ * z)) := exp_lt_exp.mpr (by nlinarith)
    unfold F at hf ⊢; linarith
  obtain ⟨w, hzw, -, hw⟩ := root_above hz1.le hpos
  rw [finalSize_eq h2 (by linarith) hw]; exact hzw

/-- BRIDGE. The final size exceeds the herd-immunity threshold `1 - 1/R₀`. -/
theorem finalSize_gt_herd {R : ℝ} (hR : 1 < R) : 1 - 1 / R < finalSize R := by
  have hR0 : 0 < R := by linarith
  set h := 1 - 1 / R
  have hh : 0 < h := by simp only [h]; rw [sub_pos, div_lt_one hR0]; exact hR
  have hh1 : h ≤ 1 := by simp only [h]; have := one_div_pos.mpr hR0; linarith
  have hpos : 0 < F R h := by
    have e : R * h = R - 1 := by simp only [h]; field_simp
    have hexp := add_one_lt_exp (by linarith : R - 1 ≠ 0)
    have : exp (-(R - 1)) < 1 / R := by
      rw [exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt hR0 (by linarith)
    unfold F; rw [e]; simp only [h]; linarith
  obtain ⟨w, hw, -, hfw⟩ := root_above hh1 hpos
  rw [finalSize_eq hR (by linarith) hfw]; exact hw

/-- BRIDGE. The final size tends to `1` as `R₀ → ∞`. -/
theorem finalSize_tendsto_one : Tendsto finalSize atTop (𝓝 1) := by
  have hlow : Tendsto (fun R : ℝ => 1 - 1 / R) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with R hR using (finalSize_gt_herd hR).le
  · filter_upwards [eventually_gt_atTop 1] with R hR using (finalSize_mem hR).2.le

/-- BRIDGE. Herd immunity: with `R₀ > 0` and a fraction `p` immune, the infection cannot grow
(`R₀ (1 - p) ≤ 1`) iff `p ≥ 1 - 1/R₀`. -/
theorem herd_immunity_iff {R p : ℝ} (hR : 0 < R) : R * (1 - p) ≤ 1 ↔ 1 - 1 / R ≤ p := by
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hR]
  constructor <;> intro h <;> linarith

end

end Anthro.Epidemics.FinalSize
