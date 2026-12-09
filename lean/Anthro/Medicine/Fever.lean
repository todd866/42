/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Convex.Deriv

/-!
# Why fever is regulated, not maximal

Evans, Repasky & Fisher (2015, *Fever and the thermal regulation of immunity: the immune system
feels the heat*, Nature Reviews Immunology 15, 335–349 [verify]); Nesse & Williams (1994, *Why
We Get Sick: The New Science of Darwinian Medicine*, Times Books [verify]).

## Model (DEFINITION)

A patient's body temperature during infection is `T` in a range `[T₀, T₁]`. Raising it harms
the pathogen: the benefit to the host is `κ · b(T)`, where `b` is concave and increasing and
`κ ≥ 0` is the pathogen's thermal sensitivity. Raising it also costs the host `C(T)` (energy,
tissue damage), with `C` convex. Net value is `W(T) = κ b(T) − C(T)`.

## Main results

* `interior_optimum` (PROVED): if `W` is rising at `T₀` and falling at `T₁`, there is a
  temperature strictly between them where `κ b′ = C′`, and it maximises `W` on `[T₀, T₁]`:
  the optimal fever is regulated, neither baseline nor maximal.
* `optimum_mono` (PROVED): for `b` strictly increasing and any two maximisers at
  sensitivities `κ₁ < κ₂`, the optimum at `κ₂` is at least the optimum at `κ₁`. No
  differentiability or concavity is needed.
* `optimum_strictMono` (PROVED): if `b` and `C` are differentiable, both optima lie in the
  interior of the set, and `b′ > 0` at the lower one, the optimum rises strictly with thermal
  sensitivity (the first-order conditions are derived, not assumed).
-/

namespace Anthro.Medicine.Fever

open Set

/-- DEFINITION. Net value of temperature `T` at sensitivity `κ`. -/
def W (κ : ℝ) (b C : ℝ → ℝ) (T : ℝ) : ℝ := κ * b T - C T

/-- PROVED (helper). A concave function with zero derivative at an interior point `x` of an
interval maximises there. -/
lemma max_of_deriv_zero {f : ℝ → ℝ} {S : Set ℝ} (hf : ConcaveOn ℝ S f) {x : ℝ} (hx : x ∈ S)
    (hd : HasDerivAt f 0 x) {y : ℝ} (hy : y ∈ S) : f y ≤ f x := by
  rcases lt_trichotomy y x with h | h | h
  · have := hf.le_slope_of_hasDerivAt hy hx h hd
    rw [slope_def_field] at this
    rw [le_div_iff₀ (by linarith)] at this; linarith
  · rw [h]
  · have := hf.slope_le_of_hasDerivAt hx hy h hd
    rw [slope_def_field] at this
    rw [div_le_iff₀ (by linarith)] at this; linarith

/-- PROVED. Interior optimum: `b` concave and `C` convex on `[T₀, T₁]`, both differentiable,
`κ ≥ 0`, with `W′(T₀) > 0 > W′(T₁)`. Then some `T* ∈ (T₀, T₁)` has `κ b′(T*) = C′(T*)` and
maximises `W` on `[T₀, T₁]`. -/
theorem interior_optimum {b C b' C' : ℝ → ℝ} {κ T₀ T₁ : ℝ} (hT : T₀ ≤ T₁) (hκ : 0 ≤ κ)
    (hbc : ConcaveOn ℝ (Icc T₀ T₁) b) (hCc : ConvexOn ℝ (Icc T₀ T₁) C)
    (hb : ∀ x, HasDerivAt b (b' x) x) (hC : ∀ x, HasDerivAt C (C' x) x)
    (h0 : 0 < κ * b' T₀ - C' T₀) (h1 : κ * b' T₁ - C' T₁ < 0) :
    ∃ T ∈ Ioo T₀ T₁, κ * b' T = C' T ∧ ∀ y ∈ Icc T₀ T₁, W κ b C y ≤ W κ b C T := by
  have hW : ∀ x, HasDerivAt (W κ b C) (κ * b' x - C' x) x := fun x =>
    ((hb x).const_mul κ).sub (hC x)
  obtain ⟨T, hTmem, hTd⟩ := exists_hasDerivWithinAt_eq_of_lt_of_gt hT
    (fun x _ => (hW x).hasDerivWithinAt) h0 h1
  refine ⟨T, hTmem, by linarith [hTd], fun y hy => ?_⟩
  have hconc : ConcaveOn ℝ (Icc T₀ T₁) (W κ b C) := by
    exact (hbc.smul hκ).sub hCc
  have hd0 : HasDerivAt (W κ b C) 0 T := by
    have := hW T; simp only at hTd; rwa [hTd] at this
  exact max_of_deriv_zero hconc (Ioo_subset_Icc_self hTmem) hd0 hy

/-- PROVED. Monotone comparative statics: with `b` strictly increasing, if `T₁` maximises
`W` at `κ₁` and `T₂` maximises it at `κ₂ > κ₁` over a common set `S`, then `T₁ ≤ T₂`. -/
theorem optimum_mono {b C : ℝ → ℝ} (hb : StrictMono b) {S : Set ℝ} {κ₁ κ₂ T₁ T₂ : ℝ}
    (hκ : κ₁ < κ₂) (h₁ : T₁ ∈ S) (h₂ : T₂ ∈ S)
    (hmax₁ : ∀ y ∈ S, W κ₁ b C y ≤ W κ₁ b C T₁) (hmax₂ : ∀ y ∈ S, W κ₂ b C y ≤ W κ₂ b C T₂) :
    T₁ ≤ T₂ := by
  by_contra h
  push Not at h
  have hbl : b T₂ < b T₁ := hb h
  have e1 := hmax₁ T₂ h₂
  have e2 := hmax₂ T₁ h₁
  unfold W at e1 e2
  nlinarith

/-- PROVED (helper). At a maximiser interior to `S`, the first-order condition holds. -/
lemma foc {b C b' C' : ℝ → ℝ} {S : Set ℝ} {κ T : ℝ} (hS : S ∈ nhds T)
    (hmax : ∀ y ∈ S, W κ b C y ≤ W κ b C T) (hb : HasDerivAt b (b' T) T)
    (hC : HasDerivAt C (C' T) T) : κ * b' T = C' T := by
  have hloc : IsLocalMax (W κ b C) T := IsMaxOn.isLocalMax (fun y hy => hmax y hy) hS
  have := hloc.hasDerivAt_eq_zero ((hb.const_mul κ).sub hC)
  linarith

/-- PROVED. Strict rise: with `b` strictly increasing and differentiable, `C`
differentiable, both maximisers interior to `S`, and `b′(T₁) > 0`, `T₁ < T₂`. -/
theorem optimum_strictMono {b C b' C' : ℝ → ℝ} (hb : StrictMono b) {S : Set ℝ}
    {κ₁ κ₂ T₁ T₂ : ℝ} (hκ : κ₁ < κ₂) (h₁ : S ∈ nhds T₁) (h₂ : S ∈ nhds T₂)
    (hmax₁ : ∀ y ∈ S, W κ₁ b C y ≤ W κ₁ b C T₁) (hmax₂ : ∀ y ∈ S, W κ₂ b C y ≤ W κ₂ b C T₂)
    (hbd : ∀ x, HasDerivAt b (b' x) x) (hCd : ∀ x, HasDerivAt C (C' x) x)
    (hb' : 0 < b' T₁) : T₁ < T₂ := by
  have hfoc₁ := foc h₁ hmax₁ (hbd T₁) (hCd T₁)
  have hfoc₂ := foc h₂ hmax₂ (hbd T₂) (hCd T₂)
  rcases (optimum_mono hb hκ (mem_of_mem_nhds h₁) (mem_of_mem_nhds h₂) hmax₁
    hmax₂).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h] at hfoc₂
    have : (κ₂ - κ₁) * b' T₁ = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith

end Anthro.Medicine.Fever
