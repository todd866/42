/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Mating.Bateman
import Anthro.SocialBrain.Extrapolation
import Mathlib.Tactic

/-!
# Predictor collinearity and omitted-variable non-identification

In comparative regressions of primate brain size on sociality and ecology, diet (frugivory)
and ecological variables predict brain size as well as or better than group size under
phylogenetic control (DeCasien, Williams & Higham 2017, *Nature Ecology & Evolution* 1:0112,
`doi:10.1038/s41559-017-0112`; Powell, Isler & Barton 2017, *Proceedings of the Royal Society
B* 284:20171765, `doi:10.1098/rspb.2017.1765`).

This module proves the general finite-sample identification lemmas (PROVED). The primate
comparative interpretation is THESIS.

## Main results

* `collinear_linear_predictors_indistinguishable` (PROVED): if two predictors `x` and `z` are
  affinely collinear on a sample `s` (`z i = c + d * x i` for all `i ∈ s`), then any two joint
  specifications `(α, β_x, β_z)` and `(α', β_x', β_z')` sharing the same reduced-form slope
  `β_x + d * β_z = β_x' + d * β_z'` and reduced-form intercept `α + c * β_z = α' + c * β_z'`
  produce identical fitted values and identical sums of squared errors on `s`.
* `collinear_attribution_nonidentifiable` (PROVED): for any nonzero scaling `d ≠ 0`, assigning
  100% of the slope to `x` (`β_x = β, β_z = 0`) and assigning 100% of the slope to `z`
  (`β_x = 0, β_z = β / d`) yield identical sample predictions at every observation in `s`.
* `collinear_single_predictor_same_fit` (PROVED): regressing `y` on `x` alone and regressing
  `y` on `z` alone yield identical residuals, identical `SSE`, and identical explained sum of
  squares (`grad(x,y)² S_xx = grad(z,y)² S_zz`), hence identical `R²`.
* `omitted_variable_bias` (PROVED): even without exact collinearity, if on `s` the response
  satisfies `y i = α + β_x * x i + β_z * z i + u i` with sample-uncorrelated residual
  `∑ dev(x) i * u i = 0` and `S s x x ≠ 0`, then the univariate OLS slope of `y` on `x` alone
  equals `β_x + β_z * grad s x z`.
* `spurious_univariate_slope_of_zero_effect` (PROVED): when `β_x = 0` (the included predictor
  has zero direct effect), the univariate slope on `x` is nonzero whenever `β_z ≠ 0` and
  `grad s x z ≠ 0`.
-/

namespace Unification.Anthro.SocialBrain.Confounds

open Finset Anthro.Mating.Bateman Unification.Anthro.SocialBrain.Extrapolation

noncomputable section

variable {ι : Type*}

/-- DEFINITION. Two-predictor linear specification evaluated at observation `i`. -/
def twoPredFit (x z : ι → ℝ) (α βx βz : ℝ) (i : ι) : ℝ :=
  α + βx * x i + βz * z i

/-- DEFINITION. Affine collinearity of `z` with `x` on the sample `s`:
`z i = c + d * x i` for every `i ∈ s`. -/
def AffinelyCollinearOn (s : Finset ι) (x z : ι → ℝ) (c d : ℝ) : Prop :=
  ∀ i ∈ s, z i = c + d * x i

/-- PROVED. If `z` is affinely collinear with `x` on `s`, then any two parameter triples
`(α, βx, βz)` and `(α', βx', βz')` with the same reduced-form intercept and slope give
identical predictions on every `i ∈ s`, and identical sums of squared errors. -/
theorem collinear_linear_predictors_indistinguishable {s : Finset ι} {x z y : ι → ℝ}
    {c d : ℝ} (hcol : AffinelyCollinearOn s x z c d)
    {α βx βz α' βx' βz' : ℝ}
    (hint : α + c * βz = α' + c * βz')
    (hslope : βx + d * βz = βx' + d * βz') :
    (∀ i ∈ s, twoPredFit x z α βx βz i = twoPredFit x z α' βx' βz' i) ∧
      ∑ i ∈ s, (y i - twoPredFit x z α βx βz i) ^ 2 =
        ∑ i ∈ s, (y i - twoPredFit x z α' βx' βz' i) ^ 2 := by
  have hpt : ∀ i ∈ s, twoPredFit x z α βx βz i = twoPredFit x z α' βx' βz' i := by
    intro i hi
    unfold twoPredFit
    rw [hcol i hi]
    linear_combination hint + x i * hslope
  refine ⟨hpt, sum_congr rfl fun i hi => ?_⟩
  rw [hpt i hi]

/-- PROVED. Under exact affine collinearity (`d ≠ 0`), attributing the entire effect to `x`
alone and attributing the entire effect to `z` alone produce the exact same sample predictions
and `SSE` on `s`: the sample cannot attribute the effect between `x` and `z`. -/
theorem collinear_attribution_nonidentifiable {s : Finset ι} {x z y : ι → ℝ}
    {c d : ℝ} (hd : d ≠ 0) (hcol : AffinelyCollinearOn s x z c d) (α β : ℝ) :
    (∀ i ∈ s, twoPredFit x z α β 0 i = twoPredFit x z (α - c * (β / d)) 0 (β / d) i) ∧
      ∑ i ∈ s, (y i - twoPredFit x z α β 0 i) ^ 2 =
        ∑ i ∈ s, (y i - twoPredFit x z (α - c * (β / d)) 0 (β / d) i) ^ 2 := by
  apply collinear_linear_predictors_indistinguishable hcol
  · ring
  · field_simp; ring

/-- PROVED (helper). Affine transformation scales sample deviations by `d` on `s`. -/
lemma dev_of_affinelyCollinear {s : Finset ι} (hs : s.Nonempty) {x z : ι → ℝ} {c d : ℝ}
    (hcol : AffinelyCollinearOn s x z c d) {i : ι} (hi : i ∈ s) :
    dev s z i = d * dev s x i := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hmz : mean s z = c + d * mean s x := by
    unfold mean
    have hsum : ∑ j ∈ s, z j = ∑ j ∈ s, (c + d * x j) :=
      sum_congr rfl fun j hj => hcol j hj
    rw [hsum, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    field_simp
  unfold dev
  rw [hcol i hi, hmz]
  ring

/-- PROVED. Regressing `y` on `x` alone or on an affinely collinear predictor `z` alone
(`d ≠ 0`) produces the exact same fitted residuals on every `i ∈ s`, the exact same `SSE`,
and the exact same explained sum of squares `β̂² S_xx` (hence identical `R²`). -/
theorem collinear_single_predictor_same_fit {s : Finset ι} (hs : s.Nonempty)
    {x z y : ι → ℝ} {c d : ℝ} (hd : d ≠ 0) (hS : S s x x ≠ 0)
    (hcol : AffinelyCollinearOn s x z c d) :
    grad s z y = grad s x y / d ∧
      (∀ i ∈ s, resid s z y i = resid s x y i) ∧
      sse s z y = sse s x y ∧
      grad s z y ^ 2 * S s z z = grad s x y ^ 2 * S s x x := by
  have hSzz : S s z z = d ^ 2 * S s x x := by
    unfold S
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [dev_of_affinelyCollinear hs hcol hi]
    ring
  have hSzy : S s z y = d * S s x y := by
    unfold S
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [dev_of_affinelyCollinear hs hcol hi]
    ring
  have hgrad : grad s z y = grad s x y / d := by
    unfold grad
    rw [hSzy, hSzz]
    field_simp
  have hres : ∀ i ∈ s, resid s z y i = resid s x y i := by
    intro i hi
    unfold resid
    rw [hgrad, dev_of_affinelyCollinear hs hcol hi]
    field_simp
  have hsse : sse s z y = sse s x y := by
    unfold sse
    exact sum_congr rfl fun i hi => by rw [hres i hi]
  have hexpl : grad s z y ^ 2 * S s z z = grad s x y ^ 2 * S s x x := by
    rw [hgrad, hSzz]
    field_simp
  exact ⟨hgrad, hres, hsse, hexpl⟩

/-- PROVED. **Omitted-variable bias identity.** If on a nonempty sample `s` with `S s x x ≠ 0`,
`y i = α + βx * x i + βz * z i + u i` where `u` is sample-uncorrelated with `x`
(`∑ dev(x) i * u i = 0`), then the univariate OLS slope of `y` on `x` equals
`βx + βz * grad s x z`. -/
theorem omitted_variable_bias {s : Finset ι} (hs : s.Nonempty) {x z y u : ι → ℝ}
    (hS : S s x x ≠ 0) {α βx βz : ℝ}
    (hdgp : ∀ i ∈ s, y i = α + βx * x i + βz * z i + u i)
    (horth : ∑ i ∈ s, dev s x i * u i = 0) :
    grad s x y = βx + βz * grad s x z := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  have hmy : mean s y = α + βx * mean s x + βz * mean s z + mean s u := by
    unfold mean
    have hsum : ∑ i ∈ s, y i = ∑ i ∈ s, (α + βx * x i + βz * z i + u i) :=
      sum_congr rfl fun i hi => hdgp i hi
    rw [hsum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      sum_const, nsmul_eq_mul, ← mul_sum, ← mul_sum]
    field_simp
  have hSxy : S s x y = βx * S s x x + βz * S s x z := by
    have hdev : ∀ i ∈ s, dev s y i = βx * dev s x i + βz * dev s z i + dev s u i := by
      intro i hi
      unfold dev
      rw [hdgp i hi, hmy]
      ring
    have h1 : S s x y = ∑ i ∈ s, (βx * (dev s x i * dev s x i) +
        βz * (dev s x i * dev s z i) + dev s x i * u i - mean s u * dev s x i) := by
      unfold S
      refine sum_congr rfl fun i hi => ?_
      rw [hdev i hi]
      unfold dev
      ring
    rw [h1, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
      ← mul_sum, ← mul_sum, ← mul_sum, horth, sum_dev_eq_zero hs x]
    unfold S
    ring
  unfold grad
  rw [hSxy]
  field_simp

/-- PROVED. When `x` has zero direct effect (`βx = 0`), a univariate regression of `y` on `x`
still recovers a nonzero slope `βz * grad s x z` whenever the omitted predictor `z` has a
nonzero effect (`βz ≠ 0`) and covaries with `x` (`grad s x z ≠ 0`). -/
theorem spurious_univariate_slope_of_zero_effect {s : Finset ι} (hs : s.Nonempty)
    {x z y u : ι → ℝ} (hS : S s x x ≠ 0) {α βz : ℝ}
    (hdgp : ∀ i ∈ s, y i = α + 0 * x i + βz * z i + u i)
    (horth : ∑ i ∈ s, dev s x i * u i = 0)
    (hβz : βz ≠ 0) (hcov : grad s x z ≠ 0) :
    grad s x y ≠ 0 := by
  rw [omitted_variable_bias hs hS hdgp horth, zero_add]
  exact mul_ne_zero hβz hcov

end

end Unification.Anthro.SocialBrain.Confounds
