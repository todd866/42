/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.Price
import Unification.Anthro.Regression

/-!
# Hamilton's rule from the Price equation, with regression-defined cost, benefit, relatedness

Over a finite population `s` with frequency weights `q` (non-negative, summing to one), each
individual `i` carries a fitness `w i`, a genetic value `g i` (genotype or breeding value),
an offspring genetic value `g' i`, and social predictors. Cost and benefit are the partial
least-squares regression coefficients of fitness on own and partner predictors; relatedness
is a regression of the partner predictor on own genetic value. This is the construction of
Queller 1992 (*A general model for kin selection*, Evolution 46, 376–380 [verify]; and
*Quantitative genetics, inclusive fitness, and group selection*, American Naturalist 139,
540–558 [verify]), building on Hamilton 1964 and Price 1970.

The Price equation (`price_equation`, `price_equation_div`) and the weighted moments
(`wMean`, `wCov`, `wVar`) are imported from `Unification.Anthro.Price`; nothing there is
restated here.

## Least squares is a definition, the normal equations are derived

`IsLeastSquares` says the coefficients `(a, β₁, β₂)` minimise the weighted mean of squared
residuals over all coefficient triples. `isLeastSquares_iff_normalEquations` proves this is
equivalent to the three normal equations, and `normalEquations_cramer` exhibits the solution
when the predictors are not collinear (so least-squares fits exist).

## Main results

* `hamilton_genotypic_identity` (PROVED, exact): with `(a, β₁, β₂)` any least-squares fit
  of `w` on own genotype `g` and partner genotype `y`,
  `w̄ · Δḡ = Var(g) · (r · b - c) + E[w (g' - g)]` where `c = -β₁`, `b = β₂`,
  `r = Cov(y, g) / Var(g)`, provided `w̄ ≠ 0` and `Var g ≠ 0`.
* `hamilton_genotypic` (PROVED): if moreover `w̄ > 0`, `Var g > 0` and the transmission term
  is zero (no transmission bias), the mean genetic value rises iff `r · b > c`.
* `hamilton_rb_sub_c_independent_of_fit`: `r b - c` is the same for every least-squares
  fit, so the rule does not depend on which fit is chosen when the fit is not unique.
* `hamilton_phenotypic` (CONDITIONAL): Queller's phenotypic version, with predictors own and
  partner phenotype `x, y` and `r = Cov(y, g) / Cov(x, g)`. It holds for any coefficient
  triple whose residual is uncorrelated with `g` (Queller's case is the least-squares
  instance; least squares on phenotypes alone does not make the residual uncorrelated with
  `g`). Requires the NAMED PREMISES `Cov(residual, g) = 0` and `Cov(x, g) > 0`.
* `isLeastSquares_cramer` (PROVED): least-squares fits exist whenever the predictors are not
  collinear, so the hypothesis of `hamilton_genotypic` is satisfiable.

What the rule is and is not: these are exact accounting identities for one generation of a
given population. They hold for any fitness function, because `b` and `c` are whatever the
regression returns; they do not say `b` and `c` are constant across populations or
generations (see e.g. Allen, Nowak & Wilson 2013 [verify] and Gardner, West & Wild 2011
[verify] for the two sides of that debate).
-/

namespace Anthro.LifeHistory.Hamilton

open Finset Unification.Anthro.Price

noncomputable section

variable {ι : Type*}

/-- DEFINITION. Residual of the linear fit `w ≈ a + β₁ x + β₂ y`.
Alias of `Unification.Anthro.Regression.residual` in the upstream package `whole`. -/
abbrev residual (w x y : ι → ℝ) (a β₁ β₂ : ℝ) : ι → ℝ :=
  Unification.Anthro.Regression.residual w x y a β₁ β₂

/-- DEFINITION. Weighted mean of squared residuals.
Alias of `Unification.Anthro.Regression.sse` in the upstream package `whole`. -/
abbrev sse (s : Finset ι) (q : ι → ℝ) (w x y : ι → ℝ) (a β₁ β₂ : ℝ) : ℝ :=
  Unification.Anthro.Regression.sse s q w x y a β₁ β₂

/-- DEFINITION. `(a, β₁, β₂)` is a least-squares fit of `w` on `x, y` (with intercept):
it minimises the weighted mean of squared residuals over all coefficient triples.
Alias of `Unification.Anthro.Regression.IsLeastSquares` in the upstream package `whole`. -/
abbrev IsLeastSquares (s : Finset ι) (q : ι → ℝ) (w x y : ι → ℝ) (a β₁ β₂ : ℝ) : Prop :=
  Unification.Anthro.Regression.IsLeastSquares s q w x y a β₁ β₂

/-- DEFINITION. The normal equations of the fit.
Alias of `Unification.Anthro.Regression.NormalEquations` in the upstream package `whole`. -/
abbrev NormalEquations (s : Finset ι) (q : ι → ℝ) (w x y : ι → ℝ) (a β₁ β₂ : ℝ) : Prop :=
  Unification.Anthro.Regression.NormalEquations s q w x y a β₁ β₂

/-- Proof: the general lemma `Unification.Anthro.Regression.wMean_sq_sub` in the upstream package `whole`. -/
lemma wMean_sq_sub (s : Finset ι) (q e d : ι → ℝ) (t : ℝ) :
    wMean s q (fun i => (e i - t * d i) ^ 2) =
      wMean s q (fun i => e i ^ 2) - 2 * t * wMean s q (fun i => e i * d i) +
        t ^ 2 * wMean s q (fun i => d i ^ 2) :=
  Unification.Anthro.Regression.wMean_sq_sub s q e d t

/-- If a quadratic `-2 t m + t² v` (with `v ≥ 0`) is never negative, its slope `m` is zero.
Proof: the general lemma `Unification.Anthro.Regression.eq_zero_of_quadratic_nonneg` in the upstream package `whole`. -/
lemma eq_zero_of_quadratic_nonneg {m v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t : ℝ, 0 ≤ -2 * t * m + t ^ 2 * v) : m = 0 :=
  Unification.Anthro.Regression.eq_zero_of_quadratic_nonneg hv h

/-- Proof: the general lemma `Unification.Anthro.Regression.wMean_sq_nonneg` in the upstream package `whole`. -/
lemma wMean_sq_nonneg {s : Finset ι} {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i) (d : ι → ℝ) :
    0 ≤ wMean s q (fun i => d i ^ 2) :=
  Unification.Anthro.Regression.wMean_sq_nonneg hq0 d

/-- PROVED. Least squares (minimum of the weighted mean of squared residuals) is equivalent to the normal
equations, for non-negative weights.
Proof: the general lemma `Unification.Anthro.Regression.isLeastSquares_iff_normalEquations` in the upstream package `whole`. -/
theorem isLeastSquares_iff_normalEquations {s : Finset ι} {q : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (w x y : ι → ℝ) (a β₁ β₂ : ℝ) :
    IsLeastSquares s q w x y a β₁ β₂ ↔ NormalEquations s q w x y a β₁ β₂ :=
  Unification.Anthro.Regression.isLeastSquares_iff_normalEquations hq0 w x y a β₁ β₂

/-- Covariance of the residual with any `g`, expanded linearly.
Proof: the general lemma `Unification.Anthro.Regression.wCov_residual` in the upstream package `whole`. -/
lemma wCov_residual {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (w x y g : ι → ℝ) (a β₁ β₂ : ℝ) :
    wCov s q (residual w x y a β₁ β₂) g =
      wCov s q w g - β₁ * wCov s q x g - β₂ * wCov s q y g :=
  Unification.Anthro.Regression.wCov_residual hq w x y g a β₁ β₂

/-- PROVED. Regression decomposition of a covariance: if `(a, β₁, β₂)` is any coefficient
triple whose residual is uncorrelated with `g`, then
`Cov(w, g) = β₁ Cov(x, g) + β₂ Cov(y, g)`.
Proof: the general lemma `Unification.Anthro.Regression.wCov_regression_decomp` in the upstream package `whole`. -/
theorem wCov_regression_decomp {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w x y g : ι → ℝ} {a β₁ β₂ : ℝ}
    (hres : wCov s q (residual w x y a β₁ β₂) g = 0) :
    wCov s q w g = β₁ * wCov s q x g + β₂ * wCov s q y g :=
  Unification.Anthro.Regression.wCov_regression_decomp hq hres

/-- PROVED. For a least-squares fit on predictors `x, y`, the residual is uncorrelated with
the predictor `x` (from the normal equations; derived, not assumed).
Proof: the general lemma `Unification.Anthro.Regression.wCov_residual_left_eq_zero` in the upstream package `whole`. -/
theorem wCov_residual_left_eq_zero {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) {w x y : ι → ℝ} {a β₁ β₂ : ℝ}
    (hLS : IsLeastSquares s q w x y a β₁ β₂) :
    wCov s q (residual w x y a β₁ β₂) x = 0 :=
  Unification.Anthro.Regression.wCov_residual_left_eq_zero hq hq0 hLS

/-- PROVED. Least-squares fits exist when the predictors are not collinear: the Cramer
coefficients satisfy the normal equations (hence, by `isLeastSquares_iff_normalEquations`,
minimise the squared residuals).
Proof: the general lemma `Unification.Anthro.Regression.normalEquations_cramer` in the upstream package `whole`. -/
theorem normalEquations_cramer {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (w x y : ι → ℝ)
    (hD : wVar s q x * wVar s q y - wCov s q x y ^ 2 ≠ 0) :
    let D := wVar s q x * wVar s q y - wCov s q x y ^ 2
    let β₁ := (wCov s q w x * wVar s q y - wCov s q w y * wCov s q x y) / D
    let β₂ := (wCov s q w y * wVar s q x - wCov s q w x * wCov s q x y) / D
    let a := wMean s q w - β₁ * wMean s q x - β₂ * wMean s q y
    NormalEquations s q w x y a β₁ β₂ :=
  Unification.Anthro.Regression.normalEquations_cramer hq w x y hD

/-- PROVED. Least-squares fits exist when the predictors are not collinear (non-negative
weights): the Cramer coefficients minimise the weighted mean of squared residuals.
Proof: the general lemma `Unification.Anthro.Regression.isLeastSquares_cramer` in the upstream package `whole`. -/
theorem isLeastSquares_cramer {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) (w x y : ι → ℝ)
    (hD : wVar s q x * wVar s q y - wCov s q x y ^ 2 ≠ 0) :
    ∃ a β₁ β₂ : ℝ, IsLeastSquares s q w x y a β₁ β₂ :=
  Unification.Anthro.Regression.isLeastSquares_cramer hq hq0 w x y hD

/-- DEFINITION. Regression relatedness of the partner predictor `y` to own genetic value
`g`: `r = Cov(y, g) / Var(g)` (Queller 1992 genotypic case; Hamilton 1972, Michod &
Hamilton 1980 [verify]).
Alias of `Unification.Anthro.Regression.regressionSlope` in the upstream package `whole`. -/
abbrev relatedness (s : Finset ι) (q : ι → ℝ) (g y : ι → ℝ) : ℝ :=
  Unification.Anthro.Regression.regressionSlope s q g y

/-- PROVED (exact identity). Genotypic Hamilton–Price identity. For any least-squares fit
`(a, β₁, β₂)` of fitness `w` on own genetic value `g` and partner genetic value `y`, with
cost `c = -β₁`, benefit `b = β₂` and relatedness `r = Cov(y,g)/Var(g)`:
`w̄ · Δḡ = Var(g) · (r · b - c) + E[w (g' - g)]`.
Proof: the general lemma `Unification.Anthro.Regression.wCov_eq_wVar_mul_linear_comb` in the upstream package `whole`. -/
theorem hamilton_genotypic_identity {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g y g' : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q w g y a β₁ β₂)
    (hw : wMean s q w ≠ 0) (hvar : wVar s q g ≠ 0) :
    wMean s q w * traitChange s q w g g' =
      wVar s q g * (relatedness s q g y * β₂ - (-β₁)) + transmissionTerm s q w g g' := by
  rw [price_equation hq hw g g',
    Unification.Anthro.Regression.wCov_eq_wVar_mul_linear_comb hq hq0 hLS hvar, sub_neg_eq_add]

/-- PROVED. Hamilton's rule (genotypic, regression form). Assumptions, exactly:
weights are frequencies (`q ≥ 0`, `∑ q = 1`); `(a, β₁, β₂)` is a least-squares fit of
fitness on own and partner genetic value; mean fitness is positive; own genetic value
varies; and there is no transmission bias (`E[w (g' - g)] = 0`). Then the mean genetic value
rises iff `r · b > c`, with `c = -β₁`, `b = β₂`, `r = Cov(y, g)/Var(g)`.
Proof: the general lemma `Unification.Anthro.Price.hamilton_sign` in the upstream package `whole`. -/
theorem hamilton_genotypic {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g y g' : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q w g y a β₁ β₂)
    (hw : 0 < wMean s q w) (hvar : 0 < wVar s q g)
    (htrans : transmissionTerm s q w g g' = 0) :
    0 < traitChange s q w g g' ↔ -β₁ < relatedness s q g y * β₂ := by
  have h := hamilton_genotypic_identity (g' := g') hq hq0 hLS hw.ne' hvar.ne'
  rw [htrans, add_zero] at h
  exact Unification.Anthro.Price.hamilton_sign hw hvar h

/-- PROVED. `r · b - c` does not depend on which least-squares fit is used: any two fits
give the same value of `r · b - c`.
Proof: the general lemma `Unification.Anthro.Regression.linear_comb_independent_of_fit` in the upstream package `whole`. -/
theorem hamilton_rb_sub_c_independent_of_fit {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g y : ι → ℝ} {a β₁ β₂ a' β₁' β₂' : ℝ}
    (hLS : IsLeastSquares s q w g y a β₁ β₂) (hLS' : IsLeastSquares s q w g y a' β₁' β₂')
    (hvar : wVar s q g ≠ 0) :
    relatedness s q g y * β₂ - (-β₁) = relatedness s q g y * β₂' - (-β₁') := by
  simpa only [sub_neg_eq_add] using
    Unification.Anthro.Regression.linear_comb_independent_of_fit hq hq0 hLS hLS' hvar

/-- CONDITIONAL (Queller 1992 phenotypic form). `(a, β₁, β₂)` is any coefficient triple for
fitness on own phenotype `x` and partner phenotype `y` whose residual is uncorrelated with
`g`, own genetic (breeding) value; Queller's case is the least-squares fit, but least squares
on phenotypes does not by itself give that uncorrelatedness, so no fit hypothesis is taken.
NAMED PREMISES: the residual is uncorrelated with `g` (`hres`), and own phenotype covaries
positively with own genetic value (`hxg`). With `c = -β₁`, `b = β₂`,
`r = Cov(y, g)/Cov(x, g)`, mean positive fitness and no transmission bias, the mean genetic
value rises iff `r · b > c`. -/
theorem hamilton_phenotypic {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1)
    {w x y g g' : ι → ℝ} {a β₁ β₂ : ℝ}
    (hres : wCov s q (residual w x y a β₁ β₂) g = 0)
    (hxg : 0 < wCov s q x g)
    (hw : 0 < wMean s q w) (htrans : transmissionTerm s q w g g' = 0) :
    0 < traitChange s q w g g' ↔ -β₁ < (wCov s q y g / wCov s q x g) * β₂ := by
  have h := price_equation hq hw.ne' g g'
  rw [htrans, add_zero, wCov_regression_decomp hq hres] at h
  have key : β₁ * wCov s q x g + β₂ * wCov s q y g =
      wCov s q x g * ((wCov s q y g / wCov s q x g) * β₂ - -β₁) := by
    field_simp
    ring
  rw [key] at h
  constructor
  · intro hΔ
    have : 0 < wCov s q x g * ((wCov s q y g / wCov s q x g) * β₂ - -β₁) :=
      h ▸ mul_pos hw hΔ
    have := (pos_iff_pos_of_mul_pos this).mp hxg
    linarith
  · intro hr
    have : 0 < wMean s q w * traitChange s q w g g' := h ▸ mul_pos hxg (by linarith)
    exact (pos_iff_pos_of_mul_pos this).mp hw

end

end Anthro.LifeHistory.Hamilton
