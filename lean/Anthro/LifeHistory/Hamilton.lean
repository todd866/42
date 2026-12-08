/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.Price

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

`IsLeastSquares` says the coefficients `(a, β₁, β₂)` minimise the weighted sum of squared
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

/-- DEFINITION. Residual of the linear fit `w ≈ a + β₁ x + β₂ y`. -/
def residual (w x y : ι → ℝ) (a β₁ β₂ : ℝ) : ι → ℝ :=
  fun i => w i - (a + β₁ * x i + β₂ * y i)

/-- DEFINITION. Weighted sum of squared residuals. -/
def sse (s : Finset ι) (q : ι → ℝ) (w x y : ι → ℝ) (a β₁ β₂ : ℝ) : ℝ :=
  wMean s q (fun i => residual w x y a β₁ β₂ i ^ 2)

/-- DEFINITION. `(a, β₁, β₂)` is a least-squares fit of `w` on `x, y` (with intercept):
it minimises the weighted sum of squared residuals over all coefficient triples. -/
def IsLeastSquares (s : Finset ι) (q : ι → ℝ) (w x y : ι → ℝ) (a β₁ β₂ : ℝ) : Prop :=
  ∀ a' β₁' β₂' : ℝ, sse s q w x y a β₁ β₂ ≤ sse s q w x y a' β₁' β₂'

/-- DEFINITION. The normal equations of the fit. -/
def NormalEquations (s : Finset ι) (q : ι → ℝ) (w x y : ι → ℝ) (a β₁ β₂ : ℝ) : Prop :=
  wMean s q (residual w x y a β₁ β₂) = 0 ∧
  wMean s q (fun i => residual w x y a β₁ β₂ i * x i) = 0 ∧
  wMean s q (fun i => residual w x y a β₁ β₂ i * y i) = 0

lemma wMean_sq_sub (s : Finset ι) (q e d : ι → ℝ) (t : ℝ) :
    wMean s q (fun i => (e i - t * d i) ^ 2) =
      wMean s q (fun i => e i ^ 2) - 2 * t * wMean s q (fun i => e i * d i) +
        t ^ 2 * wMean s q (fun i => d i ^ 2) := by
  unfold wMean
  rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- If a quadratic `-2 t m + t² v` (with `v ≥ 0`) is never negative, its slope `m` is zero. -/
lemma eq_zero_of_quadratic_nonneg {m v : ℝ} (hv : 0 ≤ v)
    (h : ∀ t : ℝ, 0 ≤ -2 * t * m + t ^ 2 * v) : m = 0 := by
  have ht := h (m / (v + 1))
  have hv1 : 0 < v + 1 := by linarith
  have key : 0 ≤ -(m ^ 2 * (v + 2)) := by
    have e : -2 * (m / (v + 1)) * m + (m / (v + 1)) ^ 2 * v =
        -(m ^ 2 * (v + 2)) / (v + 1) ^ 2 := by
      field_simp
      ring
    rw [e] at ht
    exact (div_nonneg_iff.mp ht).elim (fun h => h.1)
      (fun h => absurd h.2 (not_le.mpr (by positivity)))
  have : m ^ 2 * (v + 2) ≤ 0 := by linarith
  have hm2 : m ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < m ^ 2 * (v + 2) := mul_pos hc (by linarith)
    linarith
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hm2 (sq_nonneg m))

lemma wMean_sq_nonneg {s : Finset ι} {q : ι → ℝ} (hq0 : ∀ i ∈ s, 0 ≤ q i) (d : ι → ℝ) :
    0 ≤ wMean s q (fun i => d i ^ 2) :=
  wMean_nonneg hq0 fun _ _ => sq_nonneg _

/-- PROVED. Least squares (minimum of the squared-residual sum) is equivalent to the normal
equations, for non-negative weights. -/
theorem isLeastSquares_iff_normalEquations {s : Finset ι} {q : ι → ℝ}
    (hq0 : ∀ i ∈ s, 0 ≤ q i) (w x y : ι → ℝ) (a β₁ β₂ : ℝ) :
    IsLeastSquares s q w x y a β₁ β₂ ↔ NormalEquations s q w x y a β₁ β₂ := by
  set e := residual w x y a β₁ β₂ with he
  -- shifting the coefficients by `t • (δ₀, δ₁, δ₂)` shifts the residual by `-t • d`
  have shift : ∀ (δ₀ δ₁ δ₂ t : ℝ),
      sse s q w x y (a + t * δ₀) (β₁ + t * δ₁) (β₂ + t * δ₂) =
        sse s q w x y a β₁ β₂
          - 2 * t * wMean s q (fun i => e i * (δ₀ + δ₁ * x i + δ₂ * y i))
          + t ^ 2 * wMean s q (fun i => (δ₀ + δ₁ * x i + δ₂ * y i) ^ 2) := by
    intro δ₀ δ₁ δ₂ t
    have : (fun i => residual w x y (a + t * δ₀) (β₁ + t * δ₁) (β₂ + t * δ₂) i ^ 2) =
        (fun i => (e i - t * (δ₀ + δ₁ * x i + δ₂ * y i)) ^ 2) := by
      funext _; simp only [he, residual]; ring
    unfold sse
    rw [this, wMean_sq_sub]
  constructor
  · intro hLS
    have slope : ∀ δ₀ δ₁ δ₂ : ℝ,
        wMean s q (fun i => e i * (δ₀ + δ₁ * x i + δ₂ * y i)) = 0 := by
      intro δ₀ δ₁ δ₂
      refine eq_zero_of_quadratic_nonneg
        (wMean_sq_nonneg hq0 (fun i => δ₀ + δ₁ * x i + δ₂ * y i)) fun t => ?_
      have := hLS (a + t * δ₀) (β₁ + t * δ₁) (β₂ + t * δ₂)
      rw [shift] at this
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have := slope 1 0 0
      simpa using this
    · have := slope 0 1 0
      simpa using this
    · have := slope 0 0 1
      simpa using this
  · rintro ⟨h0, h1, h2⟩ a' β₁' β₂'
    rw [← he] at h0 h1 h2
    have hlin : wMean s q (fun i => e i * ((a' - a) + (β₁' - β₁) * x i + (β₂' - β₂) * y i))
        = 0 := by
      have : (fun i => e i * ((a' - a) + (β₁' - β₁) * x i + (β₂' - β₂) * y i)) =
          (fun i => (a' - a) * e i + ((β₁' - β₁) * (e i * x i) + (β₂' - β₂) * (e i * y i))) := by
        funext i; ring
      rw [this, wMean_add, wMean_add, wMean_const_mul, wMean_const_mul, wMean_const_mul,
        h0, h1, h2]
      ring
    have := shift (a' - a) (β₁' - β₁) (β₂' - β₂) 1
    simp only [one_mul, add_sub_cancel] at this
    rw [this, hlin, one_pow, one_mul]
    linarith [wMean_sq_nonneg hq0 (fun i => (a' - a) + (β₁' - β₁) * x i + (β₂' - β₂) * y i)]

/-- Covariance of the residual with any `g`, expanded linearly. -/
lemma wCov_residual {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (w x y g : ι → ℝ) (a β₁ β₂ : ℝ) :
    wCov s q (residual w x y a β₁ β₂) g =
      wCov s q w g - β₁ * wCov s q x g - β₂ * wCov s q y g := by
  unfold residual
  rw [wCov_sub_left hq w (fun i => a + β₁ * x i + β₂ * y i) g,
    wCov_add_left hq (fun i => a + β₁ * x i) (fun i => β₂ * y i) g,
    wCov_add_left hq (fun _ => a) (fun i => β₁ * x i) g,
    wCov_const_left hq, wCov_const_mul_left hq, wCov_const_mul_left hq]
  ring

/-- PROVED. Regression decomposition of a covariance: if `(a, β₁, β₂)` is any coefficient
triple whose residual is uncorrelated with `g`, then
`Cov(w, g) = β₁ Cov(x, g) + β₂ Cov(y, g)`. -/
theorem wCov_regression_decomp {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w x y g : ι → ℝ} {a β₁ β₂ : ℝ}
    (hres : wCov s q (residual w x y a β₁ β₂) g = 0) :
    wCov s q w g = β₁ * wCov s q x g + β₂ * wCov s q y g := by
  rw [wCov_residual hq] at hres
  linarith

/-- PROVED. For a least-squares fit on predictors `x, y`, the residual is uncorrelated with
the predictor `x` (from the normal equations; derived, not assumed). -/
theorem wCov_residual_left_eq_zero {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) {w x y : ι → ℝ} {a β₁ β₂ : ℝ}
    (hLS : IsLeastSquares s q w x y a β₁ β₂) :
    wCov s q (residual w x y a β₁ β₂) x = 0 := by
  obtain ⟨h0, h1, -⟩ := (isLeastSquares_iff_normalEquations hq0 w x y a β₁ β₂).mp hLS
  rw [wCov_eq_mean_mul_sub hq, h0, h1]
  ring

/-- PROVED. Least-squares fits exist when the predictors are not collinear: the Cramer
coefficients satisfy the normal equations (hence, by `isLeastSquares_iff_normalEquations`,
minimise the squared residuals). -/
theorem normalEquations_cramer {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (w x y : ι → ℝ)
    (hD : wVar s q x * wVar s q y - wCov s q x y ^ 2 ≠ 0) :
    let D := wVar s q x * wVar s q y - wCov s q x y ^ 2
    let β₁ := (wCov s q w x * wVar s q y - wCov s q w y * wCov s q x y) / D
    let β₂ := (wCov s q w y * wVar s q x - wCov s q w x * wCov s q x y) / D
    let a := wMean s q w - β₁ * wMean s q x - β₂ * wMean s q y
    NormalEquations s q w x y a β₁ β₂ := by
  intro D β₁ β₂ a
  have hmean : wMean s q (residual w x y a β₁ β₂) = 0 := by
    unfold residual
    rw [wMean_sub, wMean_add, wMean_add, wMean_const hq, wMean_const_mul, wMean_const_mul]
    simp only [a]
    ring
  have h1 : β₁ * D = wCov s q w x * wVar s q y - wCov s q w y * wCov s q x y :=
    div_mul_cancel₀ _ hD
  have h2 : β₂ * D = wCov s q w y * wVar s q x - wCov s q w x * wCov s q x y :=
    div_mul_cancel₀ _ hD
  have hDdef : D = wVar s q x * wVar s q y - wCov s q x y ^ 2 := rfl
  have hD' : D ≠ 0 := hD
  clear_value a β₁ β₂ D
  unfold wVar at h1 h2 hDdef
  have hcx : wCov s q (residual w x y a β₁ β₂) x = 0 := by
    rw [wCov_residual hq, wCov_comm s q y x]
    apply mul_right_cancel₀ hD'
    rw [zero_mul]
    linear_combination (-(wCov s q x x)) * h1 + (-(wCov s q x y)) * h2
      + wCov s q w x * hDdef
  have hcy : wCov s q (residual w x y a β₁ β₂) y = 0 := by
    rw [wCov_residual hq]
    apply mul_right_cancel₀ hD'
    rw [zero_mul]
    linear_combination (-(wCov s q x y)) * h1 + (-(wCov s q y y)) * h2
      + wCov s q w y * hDdef
  refine ⟨hmean, ?_, ?_⟩
  · have := wCov_eq_mean_mul_sub hq (residual w x y a β₁ β₂) x
    rw [hcx, hmean] at this
    linarith
  · have := wCov_eq_mean_mul_sub hq (residual w x y a β₁ β₂) y
    rw [hcy, hmean] at this
    linarith

/-- PROVED. Least-squares fits exist when the predictors are not collinear (non-negative
weights): the Cramer coefficients minimise the weighted squared-residual sum. -/
theorem isLeastSquares_cramer {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i) (w x y : ι → ℝ)
    (hD : wVar s q x * wVar s q y - wCov s q x y ^ 2 ≠ 0) :
    ∃ a β₁ β₂ : ℝ, IsLeastSquares s q w x y a β₁ β₂ :=
  ⟨_, _, _, (isLeastSquares_iff_normalEquations hq0 w x y _ _ _).mpr
    (normalEquations_cramer hq w x y hD)⟩

/-- DEFINITION. Regression relatedness of the partner predictor `y` to own genetic value
`g`: `r = Cov(y, g) / Var(g)` (Queller 1992 genotypic case; Hamilton 1972, Michod &
Hamilton 1980 [verify]). -/
def relatedness (s : Finset ι) (q : ι → ℝ) (g y : ι → ℝ) : ℝ :=
  wCov s q y g / wVar s q g

/-- PROVED (exact identity). Genotypic Hamilton–Price identity. For any least-squares fit
`(a, β₁, β₂)` of fitness `w` on own genetic value `g` and partner genetic value `y`, with
cost `c = -β₁`, benefit `b = β₂` and relatedness `r = Cov(y,g)/Var(g)`:
`w̄ · Δḡ = Var(g) · (r · b - c) + E[w (g' - g)]`. -/
theorem hamilton_genotypic_identity {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g y g' : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q w g y a β₁ β₂)
    (hw : wMean s q w ≠ 0) (hvar : wVar s q g ≠ 0) :
    wMean s q w * traitChange s q w g g' =
      wVar s q g * (relatedness s q g y * β₂ - (-β₁)) + transmissionTerm s q w g g' := by
  rw [price_equation hq hw g g',
    wCov_regression_decomp hq (wCov_residual_left_eq_zero hq hq0 hLS)]
  unfold relatedness
  unfold wVar at hvar ⊢
  field_simp
  ring

/-- PROVED. Hamilton's rule (genotypic, regression form). Assumptions, exactly:
weights are frequencies (`q ≥ 0`, `∑ q = 1`); `(a, β₁, β₂)` is a least-squares fit of
fitness on own and partner genetic value; mean fitness is positive; own genetic value
varies; and there is no transmission bias (`E[w (g' - g)] = 0`). Then the mean genetic value
rises iff `r · b > c`, with `c = -β₁`, `b = β₂`, `r = Cov(y, g)/Var(g)`. -/
theorem hamilton_genotypic {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g y g' : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q w g y a β₁ β₂)
    (hw : 0 < wMean s q w) (hvar : 0 < wVar s q g)
    (htrans : transmissionTerm s q w g g' = 0) :
    0 < traitChange s q w g g' ↔ -β₁ < relatedness s q g y * β₂ := by
  have h := hamilton_genotypic_identity (g' := g') hq hq0 hLS hw.ne' hvar.ne'
  rw [htrans, add_zero] at h
  constructor
  · intro hΔ
    have : 0 < wVar s q g * (relatedness s q g y * β₂ - -β₁) := h ▸ mul_pos hw hΔ
    have := (pos_iff_pos_of_mul_pos this).mp hvar
    linarith
  · intro hr
    have : 0 < wMean s q w * traitChange s q w g g' := h ▸ mul_pos hvar (by linarith)
    exact (pos_iff_pos_of_mul_pos this).mp hw

/-- PROVED. `r · b - c` does not depend on which least-squares fit is used: any two fits
give the same value `Cov(w, g) / Var(g)`. -/
theorem hamilton_rb_sub_c_independent_of_fit {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g y : ι → ℝ} {a β₁ β₂ a' β₁' β₂' : ℝ}
    (hLS : IsLeastSquares s q w g y a β₁ β₂) (hLS' : IsLeastSquares s q w g y a' β₁' β₂')
    (hvar : wVar s q g ≠ 0) :
    relatedness s q g y * β₂ - (-β₁) = relatedness s q g y * β₂' - (-β₁') := by
  have e1 := wCov_regression_decomp hq (wCov_residual_left_eq_zero hq hq0 hLS)
  have e2 := wCov_regression_decomp hq (wCov_residual_left_eq_zero hq hq0 hLS')
  unfold relatedness
  unfold wVar at hvar ⊢
  have : β₁ * wCov s q g g + β₂ * wCov s q y g = β₁' * wCov s q g g + β₂' * wCov s q y g := by
    rw [← e1, ← e2]
  field_simp
  linarith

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
