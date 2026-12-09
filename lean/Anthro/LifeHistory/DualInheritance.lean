/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.Hamilton
import Mathlib.Analysis.SpecificLimits.Basic
import Unification.Spine.AffineRecursion

/-!
# Two-channel (gene–culture) inheritance

A finite population `s` with frequency weights `q` (`q ≥ 0`, `∑ q = 1`). Each individual `i`
has fitness `w i`, a genetic value `g i` and a cultural value `c i`; the phenotype is
`z = g + c`. Offspring of `i` have mean genetic value `g' i` (genetic channel) and mean
cultural value `c' i` (cultural channel, given by a transmission rule). This is the
dual-inheritance setting of Cavalli-Sforza & Feldman (1981, *Cultural Transmission and
Evolution: A Quantitative Approach*, Princeton [verify]) and Boyd & Richerson (1985,
*Culture and the Evolutionary Process*, Chicago [verify]), written as a Price equation.

The additive form `z = g + c` is general in one sense: for any phenotype `z` and genetic
value `g`, put `c := z - g` (everything about the phenotype not carried by the genetic value).
It is special in that the cultural channel must then transmit that residual.

## Main results

* `price_two_channel` (PROVED, exact; a corollary of Price 1970): `w̄ Δz̄ = Cov(w, g) + Cov(w, c) + E[w(g' - g)] +
  E[w(c' - c)]`: selection and transmission, each split into a genetic and a cultural part.
* `phenotype_change_genic_identity` (PROVED, exact): with any least-squares fit of fitness on
  own and partner genetic value, `w̄ Δz̄ = Var(g)(r b - c) + E[w(g' - g)] + R_c`, where
  `R_c = Cov(w, c) + E[w(c' - c)]` is the cultural response.
* `genic_prediction_exact_iff`: the gene-level Hamilton quantity is the phenotypic response
  iff `R_c = 0`; `genic_direction_of_no_cultural_response`: then `Δz̄ > 0 ↔ r b > c`;
  `sign_robust_iff`: a term predicts the sign of `G + R` for every `G` iff `R = 0`.
* `queller_premise_phenotype_iff` (PROVED): for the phenotype, Queller's premise
  `Cov(residual, z) = 0` holds iff `Cov(residual, c) = 0`; `wCov_culture_decomp` splits
  `Cov(w, c)` into the parts predicted through the genetic regressors plus `Cov(residual, c)`.
  So culture is exactly the channel through which the premise fails for the phenotype.
* `reversal_iff`, `exists_rule_against_genes` (PROVED): under the affine cultural rule
  `c' = v c + o M + δ` (vertical weight `v`, oblique weight `o` on a model value `M`,
  systematic bias `δ`), mean phenotype falls iff
  `v c̄_w + o M + δ < c̄ - Cov(w, g)/w̄`; for every population and every genetic gradient and
  every `o > 0` such a model value exists, including when mean genetic value rises.
* `cultural_mean_update`, `iterate_closed_form`, `tendsto_stationary`, `stationary_eq_model`
  (PROVED / CONDITIONAL): a cultural rule with fidelity `φ`, vertical `v`, conformist `κ`,
  prestige `p` (model value `P`) and bias `δ` gives a linear recursion for the mean cultural
  value; with constant selection differential on culture (NAMED PREMISE) it converges to an
  explicit stationary mean, equal to `P` under perfect fidelity, no bias, no selection on
  culture and any positive prestige weight.
-/

namespace Anthro.LifeHistory.DualInheritance

open Finset Filter Topology Unification.Anthro.Price Anthro.LifeHistory.Hamilton

noncomputable section

variable {ι : Type*}

/-- DEFINITION. Phenotype as genetic plus cultural value. -/
def phenotype (g c : ι → ℝ) : ι → ℝ := fun i => g i + c i

/-- DEFINITION. Cultural response: selection on the cultural value plus its transmission
term, `R_c = Cov(w, c) + E[w(c' - c)]`. -/
def culturalResponse (s : Finset ι) (q w c c' : ι → ℝ) : ℝ :=
  wCov s q w c + transmissionTerm s q w c c'

/-- Proof: the general lemma `Unification.Anthro.Price.wCov_add_right` in the upstream package `whole`. -/
lemma wCov_add_right {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1) (f g h : ι → ℝ) :
    wCov s q f (fun i => g i + h i) = wCov s q f g + wCov s q f h :=
  Unification.Anthro.Price.wCov_add_right hq f g h

lemma transmissionTerm_add (s : Finset ι) (q w g c g' c' : ι → ℝ) :
    transmissionTerm s q w (phenotype g c) (phenotype g' c') =
      transmissionTerm s q w g g' + transmissionTerm s q w c c' := by
  unfold transmissionTerm phenotype
  rw [← wMean_add]
  unfold wMean
  exact sum_congr rfl fun i _ => by ring

/-- PROVED. Mean phenotypic change is the sum of mean genetic and mean cultural change. -/
theorem traitChange_add (s : Finset ι) (q w g c g' c' : ι → ℝ) :
    traitChange s q w (phenotype g c) (phenotype g' c') =
      traitChange s q w g g' + traitChange s q w c c' := by
  unfold traitChange descendantMean phenotype
  have : wMean s q (fun i => w i * (g' i + c' i)) =
      wMean s q (fun i => w i * g' i) + wMean s q (fun i => w i * c' i) := by
    rw [← wMean_add]; unfold wMean; exact sum_congr rfl fun i _ => by ring
  rw [this, wMean_add, add_div]
  ring

/-- PROVED (corollary of Price 1970). Exact two-channel Price equation:
`w̄ Δz̄ = Cov(w, g) + Cov(w, c) + E[w(g' - g)] + E[w(c' - c)]`. -/
theorem price_two_channel {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (g c g' c' : ι → ℝ) :
    wMean s q w * traitChange s q w (phenotype g c) (phenotype g' c') =
      wCov s q w g + wCov s q w c +
        (transmissionTerm s q w g g' + transmissionTerm s q w c c') := by
  rw [price_equation hq hw, transmissionTerm_add]
  unfold phenotype
  rw [Unification.Anthro.Price.wCov_add_right hq]

/-- PROVED. Divided form: `Δz̄ = Cov(w,g)/w̄ + E[w(g'-g)]/w̄ + Cov(w,c)/w̄ + E[w(c'-c)]/w̄`,
genetic change plus cultural change. -/
theorem price_two_channel_div {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (g c g' c' : ι → ℝ) :
    traitChange s q w (phenotype g c) (phenotype g' c') =
      (wCov s q w g / wMean s q w + transmissionTerm s q w g g' / wMean s q w) +
        (wCov s q w c / wMean s q w + transmissionTerm s q w c c' / wMean s q w) := by
  rw [traitChange_add, price_equation_div hq hw, price_equation_div hq hw]

/-- PROVED (exact). For any least-squares fit `(a, β₁, β₂)` of fitness on own genetic value
`g` and partner genetic value `y`, with `c_H = -β₁`, `b = β₂`, `r = Cov(y,g)/Var(g)`:
`w̄ Δz̄ = Var(g)(r b - c_H) + E[w(g' - g)] + R_c`. -/
theorem phenotype_change_genic_identity {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g c y g' c' : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q w g y a β₁ β₂)
    (hw : wMean s q w ≠ 0) (hvar : wVar s q g ≠ 0) :
    wMean s q w * traitChange s q w (phenotype g c) (phenotype g' c') =
      wVar s q g * (relatedness s q g y * β₂ - (-β₁)) + transmissionTerm s q w g g' +
        culturalResponse s q w c c' := by
  rw [traitChange_add, mul_add,
    hamilton_genotypic_identity (g' := g') hq hq0 hLS hw hvar, price_equation hq hw]
  rfl

/-- PROVED. The gene-level Hamilton quantity (plus genetic transmission) equals the
phenotypic response iff the cultural response vanishes. -/
theorem genic_prediction_exact_iff {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g c y g' c' : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q w g y a β₁ β₂)
    (hw : wMean s q w ≠ 0) (hvar : wVar s q g ≠ 0) :
    wMean s q w * traitChange s q w (phenotype g c) (phenotype g' c') =
        wVar s q g * (relatedness s q g y * β₂ - (-β₁)) + transmissionTerm s q w g g' ↔
      culturalResponse s q w c c' = 0 := by
  rw [phenotype_change_genic_identity (c := c) (c' := c') hq hq0 hLS hw hvar]
  constructor
  · intro h; linarith
  · intro h; rw [h, add_zero]

/-- PROVED. With no cultural response, faithful genetic transmission, `w̄ > 0` and
`Var g > 0`, mean phenotype rises iff the gene-level rule `r b > c_H` holds. -/
theorem genic_direction_of_no_cultural_response {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g c y g' c' : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q w g y a β₁ β₂)
    (hw : 0 < wMean s q w) (hvar : 0 < wVar s q g)
    (hgen : transmissionTerm s q w g g' = 0) (hcult : culturalResponse s q w c c' = 0) :
    0 < traitChange s q w (phenotype g c) (phenotype g' c') ↔
      -β₁ < relatedness s q g y * β₂ := by
  have h := phenotype_change_genic_identity (c := c) (c' := c') (g' := g') hq hq0 hLS
    hw.ne' hvar.ne'
  rw [hgen, hcult, add_zero, add_zero] at h
  constructor
  · intro hΔ
    have : 0 < wVar s q g * (relatedness s q g y * β₂ - -β₁) := h ▸ mul_pos hw hΔ
    have := (pos_iff_pos_of_mul_pos this).mp hvar
    linarith
  · intro hr
    have : 0 < wMean s q w * traitChange s q w (phenotype g c) (phenotype g' c') :=
      h ▸ mul_pos hvar (by linarith)
    exact (pos_iff_pos_of_mul_pos this).mp hw

/-- PROVED (elementary). A predictor `G` gets the sign of `G + R` right for every value
of `G` iff `R = 0`. Applied with `G` the genic term and `R` the cultural response. -/
theorem sign_robust_iff (R : ℝ) : (∀ G : ℝ, (0 < G + R ↔ 0 < G)) ↔ R = 0 := by
  constructor
  · intro h
    rcases lt_trichotomy R 0 with hR | hR | hR
    · have := (h (-R / 2)).mpr (by linarith); linarith
    · exact hR
    · have := (h (-R / 2)).mp (by linarith); linarith
  · rintro rfl G; simp

/-- PROVED. For a least-squares fit on genetic predictors, the residual's covariance with
the phenotype equals its covariance with the cultural value. -/
theorem wCov_residual_phenotype {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g c y : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q w g y a β₁ β₂) :
    wCov s q (residual w g y a β₁ β₂) (phenotype g c) =
      wCov s q (residual w g y a β₁ β₂) c := by
  unfold phenotype
  rw [Unification.Anthro.Price.wCov_add_right hq, wCov_residual_left_eq_zero hq hq0 hLS, zero_add]

/-- PROVED. Queller's premise for the phenotype (`Cov(residual, z) = 0`, the premise of
`hamilton_phenotypic` with target `z`) holds iff the residual of the genetic regression is
uncorrelated with the cultural value. -/
theorem queller_premise_phenotype_iff {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g c y : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q w g y a β₁ β₂) :
    wCov s q (residual w g y a β₁ β₂) (phenotype g c) = 0 ↔
      wCov s q (residual w g y a β₁ β₂) c = 0 := by
  rw [wCov_residual_phenotype hq hq0 hLS]

/-- PROVED. Selection on the cultural value splits into the part predicted through the
genetic regressors and the part carried by culture alone:
`Cov(w, c) = β₁ Cov(g, c) + β₂ Cov(y, c) + Cov(residual, c)`. -/
theorem wCov_culture_decomp {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    (w g c y : ι → ℝ) (a β₁ β₂ : ℝ) :
    wCov s q w c = β₁ * wCov s q g c + β₂ * wCov s q y c +
      wCov s q (residual w g y a β₁ β₂) c := by
  rw [wCov_residual hq]; ring

/-- CONDITIONAL. For a least-squares fit of fitness on own and partner genetic value
(genetic predictors, not phenotypic ones): if the residual is uncorrelated with the cultural
value (NAMED PREMISE, equivalent by `queller_premise_phenotype_iff` to
`Cov(residual, z) = 0`), own genetic value covaries positively with the phenotype, `w̄ > 0`
and `E[w(z' - z)] = 0` (genetic plus cultural transmission), then mean phenotype rises iff
`r_z b > c_H` with `r_z = Cov(y, z)/Cov(g, z)`. This is not Queller's phenotypic rule, which
regresses on phenotypes and concludes about mean genetic value. -/
theorem phenotype_hamilton_of_cultural_premise {s : Finset ι} {q : ι → ℝ}
    (hq : ∑ i ∈ s, q i = 1) (hq0 : ∀ i ∈ s, 0 ≤ q i)
    {w g c y g' c' : ι → ℝ} {a β₁ β₂ : ℝ} (hLS : IsLeastSquares s q w g y a β₁ β₂)
    (hres : wCov s q (residual w g y a β₁ β₂) c = 0)
    (hgz : 0 < wCov s q g (phenotype g c)) (hw : 0 < wMean s q w)
    (htrans : transmissionTerm s q w (phenotype g c) (phenotype g' c') = 0) :
    0 < traitChange s q w (phenotype g c) (phenotype g' c') ↔
      -β₁ < (wCov s q y (phenotype g c) / wCov s q g (phenotype g c)) * β₂ :=
  hamilton_phenotypic hq ((queller_premise_phenotype_iff hq hq0 hLS).mpr hres) hgz hw htrans

/-! ## An affine cultural rule: culture carrying the phenotype against the genes -/

lemma wMean_w_affine (s : Finset ι) (q w c : ι → ℝ) (A B : ℝ) :
    wMean s q (fun i => w i * (A * c i + B)) =
      A * wMean s q (fun i => w i * c i) + B * wMean s q w := by
  unfold wMean
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- DEFINITION. Affine cultural transmission: offspring of `i` take weight `v` from the
parent's cultural value, weight `o` from a model value `M` (oblique or horizontal), plus a
systematic bias `δ`. -/
def affineRule (v o M δ : ℝ) (c : ι → ℝ) : ι → ℝ := fun i => v * c i + o * M + δ

/-- PROVED. Mean cultural change under the affine rule: `Δc̄ = v c̄_w + o M + δ - c̄`, where
`c̄_w` is the fitness-weighted mean of parental cultural values. -/
theorem traitChange_affineRule {s : Finset ι} {q : ι → ℝ}
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (c : ι → ℝ) (v o M δ : ℝ) :
    traitChange s q w c (affineRule v o M δ c) =
      v * descendantMean s q w c + o * M + δ - wMean s q c := by
  unfold traitChange descendantMean affineRule
  have : wMean s q (fun i => w i * (v * c i + o * M + δ)) =
      v * wMean s q (fun i => w i * c i) + (o * M + δ) * wMean s q w := by
    rw [← wMean_w_affine]
    exact congrArg _ (funext fun i => by ring)
  rw [this]
  field_simp
  ring

/-- PROVED. Exact reversal condition. With faithful genetic transmission and the affine
cultural rule, mean phenotype falls iff `v c̄_w + o M + δ < c̄ - Cov(w, g)/w̄`. -/
theorem reversal_iff {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (g c : ι → ℝ) (v o M δ : ℝ) :
    traitChange s q w (phenotype g c) (phenotype g (affineRule v o M δ c)) < 0 ↔
      v * descendantMean s q w c + o * M + δ < wMean s q c - wCov s q w g / wMean s q w := by
  rw [traitChange_add, traitChange_affineRule hw, price_equation_div hq hw,
    transmissionTerm_faithful, zero_div, add_zero]
  constructor <;> intro h <;> linarith

/-- PROVED. For every population (`w̄ > 0`), every genetic gradient and every vertical
weight, bias and positive oblique weight `o`, there is a model value `M` under which mean
phenotype falls; if selection favours the genetic value (`Cov(w, g) > 0`), mean genetic value
rises in the same generation. The phenotype moves against the genic prediction. -/
theorem exists_rule_against_genes {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w : ι → ℝ} (hw : 0 < wMean s q w) (g c : ι → ℝ) (v δ : ℝ) {o : ℝ} (ho : 0 < o)
    (hsel : 0 < wCov s q w g) :
    ∃ M : ℝ, 0 < traitChange s q w g g ∧
      traitChange s q w (phenotype g c) (phenotype g (affineRule v o M δ c)) < 0 := by
  set K := wMean s q c - wCov s q w g / wMean s q w - v * descendantMean s q w c - δ
  refine ⟨(K - 1) / o, ?_, ?_⟩
  · rw [price_equation_div hq hw.ne', transmissionTerm_faithful, zero_div, add_zero]
    exact div_pos hsel hw
  · rw [reversal_iff hq hw.ne']
    have : o * ((K - 1) / o) = K - 1 := by field_simp
    rw [this]
    simp only [K]
    linarith

/-- PROVED. Pure oblique copying of the cultural value of index `j` (`v = 0`, `o = 1`,
`δ = 0`, `M = c j`; `j` need not be in `s`; despite the name this is not a model of prestige
bias) reverses the phenotype iff
`c j < c̄ - Cov(w, g)/w̄`: the model's cultural value lies further below the mean than the
genetic response. -/
theorem prestige_reversal_iff {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (g c : ι → ℝ) (j : ι) :
    traitChange s q w (phenotype g c) (phenotype g (affineRule 0 1 (c j) 0 c)) < 0 ↔
      c j < wMean s q c - wCov s q w g / wMean s q w := by
  rw [reversal_iff hq hw]
  constructor <;> intro h <;> linarith

/-! ## Fidelity, conformity and prestige: the stationary mean cultural value -/

/-- DEFINITION. A linear cultural rule with fidelity `φ`, vertical weight `v`, conformist
weight `κ` (on the population mean), prestige weight `p` on a model value `P`, and bias
`δ`: `c' i = φ (v c i + κ c̄ + p P) + δ`. Genetic transmission is not touched. -/
def linearRule (s : Finset ι) (q : ι → ℝ) (φ v κ p P δ : ℝ) (c : ι → ℝ) : ι → ℝ :=
  fun i => φ * (v * c i + κ * wMean s q c + p * P) + δ

/-- DEFINITION. One-generation map on the mean cultural value, given the selection
differential `S` on culture. -/
def meanStep (φ v κ p P δ S : ℝ) (x : ℝ) : ℝ := φ * (v * (x + S) + κ * x + p * P) + δ

/-- PROVED. The offspring mean cultural value under `linearRule` is `meanStep` applied to the
parental mean, with selection differential `S = Cov(w, c)/w̄`. -/
theorem cultural_mean_update {s : Finset ι} {q : ι → ℝ} (hq : ∑ i ∈ s, q i = 1)
    {w : ι → ℝ} (hw : wMean s q w ≠ 0) (c : ι → ℝ) (φ v κ p P δ : ℝ) :
    descendantMean s q w (linearRule s q φ v κ p P δ c) =
      meanStep φ v κ p P δ (wCov s q w c / wMean s q w) (wMean s q c) := by
  have hdm : descendantMean s q w c = wMean s q c + wCov s q w c / wMean s q w := by
    unfold descendantMean
    rw [wCov_eq_mean_mul_sub hq]
    field_simp
    ring
  have : descendantMean s q w (linearRule s q φ v κ p P δ c) =
      φ * (v * descendantMean s q w c + κ * wMean s q c + p * P) + δ := by
    unfold descendantMean linearRule
    have e : wMean s q (fun i => w i * (φ * (v * c i + κ * wMean s q c + p * P) + δ)) =
        φ * v * wMean s q (fun i => w i * c i) +
          (φ * (κ * wMean s q c + p * P) + δ) * wMean s q w := by
      rw [← wMean_w_affine]
      exact congrArg _ (funext fun i => by ring)
    rw [e]
    field_simp
    ring
  rw [this, hdm]
  unfold meanStep
  ring

/-- DEFINITION. The stationary mean cultural value when the weights sum to one:
`x* = (φ (v S + p P) + δ) / (1 - φ (1 - p))`. -/
def stationary (φ v p P δ S : ℝ) : ℝ := (φ * (v * S + p * P) + δ) / (1 - φ * (1 - p))

lemma meanStep_affine {φ v κ p P δ S : ℝ} (hsum : v + κ + p = 1) (x : ℝ) :
    meanStep φ v κ p P δ S x = φ * (1 - p) * x + (φ * (v * S + p * P) + δ) := by
  unfold meanStep
  have : κ = 1 - p - v := by linarith
  subst this
  ring

/-- CONDITIONAL (constant `S` across generations, a NAMED PREMISE). Closed form. With
weights summing to one and `φ (1 - p) ≠ 1`, after `t`
generations (constant `S`) the mean cultural value is
`x* + (φ (1 - p))^t (x₀ - x*)`.
Proof: the general lemma `Unification.Spine.AffineRecursion.affineStep_iterate_eq` in the upstream package `whole`. -/
theorem iterate_closed_form {φ v κ p P δ S : ℝ} (hsum : v + κ + p = 1)
    (ha : φ * (1 - p) ≠ 1) (x₀ : ℝ) (t : ℕ) :
    (meanStep φ v κ p P δ S)^[t] x₀ =
      stationary φ v p P δ S + (φ * (1 - p)) ^ t * (x₀ - stationary φ v p P δ S) := by
  have hstep : meanStep φ v κ p P δ S =
      Unification.Spine.AffineRecursion.affineStep (φ * (1 - p)) (φ * (v * S + p * P) + δ) :=
    funext (meanStep_affine hsum)
  rw [hstep]
  exact Unification.Spine.AffineRecursion.affineStep_iterate_eq ha (φ * (v * S + p * P) + δ) x₀ t

/-- CONDITIONAL (constant `S`). The stationary value is the unique fixed point of the mean
map.
Proof: the general lemma `Unification.Spine.AffineRecursion.affineStep_fixed_iff` in the upstream package `whole`. -/
theorem stationary_unique_fixed {φ v κ p P δ S : ℝ} (hsum : v + κ + p = 1)
    (ha : φ * (1 - p) ≠ 1) (x : ℝ) :
    meanStep φ v κ p P δ S x = x ↔ x = stationary φ v p P δ S := by
  rw [meanStep_affine hsum]
  exact Unification.Spine.AffineRecursion.affineStep_fixed_iff ha (φ * (v * S + p * P) + δ) x

/-- PROVED. With fidelity `0 ≤ φ ≤ 1`, prestige weight `0 ≤ p ≤ 1`, and either imperfect
fidelity or positive prestige weight, `0 ≤ φ (1 - p) < 1`. -/
lemma contraction_of {φ p : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hlt : φ < 1 ∨ 0 < p) : 0 ≤ φ * (1 - p) ∧ φ * (1 - p) < 1 := by
  refine ⟨mul_nonneg hφ0 (by linarith), ?_⟩
  rcases hlt with h | h
  · nlinarith
  · nlinarith

/-- CONDITIONAL (NAMED PREMISE: the selection differential `S` on culture is the same in
every generation; `S = 0` when culture is not under selection). Under fidelity `φ ∈ [0, 1]`,
weights `v, κ, p` summing to one with `p ∈ [0, 1]`, and either `φ < 1` or `p > 0`, the mean
cultural value converges to the stationary value from any start.
Proof: the general lemma `Unification.Spine.AffineRecursion.affineStep_tendsto` in the upstream package `whole`. -/
theorem tendsto_stationary {φ v κ p P δ S : ℝ} (hsum : v + κ + p = 1)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hlt : φ < 1 ∨ 0 < p)
    (x₀ : ℝ) :
    Tendsto (fun t : ℕ => (meanStep φ v κ p P δ S)^[t] x₀) atTop
      (𝓝 (stationary φ v p P δ S)) := by
  obtain ⟨ha0, ha1⟩ := contraction_of hφ0 hφ1 hp0 hp1 hlt
  have hstep : meanStep φ v κ p P δ S =
      Unification.Spine.AffineRecursion.affineStep (φ * (1 - p)) (φ * (v * S + p * P) + δ) :=
    funext (meanStep_affine hsum)
  rw [hstep]
  exact Unification.Spine.AffineRecursion.affineStep_tendsto
    (by rw [abs_of_nonneg ha0]; exact ha1) (φ * (v * S + p * P) + δ) x₀

/-- PROVED. Perfect fidelity, no bias and no selection on culture: with any positive
prestige weight the stationary mean cultural value is the model's value `P`, whatever the
vertical and conformist weights. -/
theorem stationary_eq_model {v p P : ℝ} (hp : 0 < p) :
    stationary 1 v p P 0 0 = P := by
  unfold stationary
  have h : (1 : ℝ) - 1 * (1 - p) = p := by ring
  rw [h, div_eq_iff hp.ne']
  ring

/-- CONDITIONAL (constant `S`). Without prestige (`p = 0`), with perfect fidelity and
`v + κ = 1`, the mean cultural value after `t` generations is `x₀ + t (v S + δ)`: every start
is fixed if `v S + δ = 0`, and there is no fixed point otherwise.
Proof: the general lemma `Unification.Spine.AffineRecursion.affineStep_one_iterate` in the upstream package `whole`. -/
theorem no_prestige_drift {v κ δ S P : ℝ} (hsum : v + κ = 1) (x₀ : ℝ) (t : ℕ) :
    (meanStep 1 v κ 0 P δ S)^[t] x₀ = x₀ + t * (v * S + δ) := by
  have hstep : meanStep 1 v κ 0 P δ S =
      Unification.Spine.AffineRecursion.affineStep 1 (v * S + δ) := by
    funext x
    rw [meanStep_affine (by linarith : v + κ + 0 = 1)]
    unfold Unification.Spine.AffineRecursion.affineStep
    ring
  rw [hstep]
  exact Unification.Spine.AffineRecursion.affineStep_one_iterate (v * S + δ) x₀ t

end

end Anthro.LifeHistory.DualInheritance
