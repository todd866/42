/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic

/-!
# Redistributive chiefdoms: when is a central redistributor worth his share?

M. D. Sahlins (1963), "Poor man, rich man, big-man, chief: political types in Melanesia and
Polynesia", *Comparative Studies in Society and History* 5(3):285–303, doi 10.1017/S0010417500001729. A central
person (a big-man, a chief) collects the harvests of `n` households, keeps a share `s`, and
hands the rest back in equal parts. Each household then receives
`Y = (1 - s)·(X₁ + ⋯ + Xₙ)/n` instead of its own harvest `Xᵢ`.

## Results

* `pooled_mean`, `pooled_variance`: for `n > 0` harvests in `L²`, each of mean `μ` (and, for
  the variance, pairwise independent with variance `σ²`), the payout has mean `(1-s)·μ` and
  variance `(1-s)²·σ²/n`. Proved for this payout from linearity of the integral and the variance
  of a sum of pairwise independent variables; no distributional assumption beyond those
  moments.
* Valuation: each household ranks risky incomes by the certainty equivalent
  `mean - (ρ/2)·variance` (`ρ > 0` measures risk aversion). This is exact for constant absolute
  risk aversion with normally distributed income and a second-order approximation for other
  concave utilities; here it is a NAMED PREMISE (`certEquiv`).
* `redistribution_preferred_iff`, `harvest_preferred_iff` (the same, over the harvests): the redistributor is preferred to autarky iff
  `(ρ/2)·σ²·(1 - (1-s)²/n) > s·μ`: the value of the variance removed exceeds the mean income the
  redistributor keeps.
* `risk_neutral_never`: with `ρ = 0` and `s·μ > 0` it is never preferred: the case rests on
  concavity.
* `free_pooling_preferred`: with `s = 0`, `n ≥ 2`, `ρ > 0`, `σ² > 0` it always is.
* `preferred_share_bound`: with `ρ ≥ 0` and `σ² ≥ 0`, whatever `n`, a preferred share satisfies
  `s·μ < (ρ/2)·σ²`
  (the redistributor can never keep more than the whole risk premium of autarky).
-/

namespace Unification.Anthro.Legibility.BigMan

open Finset MeasureTheory ProbabilityTheory

noncomputable section

/-! ## Moments of the payout -/

section Moments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}

/-- A household's payout under redistribution. -/
def payout (s : ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ := (1 - s) / n * ∑ j, X j ω

theorem pooled_mean (hn : 0 < n) {s μ : ℝ} {X : Fin n → Ω → ℝ} (hL2 : ∀ j, MemLp (X j) 2 P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = μ) :
    ∫ ω, payout s X ω ∂P = (1 - s) * μ := by
  unfold payout
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (hL2 j).integrable one_le_two]
  simp only [hmean, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

omit [IsProbabilityMeasure P] in
theorem pooled_variance [IsFiniteMeasure P] (hn : 0 < n) {s σ2 : ℝ} {X : Fin n → Ω → ℝ}
    (hL2 : ∀ j, MemLp (X j) 2 P) (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hvar : ∀ j, variance (X j) P = σ2) :
    variance (payout s X) P = (1 - s) ^ 2 * σ2 / n := by
  have hfun : payout s X = fun ω => (1 - s) / n * (∑ j, X j) ω := by
    funext ω; simp [payout, Finset.sum_apply]
  rw [hfun, variance_const_mul,
    IndepFun.variance_sum (fun j _ => hL2 j) (fun i _ j _ hij => hind hij)]
  simp only [hvar, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Moments

/-! ## Valuation -/

/-- Certainty equivalent of an income with mean `m` and variance `v` at risk aversion `ρ`
(NAMED PREMISE: mean-variance ranking). -/
def certEquiv (ρ m v : ℝ) : ℝ := m - ρ / 2 * v

/-- Preferred to autarky: the payout's certainty equivalent beats the household's own harvest's. -/
def Preferred (ρ μ σ2 s : ℝ) (n : ℕ) : Prop :=
  certEquiv ρ μ σ2 < certEquiv ρ ((1 - s) * μ) ((1 - s) ^ 2 * σ2 / n)

/-- **When a redistributor is worth his share.** -/
theorem redistribution_preferred_iff {ρ μ σ2 s : ℝ} {n : ℕ} :
    Preferred ρ μ σ2 s n ↔ s * μ < ρ / 2 * σ2 * (1 - (1 - s) ^ 2 / n) := by
  unfold Preferred certEquiv
  constructor <;> intro h
  · have : ρ / 2 * σ2 * (1 - (1 - s) ^ 2 / n) = ρ / 2 * σ2 - ρ / 2 * ((1 - s) ^ 2 * σ2 / n) := by
      ring
    rw [this]; linarith
  · have : ρ / 2 * σ2 * (1 - (1 - s) ^ 2 / n) = ρ / 2 * σ2 - ρ / 2 * ((1 - s) ^ 2 * σ2 / n) := by
      ring
    rw [this] at h; linarith

/-- **The same condition, stated over the harvests themselves.** With harvests in `L²`, pairwise
independent, each of mean `μ` and variance `σ²`, a household's own harvest `X i` has a lower
certainty equivalent than its payout iff `s·μ < (ρ/2)·σ²·(1 - (1-s)²/n)`. -/
theorem harvest_preferred_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {ρ s μ σ2 : ℝ} {X : Fin n → Ω → ℝ}
    (hL2 : ∀ j, MemLp (X j) 2 P) (hind : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hmean : ∀ j, ∫ ω, X j ω ∂P = μ) (hvar : ∀ j, variance (X j) P = σ2) (i : Fin n) :
    certEquiv ρ (∫ ω, X i ω ∂P) (variance (X i) P) <
        certEquiv ρ (∫ ω, payout s X ω ∂P) (variance (payout s X) P) ↔
      s * μ < ρ / 2 * σ2 * (1 - (1 - s) ^ 2 / n) := by
  rw [hmean, hvar, pooled_mean hn hL2 hmean, pooled_variance hn hL2 hind hvar]
  exact redistribution_preferred_iff

/-- **Without concavity, never**: risk-neutral households (`ρ = 0`) never prefer a redistributor
who keeps a positive share of a positive mean. -/
theorem risk_neutral_never {μ σ2 s : ℝ} {n : ℕ} (h : 0 < s * μ) : ¬ Preferred 0 μ σ2 s n := by
  rw [redistribution_preferred_iff]
  simp only [zero_div, zero_mul, not_lt]
  exact h.le

/-- **Free pooling is always preferred** by risk-averse households when harvests vary. -/
theorem free_pooling_preferred {ρ μ σ2 : ℝ} {n : ℕ} (hρ : 0 < ρ) (hσ : 0 < σ2) (hn : 2 ≤ n) :
    Preferred ρ μ σ2 0 n := by
  rw [redistribution_preferred_iff]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (1 - (0 : ℝ)) ^ 2 / n < 1 := by
    rw [div_lt_one (by linarith)]; norm_num; linarith
  have : 0 < ρ / 2 * σ2 * (1 - (1 - (0 : ℝ)) ^ 2 / n) := by
    apply mul_pos (by positivity); linarith
  simpa using this

/-- **The take is capped by the risk premium of autarky**: if the redistributor is preferred
(`σ² ≥ 0`, `ρ ≥ 0`), then `s·μ < (ρ/2)·σ²`. -/
theorem preferred_share_bound {ρ μ σ2 s : ℝ} {n : ℕ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ2)
    (h : Preferred ρ μ σ2 s n) : s * μ < ρ / 2 * σ2 := by
  rw [redistribution_preferred_iff] at h
  have : 0 ≤ ρ / 2 * σ2 * ((1 - s) ^ 2 / n) := by positivity
  nlinarith

/-- Witness: mean 10, variance 20, risk aversion 1/2, ten households, share 1/10: preferred
(`1 < 5·(1 - 0.081) = 4.595`). -/
theorem witness : Preferred (1/2) 10 20 (1/10) 10 := by
  rw [redistribution_preferred_iff]
  norm_num

end

end Unification.Anthro.Legibility.BigMan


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
