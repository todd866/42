/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Commons.MultiplicativeLuck
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Zipf's law from random growth (stylised)

X. Gabaix (1999), "Zipf's law for cities: an explanation", *Quarterly Journal of Economics*
114(3):739–767, doi 10.1162/003355399556133. H. Kesten (1973), "Random difference equations
and renewal theory for products of random matrices", *Acta Mathematica* 131:207–248, doi 10.1007/BF02392040.

Each city's size, normalised by the total, is multiplied each period by an independent growth
factor `γ` drawn from the same distribution for every city whatever its size (Gibrat's law); a
reflecting barrier keeps sizes above a floor `s₀`. Here `γ` takes finitely many values `γ i > 0`
with probabilities `p i`.

Above the barrier (for `s ≥ s₀ · max γ`), the tail `G(s) = P(size > s)` of a stationary
distribution satisfies `G(s) = ∑ p i · G(s / γ i)`.

NAMED PREMISES (not proved here): a stationary distribution exists under the barrier, and its tail
is a power law `G(s) = C·s^(-ζ)` far above the barrier (Kesten 1973; Gabaix 1999). Normalising by
the total makes the mean growth factor `∑ p i · γ i = 1`.

## Results

* `pareto_stationary_iff`: a Pareto tail `C·s^(-ζ)` solves the stationarity equation iff
  `∑ p i · γ i ^ ζ = 1`.
* `zipf_exponent_unique`: if the mean growth factor is `1` and growth is not degenerate (some
  factor `≠ 1` has positive probability), then for `ζ > 0`, `∑ p i · γ i ^ ζ = 1` iff `ζ = 1`.
* `zipf`: under mean growth `1` and non-degenerate growth, a Pareto tail `C·s^(-ζ)`, `ζ > 0`,
  solves the stationarity equation iff `ζ = 1` (cf. Gabaix 1999). The two named premises above
  are not hypotheses of this theorem: nothing here proves that a stationary distribution exists
  or that its tail is a power law.
* `no_barrier_spreads`: without a barrier, the variance of log size grows without bound (from
  `Anthro/Commons/MultiplicativeLuck.lean`): Gibrat's law alone does not keep sizes from
  spreading.
-/

namespace Unification.Anthro.Cities.Zipf

open Finset MeasureTheory ProbabilityTheory Filter

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The `ζ`-th moment of the growth factor. -/
def moment (p γ : ι → ℝ) (ζ : ℝ) : ℝ := ∑ i, p i * γ i ^ ζ

/-- **A Pareto tail is stationary iff the `ζ`-th moment of growth is `1`.** -/
theorem pareto_stationary_iff {p γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) {C s ζ : ℝ} (hC : 0 < C)
    (hs : 0 < s) :
    ∑ i, p i * (C * (s / γ i) ^ (-ζ)) = C * s ^ (-ζ) ↔ moment p γ ζ = 1 := by
  have key : ∀ i, p i * (C * (s / γ i) ^ (-ζ)) = (C * s ^ (-ζ)) * (p i * γ i ^ ζ) := by
    intro i
    rw [Real.div_rpow hs.le (hγ i).le, Real.rpow_neg (hγ i).le]
    field_simp
  simp_rw [key, ← mul_sum]
  have hpos : 0 < C * s ^ (-ζ) := mul_pos hC (Real.rpow_pos_of_pos hs _)
  constructor
  · intro h
    have := h
    unfold moment
    nlinarith [mul_left_cancel₀ hpos.ne' (h.trans (mul_one _).symm)]
  · intro h
    unfold moment at h
    rw [h, mul_one]

/-- Bernoulli above `1`, with equality allowed at `γ = 1`. -/
theorem bernoulli_ge {γ ζ : ℝ} (hγ : 0 < γ) (hζ : 1 < ζ) : 1 + ζ * (γ - 1) ≤ γ ^ ζ := by
  by_cases h1 : γ = 1
  · subst h1; simp
  · have := one_add_mul_self_lt_rpow_one_add (s := γ - 1) (by linarith) (sub_ne_zero.2 h1) hζ
    rw [show 1 + (γ - 1) = γ by ring] at this
    exact this.le

theorem bernoulli_le {γ ζ : ℝ} (hγ : 0 < γ) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) :
    γ ^ ζ ≤ 1 + ζ * (γ - 1) := by
  have := rpow_one_add_le_one_add_mul_self (s := γ - 1) (by linarith) hζ0.le hζ1.le
  rwa [show 1 + (γ - 1) = γ by ring] at this

/-- **The exponent is exactly one.** -/
theorem zipf_exponent_unique {p γ : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hγ : ∀ i, 0 < γ i) (hmean : ∑ i, p i * γ i = 1) (hdeg : ∃ i, 0 < p i ∧ γ i ≠ 1)
    {ζ : ℝ} (hζ : 0 < ζ) : moment p γ ζ = 1 ↔ ζ = 1 := by
  have lin : ∑ i, p i * (1 + ζ * (γ i - 1)) = 1 := by
    have : ∀ i, p i * (1 + ζ * (γ i - 1)) = (1 - ζ) * p i + ζ * (p i * γ i) := fun i => by ring
    simp_rw [this, sum_add_distrib, ← mul_sum, hsum, hmean]; ring
  obtain ⟨i₀, hp₀, hγ₀⟩ := hdeg
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : moment p γ ζ < 1 := by
        rw [← lin]
        apply sum_lt_sum
        · intro i _
          exact mul_le_mul_of_nonneg_left (bernoulli_le (hγ i) hζ hlt) (hp i)
        · refine ⟨i₀, mem_univ _, mul_lt_mul_of_pos_left ?_ hp₀⟩
          have := rpow_one_add_lt_one_add_mul_self (s := γ i₀ - 1) (by linarith [hγ i₀])
            (sub_ne_zero.2 hγ₀) hζ hlt
          rwa [show 1 + (γ i₀ - 1) = γ i₀ by ring] at this
      linarith
    · have : 1 < moment p γ ζ := by
        rw [← lin]
        apply sum_lt_sum
        · intro i _
          exact mul_le_mul_of_nonneg_left (bernoulli_ge (hγ i) hgt) (hp i)
        · refine ⟨i₀, mem_univ _, mul_lt_mul_of_pos_left ?_ hp₀⟩
          have := one_add_mul_self_lt_rpow_one_add (s := γ i₀ - 1) (by linarith [hγ i₀])
            (sub_ne_zero.2 hγ₀) hgt
          rwa [show 1 + (γ i₀ - 1) = γ i₀ by ring] at this
      linarith
  · rintro rfl
    unfold moment
    simp_rw [Real.rpow_one]
    exact hmean

/-- **The Zipf exponent** (cf. Gabaix 1999): with mean growth `1` and non-degenerate growth, a
Pareto tail `C·s^(-ζ)`, `ζ > 0`, solves the stationarity equation iff `ζ = 1`. Existence of a
stationary distribution and the power-law form of its tail are named premises, not hypotheses
used here. -/
theorem zipf {p γ : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) (hγ : ∀ i, 0 < γ i)
    (hmean : ∑ i, p i * γ i = 1) (hdeg : ∃ i, 0 < p i ∧ γ i ≠ 1) {C s ζ : ℝ} (hC : 0 < C)
    (hs : 0 < s) (hζ : 0 < ζ) :
    ∑ i, p i * (C * (s / γ i) ^ (-ζ)) = C * s ^ (-ζ) ↔ ζ = 1 := by
  rw [pareto_stationary_iff hγ hC hs, zipf_exponent_unique hp hsum hγ hmean hdeg hζ]

/-- Witness: growth `1/2` or `3/2` with equal chance meets every hypothesis of
`zipf_exponent_unique`. -/
theorem witness :
    (∀ i : Fin 2, (0 : ℝ) ≤ ![1/2, 1/2] i) ∧ (∑ i : Fin 2, ![1/2, 1/2] i = (1 : ℝ)) ∧
      (∀ i : Fin 2, (0 : ℝ) < ![1/2, 3/2] i) ∧
      (∑ i : Fin 2, ![1/2, 1/2] i * ![1/2, 3/2] i = (1 : ℝ)) ∧
      ∃ i : Fin 2, (0 : ℝ) < ![1/2, 1/2] i ∧ ![1/2, 3/2] i ≠ (1 : ℝ) := by
  refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]; norm_num, fun i => ?_,
    by simp [Fin.sum_univ_two]; norm_num, 0, by simp, by simp⟩ <;> fin_cases i <;> simp

/-- **Without a barrier, log size spreads without bound** (Gibrat's law alone): a restatement of
`MultiplicativeLuck.log_wealth_variance_unbounded` for city sizes. -/
theorem no_barrier_spreads {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {s₀ : ℝ} (hs₀ : 0 < s₀) {R : ℕ → Ω → ℝ} (hR : ∀ t ω, 0 < R t ω)
    (hL2 : ∀ t, MemLp (fun ω => Real.log (R t ω)) 2 P)
    (hind : Pairwise fun t t' =>
      IndepFun (fun ω => Real.log (R t ω)) (fun ω => Real.log (R t' ω)) P)
    {σ2 : ℝ} (hσ : 0 < σ2) (hvar : ∀ t, variance (fun ω => Real.log (R t ω)) P = σ2) :
    Tendsto (fun t : ℕ => variance (fun ω => Real.log (s₀ * ∏ u ∈ range t, R u ω)) P)
      atTop atTop :=
  Unification.Anthro.Commons.MultiplicativeLuck.log_wealth_variance_unbounded hs₀ hR hL2 hind hσ
    hvar

end

end Unification.Anthro.Cities.Zipf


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
