/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.Nested
import Unification.Anthro.ErrorManagement
import Unification.Anthro.Badge

/-!
# Dimension-Limited Readout and the Cost of Banning Noticing

An agent reads the world through `d` features on data where an abstract group label
correlates with an outcome. Groups enter only as abstract partition cells (`Finpartition`
from `Unification.Anthro.Nested`) or an abstract binary/scalar feature slot with parameters:
intrinsic individual dimensionality `D`, total outcome spread `σy` (with within-group
spread `σw` satisfying `σw² = (1 - ρ²) σy²`), and group/outcome correlation `ρ`.

## Main results

1. **Finite-population group-verdict law** (`group_verdict_mse_decomposition`,
   `group_verdict_mse_ge_withinVar`, `variance_decomposition`,
   `ban_group_label_raises_mse`, `refinement_lowers_withinVar`):
   over any finite population partitioned by `P : Finpartition s`, every predictor that
   factors through `P` (a group-level verdict) has individual-level MSE at least the
   within-group variance `withinVar P μ y`, attained by the cell means. Refining the
   partition (`P ≤ Q`) weakly lowers within-group spread. Forbidding the group label
   raises MSE relative to the optimal group-level verdict by at least `betweenVar P μ y`.
2. **Dimension-limited readout theorem** (`dimension_limited_readout_lower_bound`,
   `low_dim_selects_group_verdict`, `readout_error_antitone_in_d`,
   `readout_error_strictly_falls_in_d`, `high_dim_reader_escapes_bound`):
   an agent selecting at most `d` features from the group label plus `D` orthogonal
   individual-variation coordinates satisfies the sharp lower bound
   `readoutErrorFloor D d σy ρ ≤ subsetMse D σy ρ S`. Whenever the group label carries
   more variance than a single individual coordinate (`1 < (D + 1) * ρ²`), a `d = 1`
   reader uniquely selects the group label and issues group-level verdicts with
   individual-level error equal to the full within-group spread `(1 - ρ²) σy²`. The
   error floor strictly falls as `d` grows and vanishes at `d = D + 1`, so a
   higher-dimensional reader escapes the bound.
3. **Corollary — the cost of banning noticing** (`ban_noticing_penalty_fixed_budget`,
   `ban_noticing_strict_fixed_budget`, `ban_noticing_strict_unconstrained`,
   `ban_noticing_raises_emt_cost`, `ban_noticing_lowers_accuracy`):
   forbidding the agent to observe the correlated group feature strictly increases MSE
   and strictly lowers decision accuracy (via `Unification.Anthro.ErrorManagement`) on
   every task where the feature is informative.

CONJECTURE: The empirical tendency of low-capacity automated classifiers or coarse
institutional heuristics to rely on group-correlated proxies when individual-level
features are high-dimensional may reflect this dimension-limited readout trade-off.
Any empirical identification requires measuring effective readout dimension, within-group
outcome spread, and proxy/outcome correlation in the target domain.
-/

namespace Unification.Anthro.Swarm.Readout

noncomputable section

open Finset BigOperators
open Unification.Landauer (ProbDist)
open Unification.Anthro.Nested
open Unification.Anthro.ErrorManagement

section FinitePopulation

variable {ι : Type*} [DecidableEq ι] {s : Finset ι}

/-- Population mean of individual outcome `y` under probability law `μ`. -/
def popMean (μ : ProbDist (↥s)) (y : ↥s → ℝ) : ℝ :=
  ∑ i : ↥s, μ.prob i * y i

/-- Total probability mass of group cell `g` under partition `P`. -/
def groupWeight (P : Finpartition s) (μ : ProbDist (↥s)) (g : Finset ι) : ℝ :=
  ∑ i : ↥s, if P.part (i : ι) = g then μ.prob i else 0

/-- Conditional mean of `y` on group cell `g`, defaulting to `0` on null cells. -/
def groupMean (P : Finpartition s) (μ : ProbDist (↥s)) (y : ↥s → ℝ) (g : Finset ι) : ℝ :=
  if groupWeight P μ g = 0 then 0
  else (∑ i : ↥s, if P.part (i : ι) = g then μ.prob i * y i else 0) / groupWeight P μ g

/-- The group-level verdict assigning each individual the mean outcome of its cell. -/
def groupPredictor (P : Finpartition s) (μ : ProbDist (↥s)) (y : ↥s → ℝ) (i : ↥s) : ℝ :=
  groupMean P μ y (P.part (i : ι))

/-- Expected squared error of predictor `f` against individual outcomes `y`. -/
def mse (μ : ProbDist (↥s)) (y f : ↥s → ℝ) : ℝ :=
  ∑ i : ↥s, μ.prob i * (y i - f i) ^ 2

/-- Total variance of `y` across the population. -/
def totalVar (μ : ProbDist (↥s)) (y : ↥s → ℝ) : ℝ :=
  mse μ y (fun _ => popMean μ y)

/-- Within-group spread (mean squared deviation from the group-level verdict). -/
def withinVar (P : Finpartition s) (μ : ProbDist (↥s)) (y : ↥s → ℝ) : ℝ :=
  mse μ y (groupPredictor P μ y)

/-- Between-group variance of cell means around the population mean. -/
def betweenVar (P : Finpartition s) (μ : ProbDist (↥s)) (y : ↥s → ℝ) : ℝ :=
  ∑ i : ↥s, μ.prob i * (groupPredictor P μ y i - popMean μ y) ^ 2

/-- A predictor issues group-level verdicts on `P` if it is constant on every cell. -/
def FactorsThrough (P : Finpartition s) (f : ↥s → ℝ) : Prop :=
  ∀ i j : ↥s, P.part (i : ι) = P.part (j : ι) → f i = f j

theorem groupPredictor_factorsThrough (P : Finpartition s) (μ : ProbDist (↥s))
    (y : ↥s → ℝ) : FactorsThrough P (groupPredictor P μ y) := by
  intro i j hij
  simp [groupPredictor, hij]

omit [DecidableEq ι] in
theorem mse_nonneg (μ : ProbDist (↥s)) (y f : ↥s → ℝ) : 0 ≤ mse μ y f :=
  Finset.sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)

theorem withinVar_nonneg (P : Finpartition s) (μ : ProbDist (↥s)) (y : ↥s → ℝ) :
    0 ≤ withinVar P μ y :=
  mse_nonneg μ y (groupPredictor P μ y)

theorem betweenVar_nonneg (P : Finpartition s) (μ : ProbDist (↥s)) (y : ↥s → ℝ) :
    0 ≤ betweenVar P μ y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)

private lemma groupWeight_nonneg (P : Finpartition s) (μ : ProbDist (↥s)) (g : Finset ι) :
    0 ≤ groupWeight P μ g :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> simp [μ.nonneg i]

private lemma prob_eq_zero_of_groupWeight_eq_zero (P : Finpartition s) (μ : ProbDist (↥s))
    {g : Finset ι} (hg : groupWeight P μ g = 0) {i : ↥s} (hi : P.part (i : ι) = g) :
    μ.prob i = 0 := by
  have hnn : ∀ j ∈ (Finset.univ : Finset (↥s)),
      0 ≤ (if P.part (j : ι) = g then μ.prob j else 0) :=
    fun j _ => by split_ifs <;> simp [μ.nonneg j]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hg i (Finset.mem_univ i)
  simpa [hi] using hz

private lemma sum_cell_residual_eq_zero (P : Finpartition s) (μ : ProbDist (↥s))
    (y : ↥s → ℝ) (g : Finset ι) :
    (∑ i : ↥s, if P.part (i : ι) = g then μ.prob i * (y i - groupMean P μ y g) else 0) = 0 := by
  by_cases hg : groupWeight P μ g = 0
  · apply Finset.sum_eq_zero
    intro i _
    split_ifs with hi
    · rw [prob_eq_zero_of_groupWeight_eq_zero P μ hg hi, zero_mul]
    · rfl
  · have hsplit :
        (∑ i : ↥s, if P.part (i : ι) = g then μ.prob i * (y i - groupMean P μ y g) else 0) =
          (∑ i : ↥s, if P.part (i : ι) = g then μ.prob i * y i else 0) -
            (∑ i : ↥s, if P.part (i : ι) = g then μ.prob i else 0) * groupMean P μ y g := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [hsplit]
    change (∑ i : ↥s, if P.part (i : ι) = g then μ.prob i * y i else 0) -
        groupWeight P μ g * groupMean P μ y g = 0
    unfold groupMean
    rw [ite_eq_right hg, mul_div_cancel₀ _ hg, sub_self]

/-- Within-cell residuals are orthogonal to every cell-constant function `h`. -/
theorem group_orthogonal_residual (P : Finpartition s) (μ : ProbDist (↥s))
    (y : ↥s → ℝ) {h : ↥s → ℝ} (hh : FactorsThrough P h) :
    ∑ i : ↥s, μ.prob i * (y i - groupPredictor P μ y i) * h i = 0 := by
  have hpart :
      ∑ i : ↥s, μ.prob i * (y i - groupPredictor P μ y i) * h i =
        ∑ g ∈ P.parts, ∑ i : ↥s,
          if P.part (i : ι) = g then
            μ.prob i * (y i - groupPredictor P μ y i) * h i
          else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem : P.part (i : ι) ∈ P.parts := P.part_mem.mpr i.property
    symm
    refine (Finset.sum_eq_single (P.part (i : ι)) ?_ ?_).trans ?_
    · intro g _ hne
      simp [Ne.symm hne]
    · intro hnot
      exact absurd hmem hnot
    · simp
  rw [hpart]
  apply Finset.sum_eq_zero
  intro g hg
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hg
  have hxs : x ∈ s := P.subset hg hx
  let x' : ↥s := ⟨x, hxs⟩
  have hgx : P.part (x' : ι) = g := P.part_eq_of_mem hg hx
  have hfactor :
      (∑ i : ↥s, if P.part (i : ι) = g then
          μ.prob i * (y i - groupPredictor P μ y i) * h i else 0) =
        (∑ i : ↥s, if P.part (i : ι) = g then
          μ.prob i * (y i - groupMean P μ y g) else 0) * h x' := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · have heq : h i = h x' := hh i x' (hi.trans hgx.symm)
      simp [groupPredictor, hi, heq]
    · simp
  rw [hfactor, sum_cell_residual_eq_zero, zero_mul]

/-- Exact MSE decomposition for any group-level verdict `f` factoring through `P`. -/
theorem group_verdict_mse_decomposition (P : Finpartition s) (μ : ProbDist (↥s))
    (y : ↥s → ℝ) {f : ↥s → ℝ} (hf : FactorsThrough P f) :
    mse μ y f = withinVar P μ y + ∑ i : ↥s, μ.prob i * (groupPredictor P μ y i - f i) ^ 2 := by
  have hdiff : FactorsThrough P (fun i => groupPredictor P μ y i - f i) := by
    intro i j hij
    dsimp only
    rw [groupPredictor_factorsThrough P μ y i j hij, hf i j hij]
  have horth := group_orthogonal_residual P μ y hdiff
  unfold withinVar mse
  have hexpand : ∀ i : ↥s,
      μ.prob i * (y i - f i) ^ 2 =
        μ.prob i * (y i - groupPredictor P μ y i) ^ 2 +
          μ.prob i * (groupPredictor P μ y i - f i) ^ 2 +
          2 * (μ.prob i * (y i - groupPredictor P μ y i) * (groupPredictor P μ y i - f i)) := by
    intro i
    ring
  simp_rw [hexpand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]

/-- Every group-level verdict incurs individual-level MSE at least the within-group spread. -/
theorem group_verdict_mse_ge_withinVar (P : Finpartition s) (μ : ProbDist (↥s))
    (y : ↥s → ℝ) {f : ↥s → ℝ} (hf : FactorsThrough P f) :
    withinVar P μ y ≤ mse μ y f := by
  rw [group_verdict_mse_decomposition P μ y hf]
  have hnn : 0 ≤ ∑ i : ↥s, μ.prob i * (groupPredictor P μ y i - f i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (μ.nonneg i) (sq_nonneg _)
  linarith

/-- Law of total variance on a `Finpartition`: total variance equals between-group
variance plus within-group spread. -/
theorem variance_decomposition (P : Finpartition s) (μ : ProbDist (↥s)) (y : ↥s → ℝ) :
    totalVar μ y = betweenVar P μ y + withinVar P μ y := by
  have hconst : FactorsThrough P (fun _ : ↥s => popMean μ y) := fun _ _ _ => rfl
  have h := group_verdict_mse_decomposition P μ y hconst
  unfold totalVar betweenVar at *
  linarith

/-- Any constant (group-blind) verdict `c` has MSE equal to within-group spread plus
between-group variance plus mean-bias squared. -/
theorem constant_verdict_mse_decomposition (P : Finpartition s) (μ : ProbDist (↥s))
    (y : ↥s → ℝ) (c : ℝ) :
    mse μ y (fun _ => c) = withinVar P μ y + betweenVar P μ y + (popMean μ y - c) ^ 2 := by
  have hcross : ∑ i : ↥s, μ.prob i * (y i - popMean μ y) = 0 := by
    have hsplit :
        ∑ i : ↥s, μ.prob i * (y i - popMean μ y) =
          (∑ i : ↥s, μ.prob i * y i) - (∑ i : ↥s, μ.prob i) * popMean μ y := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, μ.sum_eq_one, one_mul]
    unfold popMean
    ring
  have hconst_mse : mse μ y (fun _ => c) = totalVar μ y + (popMean μ y - c) ^ 2 := by
    unfold totalVar mse
    have hexpand : ∀ i : ↥s,
        μ.prob i * (y i - c) ^ 2 =
          μ.prob i * (y i - popMean μ y) ^ 2 +
            μ.prob i * (popMean μ y - c) ^ 2 +
            2 * (popMean μ y - c) * (μ.prob i * (y i - popMean μ y)) := by
      intro i
      ring
    simp_rw [hexpand]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, μ.sum_eq_one,
      one_mul, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  rw [hconst_mse, variance_decomposition P μ y]
  ring

/-- Banning the group label raises MSE over the optimal group-level verdict by at least
the between-group variance `betweenVar P μ y`. -/
theorem ban_group_label_raises_mse (P : Finpartition s) (μ : ProbDist (↥s))
    (y : ↥s → ℝ) (c : ℝ) :
    betweenVar P μ y ≤ mse μ y (fun _ => c) - withinVar P μ y := by
  rw [constant_verdict_mse_decomposition P μ y c]
  have hsq : 0 ≤ (popMean μ y - c) ^ 2 := sq_nonneg _
  linarith

/-- Refining a partition (`P ≤ Q` in `Unification.Anthro.Nested`) weakly lowers
within-group spread, because every `Q`-verdict is also a `P`-verdict. -/
theorem refinement_lowers_withinVar {P Q : Finpartition s} (hPQ : P ≤ Q)
    (μ : ProbDist (↥s)) (y : ↥s → ℝ) :
    withinVar P μ y ≤ withinVar Q μ y := by
  have hfac : FactorsThrough P (groupPredictor Q μ y) := by
    intro i j hij
    have hq : Q.part (i : ι) = Q.part (j : ι) :=
      (Nested.le_iff_samePart P Q).mp hPQ i i.property j j.property hij
    simp [groupPredictor, hq]
  exact group_verdict_mse_ge_withinVar P μ y hfac

end FinitePopulation

section DimensionLimitedReadout

/-- Between-group variance `ρ² σy²` induced by correlation `ρ` and total spread `σy`. -/
def betweenVariance (σy ρ : ℝ) : ℝ :=
  ρ ^ 2 * σy ^ 2

/-- Within-group spread squared `(1 - ρ²) σy²`. -/
def withinSpreadSq (σy ρ : ℝ) : ℝ :=
  (1 - ρ ^ 2) * σy ^ 2

theorem variance_split (σy ρ : ℝ) :
    betweenVariance σy ρ + withinSpreadSq σy ρ = σy ^ 2 := by
  unfold betweenVariance withinSpreadSq
  ring

/-- Between-group variance written directly in terms of within-group spread `σw` and
correlation `ρ` (valid for `ρ² < 1`). -/
def betweenFromSpread (σw ρ : ℝ) : ℝ :=
  (ρ ^ 2 / (1 - ρ ^ 2)) * σw ^ 2

theorem betweenVariance_eq_from_spread {σy ρ : ℝ} (hρ : ρ ^ 2 < 1) :
    betweenVariance σy ρ = (ρ ^ 2 / (1 - ρ ^ 2)) * withinSpreadSq σy ρ := by
  unfold betweenVariance withinSpreadSq
  have hne : 1 - ρ ^ 2 ≠ 0 := by linarith
  field_simp [hne]

/-- Variance captured by a single feature in `Option (Fin D)`:
`none` is the abstract group label; `some k` is the `k`-th orthogonal individual coordinate. -/
def featureGain (D : ℕ) (σy ρ : ℝ) : Option (Fin D) → ℝ
  | none => betweenVariance σy ρ
  | some _ => withinSpreadSq σy ρ / (D : ℝ)

/-- Residual individual-level MSE of an agent observing feature subset `S`. -/
def subsetMse (D : ℕ) (σy ρ : ℝ) (S : Finset (Option (Fin D))) : ℝ :=
  σy ^ 2 - ∑ f ∈ S, featureGain D σy ρ f

/-- Optimal MSE of a `d`-feature reader that includes the abstract group label (`d ≥ 1`). -/
def mseWithGroup (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  withinSpreadSq σy ρ * ((((D - min (d - 1) D : ℕ) : ℝ)) / (D : ℝ))

/-- Optimal MSE of a `d`-feature group-blind (censored) reader that omits the group label. -/
def mseNoGroup (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  betweenVariance σy ρ + withinSpreadSq σy ρ * ((((D - min d D : ℕ) : ℝ)) / (D : ℝ))

/-- Sharp lower bound on individual-level MSE for any `d`-feature reader. -/
def readoutErrorFloor (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  if d = 0 then σy ^ 2 else min (mseWithGroup D d σy ρ) (mseNoGroup D d σy ρ)

private lemma card_erase_none_le_D {D : ℕ} (S : Finset (Option (Fin D))) :
    (S.erase none).card ≤ D := by
  have hsub : S.erase none ⊆ Finset.univ.image Option.some := by
    intro f hf
    rcases f with _ | k
    · exact absurd rfl (Finset.mem_erase.mp hf).1
    · exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  calc
    (S.erase none).card ≤ (Finset.univ.image (Option.some : Fin D → Option (Fin D))).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin D)).card := Finset.card_image_le
    _ = D := by simp

private lemma sum_featureGain_of_not_mem_none {D : ℕ} (σy ρ : ℝ)
    {S : Finset (Option (Fin D))} (hnone : none ∉ S) :
    ∑ f ∈ S, featureGain D σy ρ f = (S.card : ℝ) * (withinSpreadSq σy ρ / (D : ℝ)) := by
  have hconst : ∀ f ∈ S, featureGain D σy ρ f = withinSpreadSq σy ρ / (D : ℝ) := by
    intro f hf
    cases f with
    | none => exact absurd hf hnone
    | some k => rfl
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Exact individual-level MSE for any feature subset `S` containing the group label. -/
theorem subsetMse_eq_of_mem_group {D : ℕ} (hD : 0 < D) (σy ρ : ℝ)
    {S : Finset (Option (Fin D))} (hmem : none ∈ S) :
    subsetMse D σy ρ S =
      withinSpreadSq σy ρ * ((((D - (S.erase none).card : ℕ) : ℝ)) / (D : ℝ)) := by
  unfold subsetMse
  rw [← Finset.add_sum_erase S (featureGain D σy ρ) hmem]
  have hnone : none ∉ S.erase none := Finset.notMem_erase none S
  rw [sum_featureGain_of_not_mem_none σy ρ hnone]
  change σy ^ 2 - (betweenVariance σy ρ +
      ((S.erase none).card : ℝ) * (withinSpreadSq σy ρ / (D : ℝ))) = _
  have hle : (S.erase none).card ≤ D := card_erase_none_le_D S
  have hcast : ((D - (S.erase none).card : ℕ) : ℝ) = (D : ℝ) - ((S.erase none).card : ℝ) :=
    Nat.cast_sub hle
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [hcast, ← variance_split σy ρ]
  field_simp [hDne]
  ring

/-- Exact individual-level MSE for any group-blind feature subset `S` (`none ∉ S`). -/
theorem subsetMse_eq_of_not_mem_group {D : ℕ} (hD : 0 < D) (σy ρ : ℝ)
    {S : Finset (Option (Fin D))} (hnone : none ∉ S) :
    subsetMse D σy ρ S =
      betweenVariance σy ρ + withinSpreadSq σy ρ * ((((D - S.card : ℕ) : ℝ)) / (D : ℝ)) := by
  unfold subsetMse
  rw [sum_featureGain_of_not_mem_none σy ρ hnone]
  have hle : S.card ≤ D := by
    have heq : S.erase none = S := Finset.erase_eq_of_notMem hnone
    simpa [heq] using card_erase_none_le_D S
  have hcast : ((D - S.card : ℕ) : ℝ) = (D : ℝ) - (S.card : ℝ) := Nat.cast_sub hle
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [hcast, ← variance_split σy ρ]
  field_simp [hDne]
  ring

/-- **Dimension-limited readout theorem.** Any agent observing at most `d` features
incurs individual-level MSE at least `readoutErrorFloor D d σy ρ`. -/
theorem dimension_limited_readout_lower_bound {D d : ℕ} (hD : 0 < D) {σy ρ : ℝ}
    (hρ : ρ ^ 2 ≤ 1) {S : Finset (Option (Fin D))} (hcard : S.card ≤ d) :
    readoutErrorFloor D d σy ρ ≤ subsetMse D σy ρ S := by
  have hws : 0 ≤ withinSpreadSq σy ρ :=
    mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg σy)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases hd0 : d = 0
  · subst hd0
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    simp [readoutErrorFloor, subsetMse, hS0]
  · rw [readoutErrorFloor, ite_eq_right hd0]
    by_cases hmem : none ∈ S
    · apply le_trans (min_le_left _ _)
      rw [subsetMse_eq_of_mem_group hD σy ρ hmem]
      unfold mseWithGroup
      have hcard_er : (S.erase none).card ≤ min (d - 1) D := by
        rw [le_min_iff]
        refine ⟨?_, card_erase_none_le_D S⟩
        have h1 : (S.erase none).card = S.card - 1 := Finset.card_erase_of_mem hmem
        omega
      have hsub : D - min (d - 1) D ≤ D - (S.erase none).card := Nat.sub_le_sub_left hcard_er D
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hDpos.le) hws
    · apply le_trans (min_le_right _ _)
      rw [subsetMse_eq_of_not_mem_group hD σy ρ hmem]
      unfold mseNoGroup
      have hcard_le : S.card ≤ min d D := by
        rw [le_min_iff]
        refine ⟨hcard, ?_⟩
        have heq : S.erase none = S := Finset.erase_eq_of_notMem hmem
        simpa [heq] using card_erase_none_le_D S
      have hsub : D - min d D ≤ D - S.card := Nat.sub_le_sub_left hcard_le D
      have hmul :
          withinSpreadSq σy ρ * (((D - min d D : ℕ) : ℝ) / (D : ℝ)) ≤
            withinSpreadSq σy ρ * (((D - S.card : ℕ) : ℝ) / (D : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hDpos.le) hws
      linarith

/-- Exact gap between group-blind MSE and group-aware MSE for `1 ≤ d ≤ D`. -/
theorem mseNoGroup_sub_mseWithGroup_le_D {D d : ℕ} (hD : 0 < D) (hd1 : 1 ≤ d) (hdD : d ≤ D)
    (σy ρ : ℝ) :
    mseNoGroup D d σy ρ - mseWithGroup D d σy ρ =
      betweenVariance σy ρ - withinSpreadSq σy ρ / (D : ℝ) := by
  unfold mseNoGroup mseWithGroup
  have hm1 : min (d - 1) D = d - 1 := Nat.min_eq_left (by omega)
  have hm2 : min d D = d := Nat.min_eq_left hdD
  rw [hm1, hm2]
  have hcast1 : ((D - (d - 1) : ℕ) : ℝ) = (D : ℝ) - ((d : ℝ) - 1) := by
    have : d - 1 ≤ D := by omega
    rw [Nat.cast_sub this, Nat.cast_sub hd1, Nat.cast_one]
  have hcast2 : ((D - d : ℕ) : ℝ) = (D : ℝ) - (d : ℝ) := Nat.cast_sub hdD
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [hcast1, hcast2]
  field_simp [hDne]
  ring

/-- Exact gap when `D + 1 ≤ d`: including the group label eliminates between-group variance
while retaining all `D` individual coordinates. -/
theorem mseNoGroup_sub_mseWithGroup_ge_succ {D d : ℕ} (hd : D + 1 ≤ d)
    (σy ρ : ℝ) :
    mseNoGroup D d σy ρ - mseWithGroup D d σy ρ = betweenVariance σy ρ := by
  unfold mseNoGroup mseWithGroup
  have hm1 : min (d - 1) D = D := Nat.min_eq_right (by omega)
  have hm2 : min d D = D := Nat.min_eq_right (by omega)
  rw [hm1, hm2, Nat.sub_self, Nat.cast_zero, zero_div, mul_zero, add_zero, sub_zero]

/-- Whenever the group label carries at least as much variance as one individual feature
(`1 ≤ (D + 1) * ρ²`), the error floor is attained by the group-aware readout. -/
theorem readoutErrorFloor_eq_withGroup {D d : ℕ} (hD : 0 < D) (hd : 1 ≤ d) {σy ρ : ℝ}
    (hstrong : 1 ≤ ((D : ℝ) + 1) * ρ ^ 2) :
    readoutErrorFloor D d σy ρ = mseWithGroup D d σy ρ := by
  have hd0 : d ≠ 0 := by omega
  rw [readoutErrorFloor, ite_eq_right hd0]
  apply min_eq_left
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases hdD : d ≤ D
  · have hdiff := mseNoGroup_sub_mseWithGroup_le_D hD hd hdD σy ρ
    have hnonneg : 0 ≤ betweenVariance σy ρ - withinSpreadSq σy ρ / (D : ℝ) := by
      unfold betweenVariance withinSpreadSq
      rw [sub_nonneg, div_le_iff₀ hDpos]
      nlinarith [sq_nonneg σy]
    linarith
  · have hdsucc : D + 1 ≤ d := by omega
    have hdiff := mseNoGroup_sub_mseWithGroup_ge_succ hdsucc σy ρ
    have hbv : 0 ≤ betweenVariance σy ρ := mul_nonneg (sq_nonneg ρ) (sq_nonneg σy)
    linarith

/-- **Group-level verdict selection at `d = 1`.** When the group label carries strictly
more variance than a single individual feature (`1 < (D + 1) * ρ²` and `σy > 0`), the
1-feature reader uniquely selects the group label `{none}`, issuing group-level verdicts
with individual-level MSE equal to the full within-group spread `(1 - ρ²) σy²`. -/
theorem low_dim_selects_group_verdict {D : ℕ} (hD : 0 < D) {σy ρ : ℝ}
    (hσ : 0 < σy) (hstrong : 1 < ((D : ℝ) + 1) * ρ ^ 2) (k : Fin D) :
    subsetMse D σy ρ ({none} : Finset (Option (Fin D))) = withinSpreadSq σy ρ ∧
      subsetMse D σy ρ ({none} : Finset (Option (Fin D))) <
        subsetMse D σy ρ ({some k} : Finset (Option (Fin D))) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hgroup : subsetMse D σy ρ ({none} : Finset (Option (Fin D))) = withinSpreadSq σy ρ := by
    unfold subsetMse
    simp only [Finset.sum_singleton, featureGain]
    have hsplit := variance_split σy ρ
    linarith
  have hind : subsetMse D σy ρ ({some k} : Finset (Option (Fin D))) =
      σy ^ 2 - withinSpreadSq σy ρ / (D : ℝ) := by
    unfold subsetMse
    simp only [Finset.sum_singleton, featureGain]
  refine ⟨hgroup, ?_⟩
  rw [hgroup, hind]
  have hgap : withinSpreadSq σy ρ / (D : ℝ) < betweenVariance σy ρ := by
    unfold betweenVariance withinSpreadSq
    rw [div_lt_iff₀ hDpos]
    have hσ2 : 0 < σy ^ 2 := sq_pos_of_pos hσ
    nlinarith
  have hsplit := variance_split σy ρ
  linarith

/-- Individual-level MSE floor is monotonically non-increasing as readout dimension `d` grows. -/
theorem readout_error_antitone_in_d {D d₁ d₂ : ℕ} (hD : 0 < D) {σy ρ : ℝ}
    (hρ : ρ ^ 2 ≤ 1) (hd : d₁ ≤ d₂) :
    readoutErrorFloor D d₂ σy ρ ≤ readoutErrorFloor D d₁ σy ρ := by
  have hws : 0 ≤ withinSpreadSq σy ρ := mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg σy)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hwg_mono : mseWithGroup D d₂ σy ρ ≤ mseWithGroup D d₁ σy ρ := by
    unfold mseWithGroup
    have hmin : min (d₁ - 1) D ≤ min (d₂ - 1) D := min_le_min_right D (Nat.sub_le_sub_right hd 1)
    have hsub : D - min (d₂ - 1) D ≤ D - min (d₁ - 1) D := Nat.sub_le_sub_left hmin D
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hDpos.le) hws
  have hng_mono : mseNoGroup D d₂ σy ρ ≤ mseNoGroup D d₁ σy ρ := by
    unfold mseNoGroup
    have hmin : min d₁ D ≤ min d₂ D := min_le_min_right D hd
    have hsub : D - min d₂ D ≤ D - min d₁ D := Nat.sub_le_sub_left hmin D
    have hmul :
        withinSpreadSq σy ρ * (((D - min d₂ D : ℕ) : ℝ) / (D : ℝ)) ≤
          withinSpreadSq σy ρ * (((D - min d₁ D : ℕ) : ℝ) / (D : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hDpos.le) hws
    linarith
  by_cases h1 : d₁ = 0
  · subst h1
    by_cases h2 : d₂ = 0
    · subst h2; exact le_rfl
    · rw [readoutErrorFloor, ite_eq_right h2, readoutErrorFloor, ite_eq_left rfl]
      apply le_trans (min_le_left _ _)
      unfold mseWithGroup
      have hdiv : (((D - min (d₂ - 1) D : ℕ) : ℝ) / (D : ℝ)) ≤ 1 := by
        rw [div_le_one hDpos]
        exact Nat.cast_le.mpr (Nat.sub_le D _)
      have hbv : 0 ≤ betweenVariance σy ρ := mul_nonneg (sq_nonneg ρ) (sq_nonneg σy)
      have hle : withinSpreadSq σy ρ * (((D - min (d₂ - 1) D : ℕ) : ℝ) / (D : ℝ)) ≤
          withinSpreadSq σy ρ := by
        simpa using mul_le_mul_of_nonneg_left hdiv hws
      linarith [variance_split σy ρ]
  · have h2 : d₂ ≠ 0 := by omega
    rw [readoutErrorFloor, ite_eq_right h2, readoutErrorFloor, ite_eq_right h1]
    exact min_le_min hwg_mono hng_mono

/-- As `d` grows from `1` to `D + 1`, the group-aware error bound strictly falls
whenever there is positive within-group spread (`ρ² < 1`, `σy > 0`). -/
theorem mseWithGroup_strictly_falls_in_d {D d₁ d₂ : ℕ} (hD : 0 < D) {σy ρ : ℝ}
    (hσ : 0 < σy) (hρ : ρ ^ 2 < 1) (hd1 : 1 ≤ d₁) (hlt : d₁ < d₂) (hd2 : d₂ ≤ D + 1) :
    mseWithGroup D d₂ σy ρ < mseWithGroup D d₁ σy ρ := by
  unfold mseWithGroup
  have hws : 0 < withinSpreadSq σy ρ := mul_pos (sub_pos.mpr hρ) (sq_pos_of_pos hσ)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hm1 : min (d₁ - 1) D = d₁ - 1 := Nat.min_eq_left (by omega)
  have hm2 : min (d₂ - 1) D = d₂ - 1 := Nat.min_eq_left (by omega)
  rw [hm1, hm2]
  have hsub : D - (d₂ - 1) < D - (d₁ - 1) := by omega
  exact mul_lt_mul_of_pos_left
    (div_lt_div_of_pos_right (Nat.cast_lt.mpr hsub) hDpos) hws

/-- Under `1 ≤ (D + 1) * ρ²` and positive within-group spread, the sharp error floor
strictly falls as `d` increases across `1 ≤ d₁ < d₂ ≤ D + 1`. -/
theorem readout_error_strictly_falls_in_d {D d₁ d₂ : ℕ} (hD : 0 < D) {σy ρ : ℝ}
    (hσ : 0 < σy) (hρ : ρ ^ 2 < 1) (hstrong : 1 ≤ ((D : ℝ) + 1) * ρ ^ 2)
    (hd1 : 1 ≤ d₁) (hlt : d₁ < d₂) (hd2 : d₂ ≤ D + 1) :
    readoutErrorFloor D d₂ σy ρ < readoutErrorFloor D d₁ σy ρ := by
  rw [readoutErrorFloor_eq_withGroup hD hd1 hstrong,
    readoutErrorFloor_eq_withGroup hD (by omega) hstrong]
  exact mseWithGroup_strictly_falls_in_d hD hσ hρ hd1 hlt hd2

/-- **A higher-dimensional reader escapes the bound.** At `d = D + 1`, the error floor
drops to zero and is attained by the full feature set `Finset.univ`. -/
theorem high_dim_reader_escapes_bound {D : ℕ} (hD : 0 < D) (σy ρ : ℝ) :
    mseWithGroup D (D + 1) σy ρ = 0 ∧
      readoutErrorFloor D (D + 1) σy ρ = 0 ∧
      subsetMse D σy ρ (Finset.univ : Finset (Option (Fin D))) = 0 := by
  have hwg : mseWithGroup D (D + 1) σy ρ = 0 := by
    unfold mseWithGroup
    simp
  have hng_nn : 0 ≤ mseNoGroup D (D + 1) σy ρ := by
    unfold mseNoGroup betweenVariance withinSpreadSq
    have hbv : 0 ≤ ρ ^ 2 * σy ^ 2 := mul_nonneg (sq_nonneg ρ) (sq_nonneg σy)
    simp [hbv]
  have hfl : readoutErrorFloor D (D + 1) σy ρ = 0 := by
    rw [readoutErrorFloor, ite_eq_right (Nat.succ_ne_zero D), hwg, min_eq_left hng_nn]
  have huniv : subsetMse D σy ρ (Finset.univ : Finset (Option (Fin D))) = 0 := by
    rw [subsetMse_eq_of_mem_group hD σy ρ (Finset.mem_univ none)]
    have hcard : ((Finset.univ : Finset (Option (Fin D))).erase none).card = D := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ none)]
      simp
    rw [hcard, Nat.sub_self, Nat.cast_zero, zero_div, mul_zero]
  exact ⟨hwg, hfl, huniv⟩

/-- **Corollary (cost of banning noticing, fixed budget `1 ≤ d ≤ D`).** Forbidding the
agent to see the correlated group feature strictly increases its minimum achievable MSE
whenever the group feature carries more variance than one individual feature. -/
theorem ban_noticing_strict_fixed_budget {D d : ℕ} (hD : 0 < D) (hd1 : 1 ≤ d) (hdD : d ≤ D)
    {σy ρ : ℝ} (hσ : 0 < σy) (hstrong : 1 < ((D : ℝ) + 1) * ρ ^ 2) :
    readoutErrorFloor D d σy ρ < mseNoGroup D d σy ρ ∧
      mseNoGroup D d σy ρ - readoutErrorFloor D d σy ρ =
        betweenVariance σy ρ - withinSpreadSq σy ρ / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  rw [readoutErrorFloor_eq_withGroup hD hd1 hstrong.le]
  have hdiff := mseNoGroup_sub_mseWithGroup_le_D hD hd1 hdD σy ρ
  have hpos : 0 < betweenVariance σy ρ - withinSpreadSq σy ρ / (D : ℝ) := by
    unfold betweenVariance withinSpreadSq
    rw [sub_pos, div_lt_iff₀ hDpos]
    have hσ2 : 0 < σy ^ 2 := sq_pos_of_pos hσ
    nlinarith
  exact ⟨by linarith, hdiff⟩

/-- **Corollary (cost of banning noticing, removing the group feature from any subset).**
Masking out the group label from any feature subset `S` containing `none` raises MSE by
exactly `betweenVariance σy ρ = ρ² σy²`, strictly positive for every `ρ ≠ 0` and `σy > 0`. -/
theorem ban_noticing_mask_penalty {D : ℕ} (σy ρ : ℝ)
    {S : Finset (Option (Fin D))} (hmem : none ∈ S) :
    subsetMse D σy ρ (S.erase none) - subsetMse D σy ρ S = betweenVariance σy ρ := by
  unfold subsetMse
  rw [← Finset.add_sum_erase S (featureGain D σy ρ) hmem]
  change (σy ^ 2 - ∑ f ∈ S.erase none, featureGain D σy ρ f) -
    (σy ^ 2 - (betweenVariance σy ρ + ∑ f ∈ S.erase none, featureGain D σy ρ f)) =
    betweenVariance σy ρ
  ring

/-- **Corollary (cost of banning noticing at full budget `d ≥ D + 1`).** Even with all `D`
individual features available, banning the correlated group feature strictly raises MSE
by `ρ² σy² > 0` whenever `ρ ≠ 0` and `σy > 0`. -/
theorem ban_noticing_strict_unconstrained {D d : ℕ} (hd : D + 1 ≤ d)
    {σy ρ : ℝ} (hσ : 0 < σy) (hρ : ρ ≠ 0) :
    readoutErrorFloor D d σy ρ < mseNoGroup D d σy ρ ∧
      mseNoGroup D d σy ρ - readoutErrorFloor D d σy ρ = betweenVariance σy ρ := by
  have hdiff := mseNoGroup_sub_mseWithGroup_ge_succ hd σy ρ
  have hbv : 0 < betweenVariance σy ρ := mul_pos (sq_pos_of_ne_zero hρ) (sq_pos_of_pos hσ)
  have hd0 : d ≠ 0 := by omega
  have hfl : readoutErrorFloor D d σy ρ = mseWithGroup D d σy ρ := by
    rw [readoutErrorFloor, ite_eq_right hd0]
    exact min_eq_left (by linarith)
  rw [hfl]
  exact ⟨by linarith, hdiff⟩

end DimensionLimitedReadout

section ErrorManagementCensorship

variable {ι : Type*}

/-- **Corollary (cost of banning noticing under `ErrorManagement`).** Over a finite cue
environment `Ω` with asymmetric costs `cFP, cFN > 0`, if two positive-mass group states
`x₀, x₁ ∈ Ω` straddle the Bayes-optimal threshold (`p x₀ < p* < p x₁`), then ANY censored
decision rule `d_cens` forced to issue the same verdict on `x₀` and `x₁` suffers strictly
higher expected cost than the uncensored Bayes-optimal `emtRule`. -/
theorem ban_noticing_raises_emt_cost {Ω : Finset ι} {cFP cFN : ℝ}
    (hFP : 0 < cFP) (hFN : 0 < cFN) {μ p : ι → ℝ} (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    {x0 x1 : ι} (hx0 : x0 ∈ Ω) (hx1 : x1 ∈ Ω) (hμ0 : 0 < μ x0) (hμ1 : 0 < μ x1)
    (hlo : p x0 < emtThreshold cFP cFN) (hhi : emtThreshold cFP cFN < p x1)
    {d_cens : ι → Bool} (hblind : d_cens x0 = d_cens x1) :
    expectedCost Ω cFP cFN μ p (emtRule cFP cFN p) < expectedCost Ω cFP cFN μ p d_cens := by
  rw [expectedCost_eq_sum, expectedCost_eq_sum]
  have hle : ∀ x ∈ Ω,
      μ x * actionExpectedCost cFP cFN (p x) (emtRule cFP cFN p x) ≤
        μ x * actionExpectedCost cFP cFN (p x) (d_cens x) := fun x hx =>
    mul_le_mul_of_nonneg_left (actionExpectedCost_emtRule_le hFP hFN (d_cens x)) (hμ x hx)
  refine Finset.sum_lt_sum hle ?_
  cases hval : d_cens x0
  · -- Censored rule says false on both, losing strictly on x1 where p x1 > p*.
    refine ⟨x1, hx1, mul_lt_mul_of_pos_left ?_ hμ1⟩
    have hd1 : d_cens x1 = false := by rw [← hblind, hval]
    have hemt1 : emtRule cFP cFN p x1 = true := decide_eq_true hhi.le
    rw [hd1, hemt1]
    simp only [actionExpectedCost, ↓reduceIte, Bool.false_eq_true]
    exact (emt_act_strict_optimal_iff hFP hFN).mpr hhi
  · -- Censored rule says true on both, losing strictly on x0 where p x0 < p*.
    refine ⟨x0, hx0, mul_lt_mul_of_pos_left ?_ hμ0⟩
    have hemt0 : emtRule cFP cFN p x0 = false := decide_eq_false (not_le_of_gt hlo)
    rw [hval, hemt0]
    simp only [actionExpectedCost, ↓reduceIte, Bool.false_eq_true]
    have hnot : ¬ (actCost cFP (p x0) ≤ noActCost cFN (p x0)) := by
      rw [emt_act_optimal_iff hFP hFN]
      exact not_le_of_gt hlo
    linarith

/-- Symmetric accuracy specialization (`cFP = cFN = 1`): whenever an informative group
feature pushes posteriors across `1 / 2`, banning noticing strictly increases `errorRate`
(strictly lowers accuracy). -/
theorem ban_noticing_lowers_accuracy {Ω : Finset ι} {μ p : ι → ℝ}
    (hμ : ∀ x ∈ Ω, 0 ≤ μ x)
    {x0 x1 : ι} (hx0 : x0 ∈ Ω) (hx1 : x1 ∈ Ω) (hμ0 : 0 < μ x0) (hμ1 : 0 < μ x1)
    (hlo : p x0 < 1 / 2) (hhi : 1 / 2 < p x1)
    {d_cens : ι → Bool} (hblind : d_cens x0 = d_cens x1) :
    errorRate Ω μ p (accuracyRule p) < errorRate Ω μ p d_cens := by
  rw [errorRate_eq_expectedCost, errorRate_eq_expectedCost, accuracyRule_eq_emtRule]
  have ht : emtThreshold 1 1 = 1 / 2 := by unfold emtThreshold; norm_num
  exact ban_noticing_raises_emt_cost (by norm_num) (by norm_num) hμ hx0 hx1 hμ0 hμ1
    (by linarith) (by linarith) hblind

end ErrorManagementCensorship

end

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

end Unification.Anthro.Swarm.Readout
