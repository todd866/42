/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.ChannelSaturation
import FortyTwo.Economics.Hardening.Saturation
import Unification.Landauer
import Unification.MeasurementCentre
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurement Concentration and Single-Point-of-Failure Fragility

When persons harden from a multi-channel credit system (`k` independent channels carrying local
knowledge, reputation, and bilateral obligations) into a single, one-dimensional specie channel,
complexity does not disappear: valuation, variance, and measurement concentrate onto that one
channel.

We establish three parallel formalisations of this concentration and compare `1` concentrated
channel with `k` independent channels:

1. **Settlement capacity and single point of failure (`uniform_single_failure`,
   `concentrated_single_failure_spof`, `spof_vs_k_channels_shortfall`):**
   With total capacity `C` spread evenly across `k` independent channels (`C / k` each), the
   failure of one channel removes `1 / k` of capacity, leaving `C (1 - 1 / k) > 0` for `k ≥ 2`
   (and zero saturation shortfall for demands up to that level). When all capacity is
   concentrated in one channel, the failure of that channel removes `100%` (fraction `1`),
   producing total forced default `N`.
2. **Variance loading (`portfolioVar_uniform`, `portfolioVar_concentrated`,
   `portfolioVar_bounds`, `concentrated_var_k_fold_larger`):**
   Across `k` independent equal-variance valuation channels (`σ²`), uniform weighting minimises
   portfolio variance at `σ² / k` (with each channel carrying variance share `1 / k`), whereas
   collapsing every valuation onto one channel maximises variance at `σ²` (`k`-fold larger,
   variance share `1` on the single channel).
3. **Shannon information concentration (`multiChannel_entropy_eq`,
   `multiChannel_single_failure_entropy`, `concentrated_info_failure_removes_all`,
   `readout_entropy_decomposition`):**
   Built directly on `Unification.Landauer` (`ProbDist.pi`, `shannonEntropy_pi`,
   `shannonEntropy_pointMass`) and `Unification.MeasurementCentre`
   (`blockProb`, `shannonEntropy_eq_blockProb_add_inner`) from `whole`. Failing one of `k`
   independent channels removes exactly `1 / k` of total Shannon entropy `k H`.
   `concentrated_info_failure_removes_all` is **CONDITIONAL** on the assumed premise
   `shannonEntropy q = k * shannonEntropy p` (any positive-entropy distribution loses fraction `1`
   when replaced by a point mass); `readout_entropy_decomposition` is an **ILLUSTRATION**
   specialising `shannonEntropy_eq_blockProb_add_inner` to `multiChannelDist k p` for an arbitrary
   finite readout codomain `κ`.

Persons act throughout (note holders, depositors, assayers, clearing clerks, bank officers);
channels are settlement arrangements, never agents.
-/

namespace FortyTwo.Economics.Hardening.Concentration

noncomputable section

open Finset BigOperators
open FortyTwo.Economics.Hardening.Saturation
open Unification.Landauer
open Unification.MeasurementCentre

/-! ### 1. Settlement capacity and single point of failure -/

/-- DEFINITION. `k` symmetric independent channels sharing total settlement capacity `C`
equally (`C / k` each). -/
def uniformCap (k : ℕ) (C : ℝ) : Fin k → ℝ :=
  fun _ => C / (k : ℝ)

/-- DEFINITION. Concentrated 1D settlement regime: all capacity `C` loads onto a single
channel `i₀`, with zero capacity on all other channels. -/
def concentratedCap (k : ℕ) (i₀ : Fin k) (C : ℝ) : Fin k → ℝ :=
  fun i => if i = i₀ then C else 0

/-- DEFINITION. Total settlement capacity across `k` channels. -/
def totalCap {k : ℕ} (cap : Fin k → ℝ) : ℝ :=
  ∑ i : Fin k, cap i

/-- DEFINITION. Capacity profile after channel `j` fails (its capacity drops to `0`). -/
def failChannel {k : ℕ} (cap : Fin k → ℝ) (j : Fin k) : Fin k → ℝ :=
  Function.update cap j 0

/-- DEFINITION. Fraction of total settlement capacity removed when channel `j` fails. -/
def lostFraction {k : ℕ} (cap : Fin k → ℝ) (j : Fin k) : ℝ :=
  (totalCap cap - totalCap (failChannel cap j)) / totalCap cap

/-- PROVED (helper). Total capacity of `uniformCap k C` equals `C` for `k ≥ 1`. -/
theorem totalCap_uniform {k : ℕ} (hk : 1 ≤ k) (C : ℝ) :
    totalCap (uniformCap k C) = C := by
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold totalCap uniformCap
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hkne]

/-- PROVED (helper). Total capacity of `concentratedCap k i₀ C` equals `C`. -/
theorem totalCap_concentrated {k : ℕ} (i₀ : Fin k) (C : ℝ) :
    totalCap (concentratedCap k i₀ C) = C := by
  unfold totalCap concentratedCap
  simp

/-- PROVED (helper). Failing channel `j` reduces total capacity by `cap j`. -/
lemma totalCap_failChannel {k : ℕ} (cap : Fin k → ℝ) (j : Fin k) :
    totalCap (failChannel cap j) = totalCap cap - cap j := by
  unfold totalCap failChannel
  have hsplit := Finset.add_sum_erase Finset.univ cap (Finset.mem_univ j)
  have hsplit' := Finset.add_sum_erase Finset.univ (Function.update cap j 0) (Finset.mem_univ j)
  have hrest : ∑ i ∈ Finset.univ.erase j, Function.update cap j 0 i =
      ∑ i ∈ Finset.univ.erase j, cap i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Function.update_of_ne (Finset.mem_erase.mp hi).1 0 cap
  rw [Function.update_self, zero_add, hrest] at hsplit'
  linarith

/-- PROVED. With `k ≥ 1` symmetric independent channels of total capacity `C > 0`, failing any
single channel `j` removes exactly fraction `1 / k` of capacity, leaving `C * (1 - 1 / k)`
(strictly positive whenever `k ≥ 2`). -/
theorem uniform_single_failure {k : ℕ} (hk : 1 ≤ k) {C : ℝ} (hC : 0 < C) (j : Fin k) :
    totalCap (failChannel (uniformCap k C) j) = C * (1 - 1 / (k : ℝ)) ∧
      lostFraction (uniformCap k C) j = 1 / (k : ℝ) ∧
      (2 ≤ k → 0 < totalCap (failChannel (uniformCap k C) j)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have htot := totalCap_uniform hk C
  have hrem : totalCap (failChannel (uniformCap k C) j) = C * (1 - 1 / (k : ℝ)) := by
    rw [totalCap_failChannel, htot]
    unfold uniformCap
    ring
  have hlost : lostFraction (uniformCap k C) j = 1 / (k : ℝ) := by
    unfold lostFraction
    rw [htot, hrem]
    field_simp [hC.ne', hkpos.ne']
    ring
  refine ⟨hrem, hlost, fun hk2 => ?_⟩
  rw [hrem]
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
  have hlt : 1 / (k : ℝ) < 1 := by rw [div_lt_one hkpos]; linarith
  exact mul_pos hC (by linarith)

/-- PROVED. Single point of failure: when all settlement capacity `C > 0` concentrates on one
channel `i₀`, failing `i₀` removes `100%` (fraction `1`) of capacity, leaving `0`. -/
theorem concentrated_single_failure_spof {k : ℕ} (i₀ : Fin k) {C : ℝ} (hC : 0 < C) :
    totalCap (failChannel (concentratedCap k i₀ C) i₀) = 0 ∧
      lostFraction (concentratedCap k i₀ C) i₀ = 1 := by
  have htot := totalCap_concentrated i₀ C
  have hrem : totalCap (failChannel (concentratedCap k i₀ C) i₀) = 0 := by
    rw [totalCap_failChannel, htot]
    unfold concentratedCap
    simp
  have hlost : lostFraction (concentratedCap k i₀ C) i₀ = 1 := by
    unfold lostFraction
    rw [htot, hrem]
    field_simp [hC.ne']
    ring
  exact ⟨hrem, hlost⟩

/-- PROVED (direct comparison with saturation shortfall).
For `k ≥ 2`, `C > 0`, and any settlement demand `0 < N ≤ C * (1 - 1 / k)`:
1. The concentrated channel loses fraction `1 > 1 / k` on failure of its active channel;
2. Under `k` independent channels, failing any one channel `j` creates zero forced shortfall;
3. Under the concentrated channel, failing `i₀` creates total forced default `N > 0`. -/
theorem spof_vs_k_channels_shortfall {k : ℕ} (hk : 2 ≤ k) (i₀ j : Fin k) {C N : ℝ}
    (hC : 0 < C) (hN : 0 < N) (hNle : N ≤ C * (1 - 1 / (k : ℝ))) :
    lostFraction (uniformCap k C) j < lostFraction (concentratedCap k i₀ C) i₀ ∧
      minShortfall N (totalCap (failChannel (uniformCap k C) j)) = 0 ∧
      minShortfall N (totalCap (failChannel (concentratedCap k i₀ C) i₀)) = N := by
  have hk1 : 1 ≤ k := by omega
  have hu := uniform_single_failure hk1 hC j
  have hc := concentrated_single_failure_spof i₀ hC
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  refine ⟨?_, ?_, ?_⟩
  · rw [hu.2.1, hc.2, div_lt_one hkpos]
    linarith
  · rw [hu.1]
    exact minShortfall_zero_of_le hNle
  · rw [hc.1]
    simpa using minShortfall_eq_sub_of_ge hN.le

/-! ### 2. Variance loading across channels -/

/-- DEFINITION. Portfolio variance `σ² ∑_i w_i²` of a valuation placing weights `w` across `k`
independent equal-variance channels of variance `σ²`. -/
def portfolioVar (σ2 : ℝ) {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  σ2 * ∑ i : Fin k, (w i) ^ 2

/-- DEFINITION. Share of total portfolio variance contributed by channel `i`:
`w_i² / ∑_j w_j²`. -/
def channelVarShare {k : ℕ} (w : Fin k → ℝ) (i : Fin k) : ℝ :=
  (w i) ^ 2 / ∑ j : Fin k, (w j) ^ 2

/-- DEFINITION. Uniform valuation weights `1 / k` spread across `k` channels. -/
def uniformWeight (k : ℕ) : Fin k → ℝ :=
  fun _ => 1 / (k : ℝ)

/-- DEFINITION. Concentrated 1D valuation weight placing all weight `1` on channel `i₀`. -/
def concentratedWeight (k : ℕ) (i₀ : Fin k) : Fin k → ℝ :=
  fun i => if i = i₀ then 1 else 0

/-- PROVED. Under uniform `k`-channel valuation (`k ≥ 1`), portfolio variance is `σ² / k` and
each channel carries exact variance share `1 / k`. -/
theorem portfolioVar_uniform {k : ℕ} (hk : 1 ≤ k) (σ2 : ℝ) (i : Fin k) :
    portfolioVar σ2 (uniformWeight k) = σ2 / (k : ℝ) ∧
      channelVarShare (uniformWeight k) i = 1 / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ j : Fin k, (uniformWeight k j) ^ 2 = 1 / (k : ℝ) := by
    unfold uniformWeight
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hkpos.ne']
  constructor
  · unfold portfolioVar
    rw [hsum]
    ring
  · unfold channelVarShare
    rw [hsum]
    unfold uniformWeight
    field_simp [hkpos.ne']

/-- PROVED. Under 1D concentration onto channel `i₀`, portfolio variance is `σ²`, channel `i₀`
carries variance share `1` (100% of variance loads on `i₀`), and every other channel `j ≠ i₀`
carries variance share `0`. -/
theorem portfolioVar_concentrated {k : ℕ} (i₀ : Fin k) (σ2 : ℝ) :
    portfolioVar σ2 (concentratedWeight k i₀) = σ2 ∧
      channelVarShare (concentratedWeight k i₀) i₀ = 1 ∧
      ∀ j : Fin k, j ≠ i₀ → channelVarShare (concentratedWeight k i₀) j = 0 := by
  have hsum : ∑ j : Fin k, (concentratedWeight k i₀ j) ^ 2 = 1 := by
    have hsq : ∀ j : Fin k, (concentratedWeight k i₀ j) ^ 2 = if j = i₀ then 1 else 0 := by
      intro j; unfold concentratedWeight; split_ifs <;> norm_num
    simp [hsq]
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · unfold portfolioVar; rw [hsum, mul_one]
  · unfold channelVarShare; rw [hsum]; unfold concentratedWeight; simp
  · unfold channelVarShare; rw [hsum]; unfold concentratedWeight; simp [hj]

/-- PROVED. Across all nonnegative normalised weight vectors (`∀ i, 0 ≤ w i`, `∑ i, w i = 1`),
`portfolioVar σ2 w` lies in `[σ² / k, σ²]` (attaining `σ² / k` at uniform weighting and `σ²` at
1D concentration by `portfolioVar_uniform` and `portfolioVar_concentrated`). -/
theorem portfolioVar_bounds {k : ℕ} (hk : 1 ≤ k) {σ2 : ℝ} (hσ : 0 ≤ σ2)
    {w : Fin k → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : Fin k, w i = 1) :
    σ2 / (k : ℝ) ≤ portfolioVar σ2 w ∧ portfolioVar σ2 w ≤ σ2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlo : 1 / (k : ℝ) ≤ ∑ i : Fin k, (w i) ^ 2 := by
    have hsq : 0 ≤ ∑ i : Fin k, (w i - 1 / (k : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i : Fin k, (w i - 1 / (k : ℝ)) ^ 2 =
        (∑ i : Fin k, (w i) ^ 2) - 2 / (k : ℝ) * (∑ i : Fin k, w i) +
          (k : ℝ) * (1 / (k : ℝ)) ^ 2 := by
      have hterm : ∀ i : Fin k, (w i - 1 / (k : ℝ)) ^ 2 =
          (w i) ^ 2 - (2 / (k : ℝ)) * w i + (1 / (k : ℝ)) ^ 2 := fun i => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hw1] at hsq
    have hsimp : (k : ℝ) * (1 / (k : ℝ)) ^ 2 = 1 / (k : ℝ) := by field_simp [hkpos.ne']
    have h2 : (2 : ℝ) / (k : ℝ) * 1 = 2 * (1 / (k : ℝ)) := by ring
    rw [hsimp, h2] at hsq
    linarith
  have hhi : ∑ i : Fin k, (w i) ^ 2 ≤ 1 := by
    have hle1 : ∀ i : Fin k, w i ≤ 1 := fun i => by
      rw [← hw1]
      exact Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
    calc ∑ i : Fin k, (w i) ^ 2
        ≤ ∑ i : Fin k, w i := Finset.sum_le_sum fun i _ => by nlinarith [hw0 i, hle1 i]
      _ = 1 := hw1
  unfold portfolioVar
  constructor
  · calc σ2 / (k : ℝ) = σ2 * (1 / (k : ℝ)) := by ring
      _ ≤ σ2 * ∑ i : Fin k, (w i) ^ 2 := mul_le_mul_of_nonneg_left hlo hσ
  · calc σ2 * ∑ i : Fin k, (w i) ^ 2 ≤ σ2 * 1 := mul_le_mul_of_nonneg_left hhi hσ
      _ = σ2 := mul_one σ2

/-- PROVED. For `k ≥ 2` and `σ² > 0`, concentrating valuation onto one channel raises variance
exactly `k`-fold above the `k`-channel average. -/
theorem concentrated_var_k_fold_larger {k : ℕ} (hk : 2 ≤ k) (i₀ : Fin k) {σ2 : ℝ} (hσ : 0 < σ2) :
    portfolioVar σ2 (concentratedWeight k i₀) = (k : ℝ) * portfolioVar σ2 (uniformWeight k) ∧
      portfolioVar σ2 (uniformWeight k) < portfolioVar σ2 (concentratedWeight k i₀) := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  rw [(portfolioVar_concentrated i₀ σ2).1, (portfolioVar_uniform hk1 σ2 i₀).1]
  refine ⟨by field_simp [hkpos.ne'], ?_⟩
  rw [div_lt_iff₀ hkpos]
  nlinarith

/-! ### 3. Shannon information concentration (`Unification.Landauer` & `MeasurementCentre`) -/

/-- DEFINITION. `k` independent identical information channels, each carrying finite
distribution `p : ProbDist Ω`, constructed via `Unification.Landauer.ProbDist.pi`. -/
def multiChannelDist {Ω : Type*} [Fintype Ω] (k : ℕ) (p : ProbDist Ω) :
    ProbDist (Fin k → Ω) :=
  ProbDist.pi (fun _ : Fin k => p)

/-- DEFINITION. The `k`-channel product distribution after channel `j` fails (collapses to a
constant point mass `ProbDist.pointMass ω₀` carrying zero information). -/
def failOneInfoChannel {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (k : ℕ) (p : ProbDist Ω) (ω₀ : Ω) (j : Fin k) : ProbDist (Fin k → Ω) :=
  ProbDist.pi (fun i : Fin k => if i = j then ProbDist.pointMass ω₀ else p)

/-- PROVED (uses `Unification.Landauer.shannonEntropy_pi`). Total Shannon information across
`k` independent identical channels is `k * shannonEntropy p`. -/
theorem multiChannel_entropy_eq {Ω : Type*} [Fintype Ω] (k : ℕ) (p : ProbDist Ω) :
    shannonEntropy (multiChannelDist k p) = (k : ℝ) * shannonEntropy p := by
  unfold multiChannelDist
  rw [shannonEntropy_pi]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- PROVED (uses `Unification.Landauer.shannonEntropy_pi` and `shannonEntropy_pointMass`).
When one of `k ≥ 1` independent channels of positive entropy `H = shannonEntropy p > 0` fails
(collapses to a point mass), remaining Shannon entropy is `(k - 1) * H`, so the fraction of
information lost is exactly `1 / k` (with strictly positive information remaining when `k ≥ 2`). -/
theorem multiChannel_single_failure_entropy {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {k : ℕ} (hk : 1 ≤ k) (p : ProbDist Ω) (hp : 0 < shannonEntropy p) (ω₀ : Ω) (j : Fin k) :
    shannonEntropy (failOneInfoChannel k p ω₀ j) = ((k : ℝ) - 1) * shannonEntropy p ∧
      (shannonEntropy (multiChannelDist k p) - shannonEntropy (failOneInfoChannel k p ω₀ j)) /
        shannonEntropy (multiChannelDist k p) = 1 / (k : ℝ) ∧
      (2 ≤ k → 0 < shannonEntropy (failOneInfoChannel k p ω₀ j)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrem : shannonEntropy (failOneInfoChannel k p ω₀ j) =
      ((k : ℝ) - 1) * shannonEntropy p := by
    unfold failOneInfoChannel
    rw [shannonEntropy_pi]
    have hterm : ∀ i : Fin k,
        shannonEntropy (if i = j then ProbDist.pointMass ω₀ else p) =
          if i = j then 0 else shannonEntropy p := by
      intro i
      split_ifs
      · exact shannonEntropy_pointMass ω₀
      · rfl
    simp_rw [hterm]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin k => if i = j then (0 : ℝ) else shannonEntropy p) (Finset.mem_univ j)
    have hrest : ∑ i ∈ Finset.univ.erase j,
        (if i = j then (0 : ℝ) else shannonEntropy p) =
        ∑ _i ∈ Finset.univ.erase j, shannonEntropy p := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (Finset.mem_erase.mp hi).1]
    rw [ite_eq_left rfl, zero_add, hrest] at hsplit
    rw [← hsplit, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]
  have htot := multiChannel_entropy_eq k p
  have hlost : (shannonEntropy (multiChannelDist k p) -
        shannonEntropy (failOneInfoChannel k p ω₀ j)) /
      shannonEntropy (multiChannelDist k p) = 1 / (k : ℝ) := by
    rw [htot, hrem]
    field_simp [hkpos.ne', hp.ne']
    ring
  refine ⟨hrem, hlost, fun hk2 => ?_⟩
  rw [hrem]
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk2
  exact mul_pos (by linarith) hp

/-- CONDITIONAL (premise: `hq : shannonEntropy q = k * shannonEntropy p`, assumed rather than
derived from `multiChannelDist` or `concentratedCap`).
For any distribution `q : ProbDist Ω₁` assumed to have `shannonEntropy q = k * shannonEntropy p`
(indeed, for any distribution with `0 < shannonEntropy q`), replacing `q` by a point mass
`ProbDist.pointMass ω₁` drops entropy to `0`, removing fraction `1`, which strictly exceeds the
`1 / k` fractional loss of `multiChannel_single_failure_entropy` when `k ≥ 2`. -/
theorem concentrated_info_failure_removes_all {Ω Ω₁ : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype Ω₁] [DecidableEq Ω₁] {k : ℕ} (hk : 2 ≤ k)
    (p : ProbDist Ω) (hp : 0 < shannonEntropy p) (ω₀ : Ω) (j : Fin k)
    (q : ProbDist Ω₁) (hq : shannonEntropy q = (k : ℝ) * shannonEntropy p) (ω₁ : Ω₁) :
    shannonEntropy (ProbDist.pointMass ω₁) = 0 ∧
      (shannonEntropy q - shannonEntropy (ProbDist.pointMass ω₁)) / shannonEntropy q = 1 ∧
      (shannonEntropy (multiChannelDist k p) - shannonEntropy (failOneInfoChannel k p ω₀ j)) /
        shannonEntropy (multiChannelDist k p) <
      (shannonEntropy q - shannonEntropy (ProbDist.pointMass ω₁)) / shannonEntropy q := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hqpos : 0 < shannonEntropy q := by rw [hq]; exact mul_pos hkpos hp
  have h0 : shannonEntropy (ProbDist.pointMass ω₁) = 0 := shannonEntropy_pointMass ω₁
  have hfrac1 : (shannonEntropy q - shannonEntropy (ProbDist.pointMass ω₁)) /
      shannonEntropy q = 1 := by
    rw [h0, sub_zero, div_self hqpos.ne']
  have hmulti := (multiChannel_single_failure_entropy hk1 p hp ω₀ j).2.1
  refine ⟨h0, hfrac1, ?_⟩
  rw [hmulti, hfrac1, div_lt_one hkpos]
  linarith

/-- ILLUSTRATION (specialises `Unification.MeasurementCentre.shannonEntropy_eq_blockProb_add_inner`
to `multiChannelDist k p`).
For any finite readout codomain `κ` and map `blk : (Fin k → Ω) → κ`, total entropy
`k * shannonEntropy p` decomposes as `shannonEntropy (blockProb (multiChannelDist k p) blk)` plus
the weighted within-block conditional entropy `innerEntropy`. -/
theorem readout_entropy_decomposition {Ω κ : Type*} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    (k : ℕ) (p : ProbDist Ω) (blk : (Fin k → Ω) → κ) :
    (k : ℝ) * shannonEntropy p =
      shannonEntropy (blockProb (multiChannelDist k p) blk) +
        ∑ c : κ, (blockProb (multiChannelDist k p) blk).prob c *
          innerEntropy (multiChannelDist k p) blk c := by
  rw [← multiChannel_entropy_eq k p]
  exact shannonEntropy_eq_blockProb_add_inner (multiChannelDist k p) blk

end

end FortyTwo.Economics.Hardening.Concentration

#print axioms FortyTwo.Economics.Hardening.Concentration.uniform_single_failure
#print axioms FortyTwo.Economics.Hardening.Concentration.concentrated_single_failure_spof
#print axioms FortyTwo.Economics.Hardening.Concentration.spof_vs_k_channels_shortfall
#print axioms FortyTwo.Economics.Hardening.Concentration.portfolioVar_uniform
#print axioms FortyTwo.Economics.Hardening.Concentration.portfolioVar_concentrated
#print axioms FortyTwo.Economics.Hardening.Concentration.portfolioVar_bounds
#print axioms FortyTwo.Economics.Hardening.Concentration.concentrated_var_k_fold_larger
#print axioms FortyTwo.Economics.Hardening.Concentration.multiChannel_entropy_eq
#print axioms FortyTwo.Economics.Hardening.Concentration.multiChannel_single_failure_entropy
#print axioms FortyTwo.Economics.Hardening.Concentration.concentrated_info_failure_removes_all
#print axioms FortyTwo.Economics.Hardening.Concentration.readout_entropy_decomposition
