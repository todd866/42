/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy
import FortyTwo.Bridge.Immune

/-!
# John Milton, *Paradise Lost*: Satan's Agency-Maximisation (The Mirror Case)

**CONJECTURE (`paradiseLostConjecture`):** Reading Satan's rebellion in *Paradise Lost*
(*"Better to reign in Hell, than serve in Heaven"*, *"Which way I fly is Hell; myself am Hell"*,
*"Evil, be thou my good"*) against Raphael's / God's free-will anchor (*"Sufficient to have
stood, though free to fall"*, *"Reason also is choice"*) as the canonical **single-axis
agency-maximisation mirror case** (`a = B`, `effectiveDim = 1`) opposite Creon and Javert's
total-rule boundary (`a = 0`).

## What the Formal Model Proves

1. **Satan's agency-maximisation collapses welfare (`satan_reign_in_hell_collapses_welfare`):**
   Setting agency `a = B` (eliminating all shared anchor `B - a = 0`) drives multilevel welfare
   strictly negative (`-(k * ((1 - θ) * B)^2) < 0` — *"myself am Hell"*), strictly below
   `"Sufficient to have stood, though free to fall"` (`a = goodOptimum`, strictly interior).
2. **Exact mirror symmetry with rigid servitude (`satan_mirror_symmetry_with_servitude`):**
   At balanced conditions `θ = 1 / 2`, Satan's pure sovereignty (`a = B`) yields the exact same
   collapsed negative welfare as zero-agency servitude (`a = 0`), while interior freedom
   `a = B / 2` attains strictly positive welfare `B^2 / 4`.
3. **Single-axis sovereignty has `effectiveDim = 1` and is blind to all orthogonal goods
   (`satan_sovereignty_is_single_axis`):**
   Directly instantiating `FortyTwo.Bridge.Immune` proves that maximising personal sovereignty
   along a single axis `i₀` has `effectiveDim = 1`, leaves all `n - 1` orthogonal axes of the
   good unconstrained, and is flagged by any multi-dimensional immune check (`τ ≥ 2`).
-/

namespace FortyTwo.Literature.ParadiseLost

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy
open FortyTwo.Bridge.Immune

/-- Epistemic tag: identifying Milton's *Paradise Lost* with the agency-maximisation mirror
case is a conjecture. -/
def paradiseLostConjecture : ClaimStatus := .conjecture

/-- Single-axis sovereignty objective ("Better to reign in Hell"): maximises axis `0`
(personal reign/dominion) while ignoring all other axes of creation. -/
def satanSovereigntyObjective (n : ℕ) (hn : 0 < n) : (Fin n → ℝ) → ℝ :=
  fun x => x ⟨0, hn⟩

/-- **Satan's `"Better to reign in Hell"` (`a = B`) drives welfare strictly negative
(`"myself am Hell"`), whereas interior free agency (`"Sufficient to have stood, though free
to fall"`) attains strictly positive welfare.** -/
theorem satan_reign_in_hell_collapses_welfare {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    multilevelWelfare B k θ B = -(k * ((1 - θ) * B) ^ 2) ∧
      multilevelWelfare B k θ B < 0 ∧
      0 < multilevelWelfare B k θ (goodOptimum B k θ) ∧
      0 < goodOptimum B k θ ∧
      goodOptimum B k θ < B := by
  have hB_eq := unconstrained_agency_collapses_welfare B k θ
  have hB_neg : multilevelWelfare B k θ B < 0 := by
    rw [hB_eq]
    have hpos : 0 < k * ((1 - θ) * B) ^ 2 :=
      mul_pos hk (sq_pos_of_pos (mul_pos (sub_pos.mpr hθ1) hB))
    linarith
  have hopt_pos : 0 < goodOptimum B k θ := by
    unfold goodOptimum
    exact div_pos (mul_pos hB (by nlinarith)) (by linarith)
  have hopt_lt : goodOptimum B k θ < B := by
    unfold goodOptimum
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + k))]
    have h1 : 1 + 2 * k * θ < 2 * (1 + k) := by nlinarith
    exact mul_lt_mul_of_pos_left h1 hB
  have hw_pos : 0 < multilevelWelfare B k θ (goodOptimum B k θ) := by
    have hdiff := multilevelWelfare_diff_from_optimum (B := B) (k := k) (θ := θ)
      (a := θ * B) (by linarith)
    have hθ_pos : 0 < multilevelWelfare B k θ (θ * B) := by
      unfold multilevelWelfare
      have : θ * B * (B - θ * B) - k * (θ * B - θ * B) ^ 2 = θ * (1 - θ) * B ^ 2 := by ring
      rw [this]
      exact mul_pos (mul_pos hθ0 (sub_pos.mpr hθ1)) (sq_pos_of_pos hB)
    have hnn : 0 ≤ (1 + k) * (θ * B - goodOptimum B k θ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  exact ⟨hB_eq, hB_neg, hw_pos, hopt_pos, hopt_lt⟩

/-- **Exact mirror symmetry between Satan's pure sovereignty (`a = B`) and rigid servitude
(`a = 0`):** both boundary extremes collapse identically below zero at `θ = 1 / 2`. -/
theorem satan_mirror_symmetry_with_servitude {B k : ℝ} (hB : 0 < B) (hk : 0 < k) :
    multilevelWelfare B k (1 / 2) B = multilevelWelfare B k (1 / 2) 0 ∧
      multilevelWelfare B k (1 / 2) B < 0 ∧
      0 < multilevelWelfare B k (1 / 2) (B / 2) := by
  have hsym : multilevelWelfare B k (1 / 2) B = multilevelWelfare B k (1 / 2) 0 := by
    unfold multilevelWelfare; ring
  have hneg : multilevelWelfare B k (1 / 2) B < 0 := by
    rw [unconstrained_agency_collapses_welfare]
    have hpos : 0 < k * ((1 - (1 : ℝ) / 2) * B) ^ 2 :=
      mul_pos hk (sq_pos_of_pos (mul_pos (by norm_num) hB))
    linarith
  have hmid : 0 < multilevelWelfare B k (1 / 2) (B / 2) := by
    unfold multilevelWelfare
    have : B / 2 * (B - B / 2) - k * (B / 2 - 1 / 2 * B) ^ 2 = B ^ 2 / 4 := by ring
    rw [this]
    exact div_pos (sq_pos_of_pos hB) (by norm_num)
  exact ⟨hsym, hneg, hmid⟩

/-- **Satan's single-axis agency-maximisation has `effectiveDim = 1`, leaves all orthogonal
moral axes unconstrained, and is flagged by any immune dimension threshold `τ ≥ 2`.** -/
theorem satan_sovereignty_is_single_axis {n : ℕ} (hn : 0 < n) {τ : ℕ} (hτ : 2 ≤ τ) :
    effectiveDim (satanSovereigntyObjective n hn) = 1 ∧
      immuneFlags τ (satanSovereigntyObjective n hn) ∧
      ∀ (x : Fin n → ℝ) (j : Fin n), j ≠ ⟨0, hn⟩ → ∀ v : ℝ,
        satanSovereigntyObjective n hn (Function.update x j v) =
          satanSovereigntyObjective n hn x := by
  have hsingle : IsSingleAxis (satanSovereigntyObjective n hn) ⟨0, hn⟩ := by
    refine ⟨fun _ _ h => h, ?_⟩
    refine ⟨fun _ => 0, 1, ?_⟩
    simp [satanSovereigntyObjective]
  have hdim : effectiveDim (satanSovereigntyObjective n hn) = 1 :=
    single_axis_effectiveDim_eq_one hsingle
  have hflag : immuneFlags τ (satanSovereigntyObjective n hn) := by
    unfold immuneFlags
    omega
  have hblind : ∀ (x : Fin n → ℝ) (j : Fin n), j ≠ ⟨0, hn⟩ → ∀ v : ℝ,
      satanSovereigntyObjective n hn (Function.update x j v) =
        satanSovereigntyObjective n hn x := by
    intro x j hj v
    exact (single_axis_blind_to_orthogonal_axes hsingle hj x).1 v
  exact ⟨hdim, hflag, hblind⟩

end

end FortyTwo.Literature.ParadiseLost
