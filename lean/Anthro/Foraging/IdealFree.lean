/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# The ideal free distribution (continuous input)

Fretwell & Lucas (1970, *On territorial behavior and other factors influencing habitat
distribution* [title abridged], Acta Biotheoretica 19, 16–36 [verify]); Parker (1978) for
input matching [verify]. Applied to human settlement by Kennett, Anderson & Winterhalder
(2006, *The ideal free distribution, food production, and the colonization of Oceania*
[verify]).

## Model (DEFINITION)

Patches `i` renew resources at rates `Q i > 0`. A population of size `N > 0` spreads over them
with `n i > 0` people in patch `i` (`∑ n = N`, treated as a continuous quantity). Each person
in patch `i` takes in `Q i / n i`: the input is split evenly among those present.

## Main results

* `inputMatching_equal_intake` (BRIDGE): the input-matching allocation
  `n i = N Q i / ∑ Q` gives every person the same intake `∑ Q / N`.
* `equal_intake_unique` (BRIDGE): any allocation of `N` people over all patches with equal
  intake across patches is the input-matching allocation, and the common intake is `∑ Q / N`.
* `no_gain_from_moving` (PROVED): at input matching, any positive number of people moving
  into another patch lowers intake there below the common rate.
-/

namespace Anthro.Foraging.IdealFree

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- DEFINITION. Intake per person in patch `i`. -/
def intake (Q n : ι → ℝ) (i : ι) : ℝ := Q i / n i

/-- DEFINITION. The input-matching allocation. -/
def inputMatching (Q : ι → ℝ) (N : ℝ) (i : ι) : ℝ := N * Q i / ∑ j, Q j

lemma sum_Q_pos [Nonempty ι] {Q : ι → ℝ} (hQ : ∀ i, 0 < Q i) : 0 < ∑ j, Q j :=
  sum_pos (fun i _ => hQ i) univ_nonempty

/-- PROVED. Input matching allocates the whole population. -/
theorem inputMatching_sum [Nonempty ι] {Q : ι → ℝ} (hQ : ∀ i, 0 < Q i) (N : ℝ) :
    ∑ i, inputMatching Q N i = N := by
  unfold inputMatching
  have h := (sum_Q_pos hQ).ne'
  rw [← sum_div, ← mul_sum]
  field_simp

/-- BRIDGE (Fretwell & Lucas 1970; Parker 1978). Under input matching every person has
intake `∑ Q / N`. -/
theorem inputMatching_equal_intake [Nonempty ι] {Q : ι → ℝ} (hQ : ∀ i, 0 < Q i) {N : ℝ}
    (hN : 0 < N) (i : ι) : intake Q (inputMatching Q N) i = (∑ j, Q j) / N := by
  unfold intake inputMatching
  have h := (sum_Q_pos hQ).ne'
  have hq := (hQ i).ne'
  field_simp

/-- BRIDGE (Fretwell & Lucas 1970). If `N` people occupy every patch (`n i > 0`, `∑ n = N`)
and intake is equal (`= c`) across patches, then `c = ∑ Q / N` and `n` is input matching. -/
theorem equal_intake_unique [Nonempty ι] {Q n : ι → ℝ} (hQ : ∀ i, 0 < Q i) {N c : ℝ}
    (hn : ∀ i, 0 < n i) (hsum : ∑ i, n i = N) (heq : ∀ i, intake Q n i = c) :
    c = (∑ j, Q j) / N ∧ ∀ i, n i = inputMatching Q N i := by
  have hQi : ∀ i, Q i = c * n i := fun i => by
    have := heq i; unfold intake at this; rw [← this]; field_simp [(hn i).ne']
  have hS : ∑ j, Q j = c * N := by rw [← hsum, mul_sum]; exact sum_congr rfl fun i _ => hQi i
  have hSpos := sum_Q_pos hQ
  have hN : 0 < N := by rw [← hsum]; exact sum_pos (fun i _ => hn i) univ_nonempty
  have hc : 0 < c := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := heq i; unfold intake at this; rw [← this]; exact div_pos (hQ i) (hn i)
  refine ⟨by rw [hS]; field_simp, fun i => ?_⟩
  unfold inputMatching
  rw [hS, hQi i]
  field_simp

/-- PROVED. At input matching, if `δ > 0` people move into patch `j`, the intake there falls
below the common rate. -/
theorem no_gain_from_moving [Nonempty ι] {Q : ι → ℝ} (hQ : ∀ i, 0 < Q i) {N δ : ℝ}
    (hN : 0 < N) (hδ : 0 < δ) (j : ι) :
    Q j / (inputMatching Q N j + δ) < (∑ i, Q i) / N := by
  rw [← inputMatching_equal_intake hQ hN j]
  unfold intake
  have hm : 0 < inputMatching Q N j := by
    unfold inputMatching; exact div_pos (mul_pos hN (hQ j)) (sum_Q_pos hQ)
  exact div_lt_div_of_pos_left (hQ j) hm (by linarith)

end

end Anthro.Foraging.IdealFree
