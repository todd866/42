/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic

/-!
# The Trivers–Willard condition threshold

Trivers & Willard (1973, *Natural selection of parental ability to vary the sex ratio of
offspring*, Science 179, 90–92 [verify]).

## Model and assumptions (stated exactly)

A parent's condition is a real number `c`. A son raised by a parent in condition `c` yields
`S c` expected grandchildren, and a daughter `D c`.
* (A1) A son and a daughter cost the parent the same. The parent splits a fixed investment,
  with share `s ∈ [0, 1]` to sons, so it gets `G c s = s S c + (1 - s) D c` grandchildren.
* (A2) Offspring prospects depend on parental condition only through `S` and `D`. The
  population-level returns to each sex (Fisherian mating values) are held fixed inside `S`
  and `D`; frequency dependence is not modelled.
* (A3) Sons' success varies more with condition: `S - D` is strictly increasing.
* (A4) `S - D` is continuous, and is negative at some condition and positive at another.

## Main results

* `allSons_optimal_iff`, `allSons_unique_optimum_iff` (PROVED): investing everything in sons
  maximises `G c` over `s ∈ [0, 1]` iff `D c ≤ S c`, and is the unique maximiser iff
  `D c < S c`.
* `tw_threshold` (BRIDGE): under (A3)–(A4) there is exactly one condition `c₀` with
  `S c₀ = D c₀`. Above it sons are strictly better, below it daughters.
* `tw_sons_iff` (PROVED): given the threshold biconditional for `c₀` (supplied by
  `tw_threshold` under (A3)–(A4)), all-sons investment is the unique optimum iff `c > c₀`.
  (A2) is not a Lean hypothesis.
* `tw_linear_threshold` (PROVED): for linear `S c = aₛ + bₛ c`, `D c = a_d + b_d c` with
  `bₛ > b_d`, `D c < S c` iff `(a_d - aₛ)/(bₛ - b_d) < c`.
-/

namespace Anthro.Family.TriversWillard

open Set

noncomputable section

/-- DEFINITION. Expected grandchildren when the share `s` of investment goes to sons. -/
def grandchildren (S D : ℝ → ℝ) (c s : ℝ) : ℝ := s * S c + (1 - s) * D c

/-- PROVED. All-sons investment maximises grandchildren iff a son is worth at least a
daughter. -/
theorem allSons_optimal_iff (S D : ℝ → ℝ) (c : ℝ) :
    (∀ s ∈ Icc (0 : ℝ) 1, grandchildren S D c s ≤ grandchildren S D c 1) ↔ D c ≤ S c := by
  unfold grandchildren
  constructor
  · intro h
    have := h 0 ⟨le_rfl, zero_le_one⟩
    linarith
  · intro h s hs
    nlinarith [hs.1, hs.2]

/-- PROVED. All-sons investment is the unique maximiser iff a son is worth strictly more. -/
theorem allSons_unique_optimum_iff (S D : ℝ → ℝ) (c : ℝ) :
    (∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 → grandchildren S D c s < grandchildren S D c 1) ↔
      D c < S c := by
  unfold grandchildren
  constructor
  · intro h
    have := h 0 ⟨le_rfl, zero_le_one⟩ zero_ne_one
    linarith
  · intro h s hs hs1
    have : s < 1 := lt_of_le_of_ne hs.2 hs1
    nlinarith

/-- BRIDGE (Trivers & Willard 1973). Under (A3)–(A4) there is a unique condition threshold
`c₀`: a son is worth strictly more than a daughter iff `c > c₀`, strictly less iff
`c < c₀`. -/
theorem tw_threshold {S D : ℝ → ℝ} (hmono : StrictMono fun c => S c - D c)
    (hcont : Continuous fun c => S c - D c)
    (hlo : ∃ c, S c < D c) (hhi : ∃ c, D c < S c) :
    ∃! c₀, S c₀ = D c₀ ∧ ∀ c, (D c < S c ↔ c₀ < c) ∧ (S c < D c ↔ c < c₀) := by
  obtain ⟨a, ha⟩ := hlo
  obtain ⟨b, hb⟩ := hhi
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    have := hmono h
    simp only at this
    linarith
  obtain ⟨c₀, -, hc₀⟩ := intermediate_value_Icc hab hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (S a - D a) (S b - D b) from ⟨by linarith, by linarith⟩)
  simp only at hc₀
  have hiff : ∀ c, (D c < S c ↔ c₀ < c) ∧ (S c < D c ↔ c < c₀) := by
    intro c
    have h1 : (0 : ℝ) < S c - D c ↔ S c₀ - D c₀ < S c - D c := by rw [hc₀]
    have h2 : S c - D c < 0 ↔ S c - D c < S c₀ - D c₀ := by rw [hc₀]
    refine ⟨?_, ?_⟩
    · rw [← sub_pos, h1]; exact hmono.lt_iff_lt
    · rw [← sub_neg, h2]; exact hmono.lt_iff_lt
  refine ⟨c₀, ⟨by linarith, hiff⟩, fun c' ⟨hc', _⟩ => ?_⟩
  have : S c' - D c' = S c₀ - D c₀ := by rw [hc₀]; linarith
  exact hmono.injective this

/-- PROVED. Given the threshold biconditional `hc₀` for `c₀` (as `tw_threshold` supplies under
(A3)–(A4)), investing only in sons is the unique optimum iff `c > c₀`. -/
theorem tw_sons_iff {S D : ℝ → ℝ} {c₀ : ℝ}
    (hc₀ : ∀ c, (D c < S c ↔ c₀ < c) ∧ (S c < D c ↔ c < c₀)) (c : ℝ) :
    (∀ s ∈ Icc (0 : ℝ) 1, s ≠ 1 → grandchildren S D c s < grandchildren S D c 1) ↔ c₀ < c :=
  (allSons_unique_optimum_iff S D c).trans (hc₀ c).1

/-- PROVED. Linear prospects with `b_d < bₛ`: `a_d + b_d c < aₛ + bₛ c` iff
`(a_d - aₛ)/(bₛ - b_d) < c`. -/
theorem tw_linear_threshold {as bs ad bd : ℝ} (hb : bd < bs) (c : ℝ) :
    ad + bd * c < as + bs * c ↔ (ad - as) / (bs - bd) < c := by
  rw [div_lt_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

end

end Anthro.Family.TriversWillard
