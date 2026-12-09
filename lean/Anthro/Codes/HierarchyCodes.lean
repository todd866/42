/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Hierarchy and codes compose

Nested layers bound a population by `b^k` when no unit has more than `b` sub-units at each of
`k` levels (on the `socialstructure` branch: `card_le_pow_of_branching`). Codes let a person
deal with whole role categories without personal ties (`Anthro.Codes.CodeSubstitution`).
This module composes the two in a stylised exact model.

## Model (DEFINITION)

* Base unit: a person's `b` personal ties together with the members of the role categories
  whose codes are shared in the unit, `S = ∑_r n r` people in all (categories disjoint from
  the ties). Its size is `u 0 = b + S`.
* Each higher level joins `b` units of the level below, linked through representatives'
  personal ties: `u (l + 1) = b · u l`.

Comparison cases with the same `b` and number of levels `k + 1`:
flat (one unit of personal ties) `b`; codes only (one base unit) `b + S`; hierarchy only
(no codes) `b^(k+1)`.

## Main results (PROVED unless marked)

* `unitSize_eq`: `u k = b^k (b + S)`. With `S = ∑ n` over the codes' categories this is
  `b^k (b + ∑ n)` (`unitSize_codes`, ILLUSTRATION: an instance).
* `combined_ge`: `b^k (b + S)` is at least each of `b^(k+1)`, `b + S` and `b` (for `b ≥ 1`).
* `combined_gt_hierarchy`: strictly above hierarchy only iff `S > 0` (for `b ≥ 1`).
* `combined_gt_codes`: when `b ≥ 2` and `k ≥ 1`, strictly above the codes-only size `b + S`.
-/

namespace Anthro.Codes.HierarchyCodes

open Finset

/-- DEFINITION. Size of a level-`l` unit with branching `b` and base code reach `S`. -/
def unitSize (b S : ℕ) : ℕ → ℕ
  | 0 => b + S
  | l + 1 => b * unitSize b S l

/-- PROVED. Exact size: `u k = b^k (b + S)`. -/
theorem unitSize_eq (b S k : ℕ) : unitSize b S k = b ^ k * (b + S) := by
  induction k with
  | zero => simp [unitSize]
  | succ k ih => rw [unitSize, ih, pow_succ]; ring

/-- ILLUSTRATION (instance of `unitSize_eq`). With `R` codes for categories of sizes `n r`,
the top unit has `b^k (b + ∑ n)` members. -/
theorem unitSize_codes {R : ℕ} (b k : ℕ) (n : Fin R → ℕ) :
    unitSize b (∑ r, n r) k = b ^ k * (b + ∑ r, n r) := unitSize_eq b _ k

/-- PROVED. The composed size dominates hierarchy only, codes only and flat (for `b ≥ 1`). -/
theorem combined_ge {b : ℕ} (hb : 1 ≤ b) (S k : ℕ) :
    b ^ (k + 1) ≤ b ^ k * (b + S) ∧ b + S ≤ b ^ k * (b + S) ∧ b ≤ b ^ k * (b + S) := by
  have h1 : 1 ≤ b ^ k := Nat.one_le_pow _ _ hb
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_succ]; exact Nat.mul_le_mul_left _ (Nat.le_add_right b S)
  · calc b + S = 1 * (b + S) := by ring
      _ ≤ b ^ k * (b + S) := Nat.mul_le_mul_right _ h1
  · calc b ≤ b + S := Nat.le_add_right b S
      _ ≤ b ^ k * (b + S) := by
        calc b + S = 1 * (b + S) := by ring
          _ ≤ b ^ k * (b + S) := Nat.mul_le_mul_right _ h1

/-- PROVED. Codes add strictly to hierarchy iff they reach someone (`S > 0`), for `b ≥ 1`. -/
theorem combined_gt_hierarchy {b : ℕ} (hb : 1 ≤ b) (S k : ℕ) :
    b ^ (k + 1) < b ^ k * (b + S) ↔ 0 < S := by
  have h1 : 0 < b ^ k := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  rw [pow_succ, Nat.mul_lt_mul_left h1]
  omega

/-- PROVED. Hierarchy adds strictly to codes when `b ≥ 2` and there is at least one level
above the base (`k ≥ 1`). -/
theorem combined_gt_codes {b : ℕ} (hb : 2 ≤ b) {k : ℕ} (hk : 1 ≤ k) (S : ℕ) :
    b + S < b ^ k * (b + S) := by
  have h1 : 2 ≤ b ^ k := by
    calc 2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ k := Nat.pow_le_pow_right (by omega) hk
  nlinarith

end Anthro.Codes.HierarchyCodes
