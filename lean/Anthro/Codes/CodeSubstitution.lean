/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Codes substitute for personal ties

A person has social time `T`. A personal tie costs `τ > 0` per period to keep. A role code (a
role, title, kin term, or the rules of an institution) costs `σ > 0` to learn and keep, and
lets the person deal appropriately with every member of that role category, of size `n r`,
without a personal tie to any of them. Categories and personal ties are counted as disjoint.

## Model (DEFINITION)

A person keeps `t` personal ties and knows the set `K` of roles. Cost `t τ + |K| σ ≤ T`;
reach `t + ∑_{r ∈ K} n r`.

## Main results (PROVED)

* `feasible_iff`: alongside `t` ties (`t τ ≤ T`), the person can know any `K` with
  `|K| ≤ ⌊(T - t τ)/σ⌋` roles, and no more.
* `reach_le`: with every category of size at most `n̄`, reach is at most
  `t + ⌊(T - t τ)/σ⌋ · n̄`. The bound depends on category size, not on the time cost of people.
* `ties_only_bounded`: without codes, reach is at most `⌊T/τ⌋` (the flat, code-free limit).
* `reach_unbounded`: at fixed `T ≥ σ`, reach is unbounded as category size grows: the binding
  constraint is the number of roles, not the number of people.
* `swap_tie_for_code`: dropping `s` ties with `s τ ≥ σ` frees time for one more code; reach
  changes from `t + s + ∑_K n` to `t + n r + ∑_K n`, a gain iff `n r > s`.
* `code_beats_ties_iff` (ILLUSTRATION, a rearrangement): `1 / τ < n / σ ↔ σ / τ < n`. Read
  with `1 / τ` and `n / σ` as people per unit of time through ties and through one code; the
  statement does not mention `cost` or `reach`.
-/

namespace Anthro.Codes.CodeSubstitution

open Finset

noncomputable section

variable {R : ℕ}

/-- DEFINITION. Time cost of `t` ties and the roles `K`. -/
def cost (τ σ : ℝ) (t : ℕ) (K : Finset (Fin R)) : ℝ := t * τ + K.card * σ

/-- DEFINITION. Feasibility within the time budget `T`. -/
def Feasible (T τ σ : ℝ) (t : ℕ) (K : Finset (Fin R)) : Prop := cost τ σ t K ≤ T

/-- DEFINITION. Number of people the person can deal with appropriately. -/
def reach (n : Fin R → ℕ) (t : ℕ) (K : Finset (Fin R)) : ℕ := t + ∑ r ∈ K, n r

/-- PROVED. With `t τ ≤ T`, the roles `K` fit alongside `t` ties iff
`|K| ≤ ⌊(T - t τ)/σ⌋`. -/
theorem feasible_iff {T τ σ : ℝ} (hσ : 0 < σ) {t : ℕ} (ht : t * τ ≤ T) (K : Finset (Fin R)) :
    Feasible T τ σ t K ↔ K.card ≤ ⌊(T - t * τ) / σ⌋₊ := by
  unfold Feasible cost
  rw [Nat.le_floor_iff (div_nonneg (by linarith) hσ.le), le_div_iff₀ hσ]
  constructor <;> intro h <;> linarith

/-- PROVED. If every category has at most `n̄` members, reach is at most
`t + ⌊(T - t τ)/σ⌋ · n̄`. -/
theorem reach_le {T τ σ : ℝ} (hσ : 0 < σ) {n : Fin R → ℕ} {nbar : ℕ}
    (hn : ∀ r, n r ≤ nbar) {t : ℕ} {K : Finset (Fin R)} (hf : Feasible T τ σ t K) :
    reach n t K ≤ t + ⌊(T - t * τ) / σ⌋₊ * nbar := by
  have ht : t * τ ≤ T := by
    unfold Feasible cost at hf
    have : (0 : ℝ) ≤ K.card * σ := by positivity
    linarith
  have hK := (feasible_iff hσ ht K).mp hf
  unfold reach
  have : ∑ r ∈ K, n r ≤ K.card * nbar := by
    calc ∑ r ∈ K, n r ≤ ∑ _r ∈ K, nbar := sum_le_sum fun r _ => hn r
      _ = K.card * nbar := by rw [sum_const, smul_eq_mul]
  have h2 : K.card * nbar ≤ ⌊(T - t * τ) / σ⌋₊ * nbar := Nat.mul_le_mul_right _ hK
  omega

/-- PROVED. Without codes, reach is at most `⌊T/τ⌋`. -/
theorem ties_only_bounded {T τ σ : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T) (n : Fin R → ℕ) {t : ℕ}
    (hf : Feasible T τ σ t (∅ : Finset (Fin R))) : reach n t ∅ ≤ ⌊T / τ⌋₊ := by
  unfold Feasible cost at hf
  unfold reach
  simp only [card_empty, Nat.cast_zero, zero_mul, add_zero, sum_empty] at hf ⊢
  rw [Nat.le_floor_iff (div_nonneg hT hτ.le), le_div_iff₀ hτ]
  exact hf

/-- PROVED. At fixed time `T ≥ σ`, reach is unbounded in category size: for every `M` there
are category sizes and a feasible choice (no ties, one role) reaching more than `M` people. -/
theorem reach_unbounded {T τ σ : ℝ} (hσT : σ ≤ T) (hR : 0 < R) (M : ℕ) :
    ∃ n : Fin R → ℕ, ∃ K : Finset (Fin R), Feasible T τ σ 0 K ∧ M < reach n 0 K := by
  refine ⟨fun _ => M + 1, {⟨0, hR⟩}, ?_, ?_⟩
  · unfold Feasible cost; simp [hσT]
  · unfold reach; simp

/-- PROVED. Swapping ties for a code: if `t + s` ties and the roles `K` are feasible, `r ∉ K`,
and the `s` dropped ties free at least `σ` (`σ ≤ s τ`), then `t` ties with `insert r K` are
feasible, and the new reach plus `s` equals the old reach plus `n r`. -/
theorem swap_tie_for_code {T τ σ : ℝ} {n : Fin R → ℕ} {t s : ℕ} {K : Finset (Fin R)}
    {r : Fin R} (hr : r ∉ K) (hf : Feasible T τ σ (t + s) K) (hs : σ ≤ s * τ) :
    Feasible T τ σ t (insert r K) ∧ reach n t (insert r K) + s = reach n (t + s) K + n r := by
  constructor
  · unfold Feasible cost at *
    rw [card_insert_of_notMem hr]
    push_cast at *
    linarith
  · unfold reach
    rw [sum_insert hr]
    ring

/-- ILLUSTRATION (a rearrangement). For `0 < τ` and `0 < σ`, `1 / τ < n / σ ↔ σ / τ < n`.
Read with `1 / τ` as people per unit of time through ties and `n / σ` through one code for a
category of size `n`; the statement itself does not mention `cost` or `reach`. -/
theorem code_beats_ties_iff {τ σ n : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) :
    1 / τ < n / σ ↔ σ / τ < n := by
  rw [div_lt_div_iff₀ hτ hσ, div_lt_iff₀ hτ]
  constructor <;> intro h <;> linarith

end

end Anthro.Codes.CodeSubstitution
