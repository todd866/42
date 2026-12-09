/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Legitimacy: a settlement no major power wants to revise

A stylised reading of the idea of a legitimate order in H. Kissinger, *A World Restored* (1957)
[verify]: an order is stable when the leader of every major power does at least as well inside it
as by trying to overturn it. The model is not his. The index `i` labels a payoff; the persons who
decide are the leaders.

Model (DEFINITION). Powers `ι` (finite) share a settlement worth `V`. An order gives power `i` the
payoff `o i`, with `∑ o = V`. The leader of `i` can instead try to revise the order, with expected
payoff `r i` (the revision value). The order is *stable* iff `r i ≤ o i` for every `i`.

* `stable_exists_iff` (PROVED): with at least one power, a stable order including every power
  exists iff `∑ r ≤ V`.
* `excluded_stable_iff` (PROVED): with some power other than `d`, a stable order that gives a
  defeated power `d` nothing exists iff `r d ≤ 0` and the others' revision values sum to at most
  `V`.
* `inclusion_stabilises_iff` (PROVED): with some power other than `d`, including `d` makes a stable
  order possible where excluding it does not iff `∑ r ≤ V` and (`r d > 0` or the others' revision values exceed `V`); with
  `r d ≥ 0` the second case cannot arise, so the condition is `0 < r d` and `∑ r ≤ V`.

Reading (THESIS): a settlement that includes a defeated power with something to gain from revision
(the reading usually given of the settlement of 1815) can be stable where a punitive one cannot.
-/

namespace FortyTwo.Law.War.Legitimacy

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **PROVED. Allocating among a nonempty set of powers.** For a nonempty finset `T`, there is
`o` with `∑_T o = V` and `r i ≤ o i` on `T` iff `∑_T r ≤ V`. -/
theorem alloc_iff (T : Finset ι) (hT : T.Nonempty) (r : ι → ℝ) (V : ℝ) :
    (∃ o : ι → ℝ, ∑ i ∈ T, o i = V ∧ ∀ i ∈ T, r i ≤ o i) ↔ ∑ i ∈ T, r i ≤ V := by
  constructor
  · rintro ⟨o, hs, ho⟩
    rw [← hs]; exact sum_le_sum ho
  · intro h
    have hc : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    refine ⟨fun i => r i + (V - ∑ j ∈ T, r j) / T.card, ?_, fun i _ => ?_⟩
    · rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      field_simp
      ring
    · have : 0 ≤ (V - ∑ j ∈ T, r j) / T.card := div_nonneg (by linarith) hc.le
      linarith

/-- **DEFINITION. A stable order.** -/
def StableOrder (r : ι → ℝ) (V : ℝ) (o : ι → ℝ) : Prop := ∑ i, o i = V ∧ ∀ i, r i ≤ o i

omit [DecidableEq ι] in
/-- **PROVED. Stability with every power included.** With at least one power, a stable order
exists iff `∑ r ≤ V`. -/
theorem stable_exists_iff [Nonempty ι] (r : ι → ℝ) (V : ℝ) :
    (∃ o, StableOrder r V o) ↔ ∑ i, r i ≤ V := by
  have := alloc_iff (univ : Finset ι) univ_nonempty r V
  simpa [StableOrder] using this

/-- **PROVED. Stability with the defeated power `d` excluded** (given nothing). With some other
power present, such an order exists iff `r d ≤ 0` and `∑_{i ≠ d} r i ≤ V`. -/
theorem excluded_stable_iff (r : ι → ℝ) (V : ℝ) (d : ι) (h2 : (univ.erase d).Nonempty) :
    (∃ o, o d = 0 ∧ StableOrder r V o) ↔ r d ≤ 0 ∧ ∑ i ∈ univ.erase d, r i ≤ V := by
  constructor
  · rintro ⟨o, hd, hs, ho⟩
    refine ⟨hd ▸ ho d, ?_⟩
    rw [← add_sum_erase _ _ (mem_univ d), hd, zero_add] at hs
    rw [← hs]; exact sum_le_sum (fun i _ => ho i)
  · rintro ⟨hrd, hsum⟩
    obtain ⟨o', hs', ho'⟩ := (alloc_iff _ h2 r V).mpr hsum
    refine ⟨fun i => if i = d then 0 else o' i, by simp, ?_, fun i => ?_⟩
    · rw [← add_sum_erase _ _ (mem_univ d)]
      simp only [ite_true, zero_add]
      rw [← hs']
      apply sum_congr rfl
      intro i hi
      simp [ne_of_mem_erase hi]
    · by_cases hi : i = d
      · subst hi; simpa using hrd
      · simp only [hi, ite_false]; exact ho' i (mem_erase.mpr ⟨hi, mem_univ i⟩)

/-- **PROVED. When inclusion restores stability.** Some stable order exists but none that
excludes `d` iff `∑ r ≤ V` and (`0 < r d` or `V < ∑_{i ≠ d} r i`). -/
theorem inclusion_stabilises_iff (r : ι → ℝ) (V : ℝ) (d : ι) (h2 : (univ.erase d).Nonempty) :
    ((∃ o, StableOrder r V o) ∧ ¬ ∃ o, o d = 0 ∧ StableOrder r V o) ↔
      ∑ i, r i ≤ V ∧ (0 < r d ∨ V < ∑ i ∈ univ.erase d, r i) := by
  have : Nonempty ι := ⟨d⟩
  rw [stable_exists_iff, excluded_stable_iff r V d h2, not_and_or, not_le, not_le]

/-- **PROVED. The case of a defeated power with a positive revision value.** If `r d > 0` and
`∑ r ≤ V`, the inclusive order can be stable and no exclusive one is. -/
theorem inclusion_stabilises (r : ι → ℝ) (V : ℝ) (d : ι) (h2 : (univ.erase d).Nonempty)
    (hd : 0 < r d) (hV : ∑ i, r i ≤ V) :
    (∃ o, StableOrder r V o) ∧ ¬ ∃ o, o d = 0 ∧ StableOrder r V o :=
  (inclusion_stabilises_iff r V d h2).mpr ⟨hV, Or.inl hd⟩

end FortyTwo.Law.War.Legitimacy
