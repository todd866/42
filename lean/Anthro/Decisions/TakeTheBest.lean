/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# Take-the-best and weighted linear rules on binary cues

Paired comparison with `n` binary cues, cue `0` first in the order of validity. An
object is a cue profile `a : Fin n → Bool`.

* **Take-the-best** (`ttb`, DEFINITION): look up cues in order; at the first cue that
  discriminates (`a i ≠ b i`), choose the object with the positive value; if no cue
  discriminates, return `eq` (guess). The definition uses no weights.
* **Weighted linear rule** (DEFINITION): with weights `w`, score
  `score w a = ∑ i, (if a i then w i else 0)` and compare scores.
* **Non-compensatory weights** (`Noncompensatory`, DEFINITION): every weight strictly
  exceeds the sum of all later weights, `∑_{j > i} w j < w i`.

## Main results

* `linear_eq_ttb_of_noncompensatory` (BRIDGE: L. Martignon, U. Hoffrage (2002),
  *Fast, frugal, and fit: Simple heuristics for paired comparison*, Theory and Decision
  **52**, 29–71 [verify theorem numbering]): with non-compensatory weights the linear
  rule and take-the-best return the same ordering on every pair of profiles, ties
  included.
* `noncompensatory_of_linear_eq_ttb` (PROVED): conversely, if a weighted linear rule
  agrees with take-the-best on every pair, its weights are non-compensatory. Witness
  pair: the profile with only cue `i` against the profile with exactly the cues after `i`.
* `linear_eq_ttb_iff` (PROVED): the two together. A weighted linear rule agrees with
  take-the-best on every pair of profiles iff its weights are non-compensatory.
* `Noncompensatory.pos` (PROVED): non-compensatory weights are positive.
-/

namespace Unification.Anthro.Decisions.TakeTheBest

open Finset
open scoped BigOperators

/-- DEFINITION. Take-the-best on `n` ordered binary cues: `gt` chooses the first object,
`lt` the second, `eq` means no cue discriminates. -/
def ttb : (n : ℕ) → (Fin n → Bool) → (Fin n → Bool) → Ordering
  | 0, _, _ => .eq
  | n + 1, a, b =>
    if a 0 = b 0 then ttb n (Fin.tail a) (Fin.tail b) else if a 0 then .gt else .lt

/-- DEFINITION. Weighted additive score of a binary profile. -/
def score {n : ℕ} (w : Fin n → ℝ) (a : Fin n → Bool) : ℝ :=
  ∑ i, if a i then w i else 0

/-- DEFINITION. The weighted linear rule's verdict on a pair. -/
noncomputable def linearRule {n : ℕ} (w : Fin n → ℝ) (a b : Fin n → Bool) : Ordering :=
  compare (score w a) (score w b)

/-- DEFINITION. Non-compensatory weights: each weight exceeds the sum of all later ones. -/
def Noncompensatory {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, ∑ j ∈ univ.filter (fun j => i < j), w j < w i

/-! ### Take-the-best: first discriminating cue -/

/-- PROVED. If the profiles agree before cue `i`, and cue `i` is positive for `a` and
negative for `b`, take-the-best chooses `a`. -/
theorem ttb_eq_gt_of_first {n : ℕ} (a b : Fin n → Bool) (i : Fin n)
    (hpre : ∀ j : Fin n, j < i → a j = b j) (ha : a i = true) (hb : b i = false) :
    ttb n a b = .gt := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    unfold ttb
    by_cases hi : i = 0
    · subst hi; simp [ha, hb]
    · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi
      have h0 : a 0 = b 0 := hpre 0 (Fin.succ_pos i')
      rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
      exact ih (Fin.tail a) (Fin.tail b) i'
        (fun j hj => hpre j.succ (Fin.succ_lt_succ_iff.mpr hj)) ha hb

lemma ttb_self {n : ℕ} (a : Fin n → Bool) : ttb n a a = .eq := by
  induction n with
  | zero => rfl
  | succ n ih => unfold ttb; simp [ih]

/-! ### Score lemmas -/

lemma score_succ {n : ℕ} (w : Fin (n + 1) → ℝ) (a : Fin (n + 1) → Bool) :
    score w a = (if a 0 then w 0 else 0) + score (Fin.tail w) (Fin.tail a) := by
  unfold score
  rw [Fin.sum_univ_succ]
  rfl

lemma score_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (a : Fin n → Bool) :
    0 ≤ score w a :=
  sum_nonneg fun i _ => by split_ifs <;> simp [hw i]

lemma score_le_sum {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (a : Fin n → Bool) :
    score w a ≤ ∑ i, w i :=
  sum_le_sum fun i _ => by split_ifs <;> simp [hw i]

lemma sum_filter_succ_lt {n : ℕ} (f : Fin (n + 1) → ℝ) (i : Fin n) :
    ∑ j ∈ univ.filter (fun j => i.succ < j), f j =
      ∑ j ∈ univ.filter (fun j => i < j), f j.succ := by
  rw [sum_filter, sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_lt_succ_iff]

lemma sum_filter_zero_lt {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ j ∈ univ.filter (fun j => (0 : Fin (n + 1)) < j), f j = ∑ j : Fin n, f j.succ := by
  rw [sum_filter, Fin.sum_univ_succ]
  simp [Fin.succ_pos]

lemma Noncompensatory.tail {n : ℕ} {w : Fin (n + 1) → ℝ} (h : Noncompensatory w) :
    Noncompensatory (Fin.tail w) := by
  intro i
  have := h i.succ
  rw [sum_filter_succ_lt] at this
  exact this

/-- PROVED. Non-compensatory weights are positive. -/
theorem Noncompensatory.pos {n : ℕ} {w : Fin n → ℝ} (h : Noncompensatory w) :
    ∀ i, 0 < w i := by
  have key : ∀ m : ℕ, ∀ i : Fin n, n ≤ i.val + m → 0 < w i := by
    intro m
    induction m with
    | zero => intro i hi; exact absurd i.isLt (by omega)
    | succ m ih =>
      intro i hi
      have hlater : 0 ≤ ∑ j ∈ univ.filter (fun j => i < j), w j :=
        sum_nonneg fun j hj => by
          have hij : i < j := (mem_filter.mp hj).2
          exact (ih j (by have := Fin.lt_def.mp hij; omega)).le
      exact lt_of_le_of_lt hlater (h i)
  intro i
  exact key n i (by omega)

/-! ### Agreement -/

/-- BRIDGE (Martignon & Hoffrage 2002). With non-compensatory weights the weighted
linear rule and take-the-best give the same verdict on every pair of binary profiles. -/
theorem linear_eq_ttb_of_noncompensatory {n : ℕ} {w : Fin n → ℝ} (h : Noncompensatory w)
    (a b : Fin n → Bool) : linearRule w a b = ttb n a b := by
  induction n with
  | zero => simp [linearRule, score, ttb]
  | succ n ih =>
    have htail := ih h.tail (Fin.tail a) (Fin.tail b)
    have hpos := h.pos
    have hpos' : ∀ i, 0 ≤ Fin.tail w i := fun i => (hpos i.succ).le
    have hw0 : ∑ j : Fin n, Fin.tail w j < w 0 := by
      have := h 0; rw [sum_filter_zero_lt] at this; exact this
    unfold linearRule at htail ⊢
    rw [score_succ, score_succ]
    unfold ttb
    by_cases h0 : a 0 = b 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h0), h0, ← htail]
      rcases lt_trichotomy (score (Fin.tail w) (Fin.tail a)) (score (Fin.tail w) (Fin.tail b))
        with hl | he | hg
      · rw [compare_lt_iff_lt.mpr hl, compare_lt_iff_lt.mpr (by linarith)]
      · rw [compare_eq_iff_eq.mpr he, compare_eq_iff_eq.mpr (by rw [he])]
      · rw [compare_gt_iff_gt.mpr hg, compare_gt_iff_gt.mpr (by linarith)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
      have hA0 := score_nonneg hpos' (Fin.tail a)
      have hB0 := score_nonneg hpos' (Fin.tail b)
      have hA1 := score_le_sum hpos' (Fin.tail a)
      have hB1 := score_le_sum hpos' (Fin.tail b)
      cases ha : a 0 <;> cases hb : b 0
      · exact absurd (ha.trans hb.symm) h0
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact compare_lt_iff_lt.mpr (by linarith)
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact compare_gt_iff_gt.mpr (by linarith)
      · exact absurd (ha.trans hb.symm) h0

/-- PROVED. Converse: a weighted linear rule that agrees with take-the-best on every
pair of binary profiles has non-compensatory weights. -/
theorem noncompensatory_of_linear_eq_ttb {n : ℕ} {w : Fin n → ℝ}
    (hagree : ∀ a b : Fin n → Bool, linearRule w a b = ttb n a b) : Noncompensatory w := by
  intro i
  let a : Fin n → Bool := fun j => decide (j = i)
  let b : Fin n → Bool := fun j => decide (i < j)
  have httb : ttb n a b = .gt :=
    ttb_eq_gt_of_first a b i
      (fun j hj => by simp [a, b, ne_of_lt hj, not_lt.mpr hj.le])
      (by simp [a]) (by simp [b])
  have hsa : score w a = w i := by
    unfold score; simp [a]
  have hsb : score w b = ∑ j ∈ univ.filter (fun j => i < j), w j := by
    unfold score; rw [sum_filter]; simp [b]
  have := hagree a b
  rw [httb] at this
  unfold linearRule at this
  rw [compare_gt_iff_gt, hsa, hsb] at this
  exact this

/-- PROVED. A weighted linear rule reproduces take-the-best on every pair of binary
profiles if and only if its weights are non-compensatory. -/
theorem linear_eq_ttb_iff {n : ℕ} (w : Fin n → ℝ) :
    (∀ a b : Fin n → Bool, linearRule w a b = ttb n a b) ↔ Noncompensatory w :=
  ⟨noncompensatory_of_linear_eq_ttb, fun h a b => linear_eq_ttb_of_noncompensatory h a b⟩

end Unification.Anthro.Decisions.TakeTheBest
