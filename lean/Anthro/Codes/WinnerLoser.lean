/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Codes.Landau

/-!
# Winner and loser effects make a linear order absorbing

A stylised exact model of the winner–loser effect: Chase, Tovey, Spangler-Martin & Manfredonia
(2002, *Individual differences versus social dynamics in the formation of … dominance
hierarchies* [title abridged], PNAS 99, 5744–5749 [verify]) and Dugatkin (1997 [verify]) discuss the effect; the model below is
ours and is applied to human groups.

## Model (DEFINITION)

Each of `n` people has a standing `c i` (confidence, reputation for winning). In a round every
pair meets once, and the higher standing wins. Each win adds `w` and each loss subtracts `l`,
with `w + l ≥ 0` (a win never hurts more than a loss helps). With `r i` the number of people
`i` beats, the update is `c i ↦ c i + w · r i - l · (n - 1 - r i)`.

## Main results (PROVED)

* `rank_lt`: higher standing means strictly more wins in the round.
* `step_gap`: after a round the gap between two people grows by at least `w + l`.
* `traj_gap`: after `t` rounds, `c_j(t) - c_i(t) ≥ c_j - c_i + t (w + l)` whenever `c_i < c_j`.
* `traj_order_iff`: with distinct initial standings, the order of standings never changes:
  the contest tournament is the same in every round (absorbing).
* `traj_injective`: distinct standings stay distinct.
* `ofStanding_transitive`, `ofStanding_landau`: that tournament is transitive, so Landau's
  `h = 1` in every round (`n ≥ 2`).
-/

namespace Anthro.Codes.WinnerLoser

open Finset Anthro.Codes.Landau

noncomputable section

variable {n : ℕ}

/-- DEFINITION. Number of people `i` beats when the higher standing wins. -/
def rank (c : Fin n → ℝ) (i : Fin n) : ℝ := ((univ.filter fun j => c j < c i).card : ℝ)

/-- DEFINITION. One round with winner effect `w` and loser effect `l`. -/
def step (w l : ℝ) (c : Fin n → ℝ) : Fin n → ℝ :=
  fun i => c i + w * rank c i - l * ((n : ℝ) - 1 - rank c i)

/-- DEFINITION. Standings after `t` rounds. -/
def traj (w l : ℝ) (c : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => c
  | t + 1 => step w l (traj w l c t)

/-- PROVED. Higher standing means strictly more wins in the round. -/
theorem rank_lt {c : Fin n → ℝ} {i j : Fin n} (h : c i < c j) : rank c i + 1 ≤ rank c j := by
  unfold rank
  have hsub : univ.filter (fun k => c k < c i) ⊂ univ.filter (fun k => c k < c j) := by
    refine ⟨fun k hk => ?_, fun hsup => ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hk ⊢; linarith
    · have : i ∈ univ.filter (fun k => c k < c i) := hsup (by simp [h])
      simp at this
  have := card_lt_card hsub
  exact_mod_cast this

/-- PROVED. A round widens every gap by at least `w + l`. -/
theorem step_gap {w l : ℝ} (hwl : 0 ≤ w + l) {c : Fin n → ℝ} {i j : Fin n} (h : c i < c j) :
    c j - c i + (w + l) ≤ step w l c j - step w l c i := by
  unfold step
  have := rank_lt h
  nlinarith

/-- PROVED. After `t` rounds the gap has grown by at least `t (w + l)`. -/
theorem traj_gap {w l : ℝ} (hwl : 0 ≤ w + l) {c : Fin n → ℝ} {i j : Fin n} (h : c i < c j)
    (t : ℕ) : c j - c i + t * (w + l) ≤ traj w l c t j - traj w l c t i := by
  induction t with
  | zero => simp [traj]
  | succ t ih =>
    have hlt : traj w l c t i < traj w l c t j := by nlinarith
    have := step_gap hwl hlt
    simp only [traj]
    push_cast
    linarith

/-- PROVED. With distinct initial standings, the order never changes: the round's contest
outcomes are the same in every round. -/
theorem traj_order_iff {w l : ℝ} (hwl : 0 ≤ w + l) {c : Fin n → ℝ} (hc : Function.Injective c)
    (t : ℕ) (i j : Fin n) : traj w l c t i < traj w l c t j ↔ c i < c j := by
  have fwd : ∀ a b, c a < c b → traj w l c t a < traj w l c t b := fun a b hab => by
    have := traj_gap hwl hab t
    have : (0 : ℝ) ≤ t * (w + l) := by positivity
    linarith
  refine ⟨fun h => ?_, fwd i j⟩
  rcases lt_trichotomy (c i) (c j) with h1 | h1 | h1
  · exact h1
  · rw [hc h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd (fwd j i h1) (not_lt.mpr h.le)

/-- DEFINITION. The contest tournament of distinct standings: the higher standing wins. -/
def ofStanding (c : Fin n → ℝ) (hc : Function.Injective c) : Tournament n where
  beats i j := decide (c j < c i)
  irrefl i := by simp
  asymm i j h := by simp only [decide_eq_true_eq] at h; simp [h.le]
  total i j hij := by
    rcases lt_or_gt_of_ne (fun h => hij (hc h)) with h | h
    · right; simpa using h
    · left; simpa using h

/-- PROVED. The contest tournament of distinct standings is transitive. -/
theorem ofStanding_transitive (c : Fin n → ℝ) (hc : Function.Injective c) :
    (ofStanding c hc).IsTransitive := by
  intro i j k h1 h2
  simp only [ofStanding, decide_eq_true_eq] at h1 h2 ⊢
  linarith

/-- PROVED. Distinct standings stay distinct. -/
theorem traj_injective {w l : ℝ} (hwl : 0 ≤ w + l) {c : Fin n → ℝ} (hc : Function.Injective c)
    (t : ℕ) : Function.Injective (traj w l c t) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (fun h => hne (hc h)) with h | h
  · have := (traj_order_iff hwl hc t i j).mpr h; rw [hij] at this; exact lt_irrefl _ this
  · have := (traj_order_iff hwl hc t j i).mpr h; rw [hij] at this; exact lt_irrefl _ this

/-- PROVED. The contest tournament after `t` rounds is the initial one, and Landau's `h` is
`1` in every round (`n ≥ 2`). -/
theorem ofStanding_landau {w l : ℝ} (hwl : 0 ≤ w + l) {c : Fin n → ℝ}
    (hc : Function.Injective c) (hn : 2 ≤ n) (t : ℕ) :
    (∀ i j, (ofStanding _ (traj_injective hwl hc t)).beats i j = (ofStanding c hc).beats i j) ∧
    landau n (ofStanding _ (traj_injective hwl hc t)).score = 1 := by
  refine ⟨fun i j => ?_, ((ofStanding _ (traj_injective hwl hc t)).landau_eq_one_iff hn).mpr
    (ofStanding_transitive _ (traj_injective hwl hc t))⟩
  simp only [ofStanding]
  exact decide_eq_decide.mpr (traj_order_iff hwl hc t j i)

end

end Anthro.Codes.WinnerLoser
