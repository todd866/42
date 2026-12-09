/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Games.Core

set_option linter.unusedSectionVars false

/-!
# The value of commitment: committing to a mixed strategy never hurts the leader

In a finite two-player game, a leader commits to a mixed strategy `p`; the follower sees `p`
and plays a pure best reply, breaking ties in the leader's favour (the strong Stackelberg
convention). `commitValue p` is the leader's payoff from committing to `p`, and the Stackelberg
value is its supremum over all `p`.

* `nash_le_commitValue`: if `(p, q)` is a Nash equilibrium, committing to `p` gives the leader
  at least her equilibrium payoff `u₁(p, q)`.
* `nash_le_stackelberg`: so the Stackelberg value is at least every Nash payoff of the leader.
* `example_strict`: a 2 × 2 game with a Nash equilibrium (`example_nash`) in which every Nash
  equilibrium pays the leader `1` while committing to her dominated action pays her at least
  `2`; so (`example_stackelberg_strict`) every Nash payoff is strictly below the Stackelberg
  value.

## References
* T. C. Schelling, *The Strategy of Conflict*, Harvard University Press (1960).
* B. von Stengel & S. Zamir, *Leadership games with convex strategy sets*, Games Econ. Behav.
  69 (2010), 446–457.
-/

open Finset Games.Core Unification.Landauer

namespace Unification.Signalling.GameTheory.Commitment

noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- DEFINITION. `j` is a pure best reply of the follower to the leader's mixed strategy `p`. -/
def IsFollowerBR (G : BimatrixGame A B) (p : MixedStrategy A) (j : B) : Prop :=
  ∀ j', colPayoff G.u₂ p j' ≤ colPayoff G.u₂ p j

instance (G : BimatrixGame A B) (p : MixedStrategy A) : DecidablePred (IsFollowerBR G p) :=
  fun _ => Classical.dec _

/-- The follower's pure best replies. -/
def followerBR (G : BimatrixGame A B) (p : MixedStrategy A) : Finset B :=
  univ.filter (IsFollowerBR G p)

theorem followerBR_nonempty [Nonempty B] (G : BimatrixGame A B) (p : MixedStrategy A) :
    (followerBR G p).Nonempty := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image univ (colPayoff G.u₂ p) univ_nonempty
  exact ⟨j, Finset.mem_filter.mpr ⟨mem_univ _, fun j' => hj j' (mem_univ _)⟩⟩

/-- DEFINITION. The leader's payoff from committing to `p`, with ties broken in her favour. -/
def commitValue [Nonempty B] (G : BimatrixGame A B) (p : MixedStrategy A) : ℝ :=
  (followerBR G p).sup' (followerBR_nonempty G p) (colPayoff G.u₁ p)

/-- DEFINITION. The Stackelberg value: the best the leader can get by committing. -/
def stackelbergValue [Nonempty B] (G : BimatrixGame A B) : ℝ := ⨆ p, commitValue G p

/-- In a Nash equilibrium, every column the follower plays with positive probability is a pure
best reply. -/
theorem support_isFollowerBR {G : BimatrixGame A B} {p : MixedStrategy A} {q : MixedStrategy B}
    (h : G.IsNash p q) {j : B} (hj : 0 < q.prob j) : IsFollowerBR G p j := by
  have hle : ∀ j', colPayoff G.u₂ p j' ≤ bilinearPayoff G.u₂ p q := fun j' => by
    rw [← bilinearPayoff_pure_right]; exact h.2 _
  intro j'
  by_contra hlt
  push Not at hlt
  have hlt' : colPayoff G.u₂ p j < bilinearPayoff G.u₂ p q := lt_of_lt_of_le hlt (hle j')
  have : bilinearPayoff G.u₂ p q < bilinearPayoff G.u₂ p q := by
    calc bilinearPayoff G.u₂ p q = ∑ k, colPayoff G.u₂ p k * q.prob k :=
          bilinearPayoff_eq_sum_colPayoff _ _ _
      _ < ∑ k, bilinearPayoff G.u₂ p q * q.prob k := by
          apply Finset.sum_lt_sum
          · intro k _; exact mul_le_mul_of_nonneg_right (hle k) (q.nonneg k)
          · exact ⟨j, mem_univ _, mul_lt_mul_of_pos_right hlt' hj⟩
      _ = bilinearPayoff G.u₂ p q := by rw [← Finset.mul_sum, q.sum_eq_one, mul_one]
  exact lt_irrefl _ this

/-- BRIDGE. Committing to her equilibrium strategy gives the leader at least her Nash payoff. -/
theorem nash_le_commitValue [Nonempty B] {G : BimatrixGame A B} {p : MixedStrategy A}
    {q : MixedStrategy B} (h : G.IsNash p q) : bilinearPayoff G.u₁ p q ≤ commitValue G p := by
  rw [bilinearPayoff_eq_sum_colPayoff]
  calc ∑ k, colPayoff G.u₁ p k * q.prob k ≤ ∑ k, commitValue G p * q.prob k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rcases (q.nonneg k).lt_or_eq with hk | hk
        · refine mul_le_mul_of_nonneg_right ?_ (q.nonneg k)
          exact Finset.le_sup' (colPayoff G.u₁ p)
            (Finset.mem_filter.mpr ⟨mem_univ _, support_isFollowerBR h hk⟩)
        · rw [← hk]; simp
    _ = commitValue G p := by rw [← Finset.mul_sum, q.sum_eq_one, mul_one]

theorem commitValue_le [Nonempty B] (G : BimatrixGame A B) (p : MixedStrategy A) :
    commitValue G p ≤ ∑ i, ∑ j, |G.u₁ i j| := by
  unfold commitValue
  refine Finset.sup'_le _ _ fun j _ => ?_
  calc colPayoff G.u₁ p j = ∑ i, p.prob i * G.u₁ i j := rfl
    _ ≤ ∑ i, |G.u₁ i j| := Finset.sum_le_sum fun i _ => by
        calc p.prob i * G.u₁ i j ≤ p.prob i * |G.u₁ i j| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (p.nonneg i)
          _ ≤ 1 * |G.u₁ i j| :=
              mul_le_mul_of_nonneg_right (ProbDist.prob_le_one p i) (abs_nonneg _)
          _ = |G.u₁ i j| := one_mul _
    _ ≤ ∑ i, ∑ j, |G.u₁ i j| := by
        rw [Finset.sum_comm]
        exact Finset.single_le_sum (f := fun j => ∑ i, |G.u₁ i j|)
          (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (mem_univ j)

/-- BRIDGE (value of commitment). The Stackelberg value is at least the leader's payoff in
every Nash equilibrium. -/
theorem nash_le_stackelberg [Nonempty B] {G : BimatrixGame A B} {p : MixedStrategy A}
    {q : MixedStrategy B} (h : G.IsNash p q) : bilinearPayoff G.u₁ p q ≤ stackelbergValue G :=
  (nash_le_commitValue h).trans
    (le_ciSup (f := commitValue G) ⟨_, fun _ ⟨p', hp'⟩ => hp' ▸ commitValue_le G p'⟩ p)

/-! ### A strict example -/

/-- DEFINITION. Leader actions `0` (up) and `1` (down); follower actions `0` (left) and `1`
(right). Up strictly dominates down for the leader; the follower wants to match. -/
def exGame : BimatrixGame (Fin 2) (Fin 2) where
  u₁ i j := (if i = 0 then 1 else 0) + (if j = 1 then 2 else 0)
  u₂ i j := if i = j then 1 else 0

theorem ex_u₁ (p q : MixedStrategy (Fin 2)) :
    bilinearPayoff exGame.u₁ p q = p.prob 0 + 2 * q.prob 1 := by
  have hp := p.sum_eq_one; have hq := q.sum_eq_one
  rw [Fin.sum_univ_two] at hp hq
  simp [bilinearPayoff, exGame, Fin.sum_univ_two]
  linear_combination (p.prob 0) * hq + 2 * q.prob 1 * hp

theorem ex_u₂ (p q : MixedStrategy (Fin 2)) :
    bilinearPayoff exGame.u₂ p q = p.prob 0 * q.prob 0 + p.prob 1 * q.prob 1 := by
  simp [bilinearPayoff, exGame, Fin.sum_univ_two]

/-- ILLUSTRATION (unpacks `MixedStrategy.pure`). The point mass at `a`. -/
theorem pure_prob (a b : Fin 2) : (MixedStrategy.pure a).prob b = if b = a then 1 else 0 := by
  simp [MixedStrategy.pure, ProbDist.pointMass]

/-- PROVED. `(up, left)` is a Nash equilibrium of the example. -/
theorem example_nash : exGame.IsNash (MixedStrategy.pure 0) (MixedStrategy.pure 0) := by
  refine ⟨fun p' => ?_, fun q' => ?_⟩
  · rw [ex_u₁, ex_u₁]; simp [pure_prob]; exact ProbDist.prob_le_one p' 0
  · rw [ex_u₂, ex_u₂]; simp [pure_prob]; exact ProbDist.prob_le_one q' 0

/-- PROVED. In the example every Nash equilibrium pays the leader `1`, and committing to the
dominated action `down` pays her at least `2`. -/
theorem example_strict :
    (∀ p q, exGame.IsNash p q → bilinearPayoff exGame.u₁ p q = 1) ∧
      2 ≤ commitValue exGame (MixedStrategy.pure 1) := by
  constructor
  · intro p q h
    have h1 := h.1 (MixedStrategy.pure 0)
    rw [ex_u₁, ex_u₁] at h1
    simp [pure_prob] at h1
    have hp0 : p.prob 0 = 1 := le_antisymm (ProbDist.prob_le_one p 0) h1
    have hp := p.sum_eq_one
    rw [Fin.sum_univ_two, hp0] at hp
    have hp1 : p.prob 1 = 0 := by linarith
    have h2 := h.2 (MixedStrategy.pure 0)
    rw [ex_u₂, ex_u₂, hp0, hp1] at h2
    simp [pure_prob] at h2
    have hq := q.sum_eq_one
    rw [Fin.sum_univ_two] at hq
    rw [ex_u₁, hp0]
    have : q.prob 1 = 0 := by linarith [q.nonneg 1, ProbDist.prob_le_one q 0]
    rw [this]; norm_num
  · have hmem : (1 : Fin 2) ∈ followerBR exGame (MixedStrategy.pure 1) := by
      refine Finset.mem_filter.mpr ⟨mem_univ _, fun j' => ?_⟩
      fin_cases j' <;> simp [colPayoff, exGame, pure_prob]
    have := Finset.le_sup' (colPayoff exGame.u₁ (MixedStrategy.pure 1)) hmem
    refine le_trans ?_ this
    simp [colPayoff, exGame, pure_prob]

/-- PROVED. In the example every Nash payoff of the leader is strictly below the Stackelberg
value. -/
theorem example_stackelberg_strict (p q : MixedStrategy (Fin 2)) (h : exGame.IsNash p q) :
    bilinearPayoff exGame.u₁ p q < stackelbergValue exGame := by
  obtain ⟨hNash, h2⟩ := example_strict
  rw [hNash p q h]
  have := le_ciSup (f := commitValue exGame)
    ⟨_, fun _ ⟨p', hp'⟩ => hp' ▸ commitValue_le exGame p'⟩ (MixedStrategy.pure 1)
  unfold stackelbergValue
  linarith

end

end Unification.Signalling.GameTheory.Commitment

#print axioms Unification.Signalling.GameTheory.Commitment.support_isFollowerBR
#print axioms Unification.Signalling.GameTheory.Commitment.nash_le_commitValue
#print axioms Unification.Signalling.GameTheory.Commitment.nash_le_stackelberg
#print axioms Unification.Signalling.GameTheory.Commitment.example_nash
#print axioms Unification.Signalling.GameTheory.Commitment.example_strict
#print axioms Unification.Signalling.GameTheory.Commitment.example_stackelberg_strict
