/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# The lock-in trap: commitments that force a negative-sum war

After Schelling (1960, 1966) [verify]. Stylised; the leaders are persons. The THESIS reading is
the run-up to the First World War: threats are cheap to make and, once backed by commitment
devices, lock their makers into carrying them out.

## (a) Chicken with irreversible commitment

Outcomes for each leader: win `W` (commit while the other yields), tie `T` (neither commits),
lose `L` (yield to a commitment), crash `X` (both commit), with `W > T > L > X` (DEFINITION).
Leader 1 moves first; leader 2 sees the move.

* `spe_iff` (PROVED): a profile is a subgame-perfect equilibrium iff leader 2 yields after a
  commitment and commits after a wait, and leader 1 commits. The first to commit wins.
* `crash_worst` (PROVED): if both commit, each gets `X`, less than every other outcome.

## (b) Commitment devices

Leader 1 stands or backs down; if he stands, leader 2 stands (war: `w₁, w₂`) or backs down (1
gets `v₁`, 2 gets `k₂ - b₂`); if 1 backs down he gets `k₁ - b₁`. `b_i ≥ 0` is the cost of backing
down created by mobilisation schedules, public guarantees and reputation (DEFINITION). Ties go to
backing down.

* `war_iff` (PROVED): on the subgame-perfect path war occurs iff `b₂ > k₂ - w₂` and
  `b₁ > k₁ - w₁`: both backing-down costs exceed the gap between conceding and fighting.
* `one_sided_wins` (PROVED): if leader 2 is not locked in (`b₂ ≤ k₂ - w₂`) and `v₁ > k₁ - b₁`,
  leader 1 stands and leader 2 backs down: a commitment by one side alone wins without war.

## (c) Chain-ganging

Guarantees link `k` allies, each of whom independently triggers war with probability `p i`.

* `chain_prob_succ` (PROVED): adding an ally changes the war probability `1 - ∏ (1 - p i)` by
  exactly `p k·∏_{i<k}(1 - p i)` (an identity, any `p`).
* `chain_strictMono` (PROVED): the war probability strictly increases if `p k > 0` and every
  earlier `p i < 1`.
* `chain_ge_each` (PROVED): with every `p i ∈ [0, 1]`, the war probability is at least each
  ally's own `p j`.

## (d) Reciprocal fear of surprise attack

Schelling, *The Strategy of Conflict* (1960), ch. 9 [verify].

Both wait: `P` each. One strikes first: `w + f` for the striker, `w - f` for the victim. Both
strike: `w` each (DEFINITION).

* `preempt_dominant_iff` (PROVED): striking is strictly dominant iff `0 < f` and `P - w < f`.
* `preempt_trap` (PROVED): if `w < P` and `P - w < f`, then `P < w + f` and `w - f < w`
  (striking is strictly dominant). Reading (THESIS): both strike and each gets `w`, less than
  the `P` of mutual waiting; no strategy profile is defined here.
-/

namespace FortyTwo.Law.War.Trap

/-! ## (a) Chicken -/

/-- **DEFINITION. Leader 1's payoff** when 1 commits (`a`) and 2 commits (`b`). -/
def u₁ (W T L X : ℝ) : Bool → Bool → ℝ
  | true, true => X
  | true, false => W
  | false, true => L
  | false, false => T

/-- **DEFINITION. Leader 2's payoff** (symmetric). -/
def u₂ (W T L X : ℝ) (a b : Bool) : ℝ := u₁ W T L X b a

/-- **DEFINITION. Subgame perfection** of leader 1's move `a` and leader 2's plan `s`. -/
def SPE (W T L X : ℝ) (a : Bool) (s : Bool → Bool) : Prop :=
  (∀ a' b, u₂ W T L X a' b ≤ u₂ W T L X a' (s a')) ∧ ∀ a', u₁ W T L X a' (s a') ≤ u₁ W T L X a (s a)

/-- **PROVED. The first to commit wins.** With `W > T > L > X`, a profile is subgame-perfect iff
`s true = false`, `s false = true` and `a = true`. -/
theorem spe_iff {W T L X : ℝ} (hWT : T < W) (hTL : L < T) (hLX : X < L) (a : Bool)
    (s : Bool → Bool) : SPE W T L X a s ↔ s true = false ∧ s false = true ∧ a = true := by
  constructor
  · rintro ⟨h2, h1⟩
    have st : s true = false := by
      by_contra h
      have h' : s true = true := by simpa using h
      have := h2 true false
      simp [u₂, u₁, h'] at this; linarith
    have sf : s false = true := by
      by_contra h
      have h' : s false = false := by simpa using h
      have := h2 false true
      simp [u₂, u₁, h'] at this; linarith
    refine ⟨st, sf, ?_⟩
    by_contra h
    have h' : a = false := by simpa using h
    have := h1 true
    simp [u₁, st, sf, h'] at this; linarith
  · rintro ⟨st, sf, rfl⟩
    refine ⟨fun a' b => ?_, fun a' => ?_⟩
    · cases a' <;> cases b <;> simp [u₂, u₁, st, sf] <;> linarith
    · cases a' <;> simp [u₁, st, sf]; linarith

/-- **PROVED. The crash is the worst outcome for both.** -/
theorem crash_worst {W T L X : ℝ} (hWT : T < W) (hTL : L < T) (hLX : X < L) (a b : Bool)
    (hab : ¬ (a = true ∧ b = true)) :
    u₁ W T L X true true < u₁ W T L X a b ∧ u₂ W T L X true true < u₂ W T L X a b := by
  cases a <;> cases b <;> simp_all [u₁, u₂]
  all_goals linarith

/-! ## (b) Commitment devices -/

/-- **DEFINITION. Leader 2 stands** after leader 1 stands iff war beats backing down. -/
def FollowerStands (w₂ k₂ b₂ : ℝ) : Prop := k₂ - b₂ < w₂

open Classical in
/-- **DEFINITION. Leader 1 stands** iff standing beats backing down, given leader 2's response. -/
def LeaderStands (w₁ v₁ k₁ b₁ w₂ k₂ b₂ : ℝ) : Prop :=
  if FollowerStands w₂ k₂ b₂ then k₁ - b₁ < w₁ else k₁ - b₁ < v₁

/-- **PROVED. When commitment devices force war.**
War occurs on the subgame-perfect path iff `k₂ - w₂ < b₂` and `k₁ - w₁ < b₁`. -/
theorem war_iff {w₁ v₁ k₁ b₁ w₂ k₂ b₂ : ℝ} :
    (LeaderStands w₁ v₁ k₁ b₁ w₂ k₂ b₂ ∧ FollowerStands w₂ k₂ b₂) ↔
      k₂ - w₂ < b₂ ∧ k₁ - w₁ < b₁ := by
  unfold LeaderStands FollowerStands
  constructor
  · rintro ⟨h1, h2⟩
    simp only [h2, ite_true] at h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h2, h1⟩
    have h2' : k₂ - b₂ < w₂ := by linarith
    exact ⟨by simp only [h2', ite_true]; linarith, h2'⟩

/-- **PROVED. A one-sided commitment wins.** If leader 2 is not locked in (`b₂ ≤ k₂ - w₂`) and
`k₁ - b₁ < v₁`, leader 1 stands and leader 2 backs down: leader 1 gets `v₁` without war. -/
theorem one_sided_wins {w₁ v₁ k₁ b₁ w₂ k₂ b₂ : ℝ} (h2 : b₂ ≤ k₂ - w₂) (h1 : k₁ - b₁ < v₁) :
    LeaderStands w₁ v₁ k₁ b₁ w₂ k₂ b₂ ∧ ¬ FollowerStands w₂ k₂ b₂ := by
  have hf : ¬ FollowerStands w₂ k₂ b₂ := by unfold FollowerStands; linarith
  unfold LeaderStands
  refine ⟨?_, hf⟩
  simp only [hf, ite_false]
  exact h1

/-! ## (c) Chain-ganging -/

open Finset

/-- **DEFINITION. War probability** with `k` independent triggers. -/
noncomputable def chainProb (p : ℕ → ℝ) (k : ℕ) : ℝ := 1 - ∏ i ∈ range k, (1 - p i)

/-- **PROVED. The increment from one more ally.** -/
theorem chain_prob_succ (p : ℕ → ℝ) (k : ℕ) :
    chainProb p (k + 1) - chainProb p k = p k * ∏ i ∈ range k, (1 - p i) := by
  unfold chainProb; rw [prod_range_succ]; ring

/-- **PROVED. Strictly increasing in the length of the chain** when `p k > 0` and every earlier
`p i < 1`. -/
theorem chain_strictMono (p : ℕ → ℝ) (k : ℕ) (hk : 0 < p k) (h : ∀ i < k, p i < 1) :
    chainProb p k < chainProb p (k + 1) := by
  have hpos : 0 < ∏ i ∈ range k, (1 - p i) :=
    prod_pos (fun i hi => by have := h i (mem_range.mp hi); linarith)
  have := chain_prob_succ p k
  nlinarith [mul_pos hk hpos]

/-- **PROVED. A lower bound.** With every `p i ∈ [0, 1]`, the war probability of a chain of `k`
is at least `p j` for each `j < k`. -/
theorem chain_ge_each (p : ℕ → ℝ) (k : ℕ) (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) {j : ℕ}
    (hj : j < k) : p j ≤ chainProb p k := by
  unfold chainProb
  have hmem : j ∈ range k := mem_range.mpr hj
  rw [← mul_prod_erase _ _ hmem]
  have hrest : ∏ i ∈ (range k).erase j, (1 - p i) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith [h1 i]) (fun i _ => by linarith [h0 i])
  have hrest0 : 0 ≤ ∏ i ∈ (range k).erase j, (1 - p i) :=
    prod_nonneg (fun i _ => by linarith [h1 i])
  have : (1 - p j) * ∏ i ∈ (range k).erase j, (1 - p i) ≤ 1 - p j :=
    mul_le_of_le_one_right (by linarith [h1 j]) hrest
  linarith

/-! ## (d) Reciprocal fear of surprise attack -/

/-- **PROVED. Preemption is strictly dominant iff the first-strike advantage is positive and
exceeds the value of peace over war.** Against a waiting rival, striking gives `w + f` against
`P`; against a striking rival, `w` against `w - f`. -/
theorem preempt_dominant_iff {P w f : ℝ} : (P < w + f ∧ w - f < w) ↔ 0 < f ∧ P - w < f := by
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **PROVED. The trap.** If peace beats war (`w < P`) and `P - w < f`, then `P < w + f` and
`w - f < w`: striking is strictly dominant for each leader. (That both then strike and each gets
`w < P` is the reading; no profile is defined here.) -/
theorem preempt_trap {P w f : ℝ} (hwP : w < P) (hf : P - w < f) :
    P < w + f ∧ w - f < w :=
  preempt_dominant_iff.mpr ⟨by linarith, hf⟩

end FortyTwo.Law.War.Trap
