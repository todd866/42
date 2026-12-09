/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Correlated equilibrium: a shared signal as a coordinating code

A two-player finite game: actions `A₁`, `A₂`, payoffs `u₁ u₂ : A₁ → A₂ → ℝ`. A correlation
device draws a profile `(a, b)` with probability `p (a, b)` and tells each player only its own
component. `p` is a correlated equilibrium (`IsCE`) if obeying is optimal: for every
recommendation `a` and every alternative `a'`, `∑_b p(a,b) (u₁(a,b) - u₁(a',b)) ≥ 0`, and the
same for player 2.

General results:

* `isCE_convex` (PROVED; the fact is in Aumann 1974): the correlated equilibria form a convex set; with
  `isCE_iff_halfspaces` they are the distributions satisfying finitely many weak linear
  inequalities (one per player, recommendation and alternative), a convex polytope inside the
  simplex.
* `nash_isCE` (BRIDGE): every mixed Nash equilibrium, as a product distribution, is a correlated
  equilibrium. So the Nash set lies inside the polytope.

Chicken (Aumann's example; `C` = yield, `D` = dare; `u(C,C) = (6,6)`, `u(C,D) = (2,7)`,
`u(D,C) = (7,2)`, `u(D,D) = (0,0)`). Mixed strategies are probabilities of yielding.

* `chicken_nash_iff` (PROVED): the Nash equilibria are exactly `(C,D)`, `(D,C)` and the mixed
  one where each yields with probability `2/3`; `nash_total_le`: every Nash total is at most
  `28/3` (the mixed one; the pure ones give `9`).
* `traffic_light` (PROVED): the traffic light, `(C,D)` and `(D,C)` with probability `1/2`
  each, is a correlated equilibrium with total `9`.
* `public_signal_total_le` (PROVED): a public signal that selects a Nash equilibrium at random
  (modelled as such: the hypothesis is that each signal value leads to a Nash profile) gives a
  total that is a weighted average of Nash totals, so at most `28/3`.
* `aumann_device` (BRIDGE, Aumann 1974): the private-recommendation device, uniform on
  `(C,C), (C,D), (D,C)`, is a correlated equilibrium with total `10 > 28/3`.
* `ce_total_le`, `best_ce` (PROVED): the largest total over all correlated equilibria is
  exactly `21/2`, attained by `(C,C)` with probability `1/2` and `(C,D), (D,C)` with `1/4`
  each.

The gain over Nash needs the signal to be partly private: each player learns only its own
recommendation, so a player told "yield" does not know whether the other was told "yield" or
"dare". A traffic light that both see can only select among Nash equilibria.

Author's reading (THESIS, not proved here): a shared code is such a device. Learned once, it
assigns roles to people who have no tie to each other, and the roles are self-enforcing when
each person, told only their own part, does best by playing it.

## Reference
* R. J. Aumann, *Subjectivity and correlation in randomized strategies*, Journal of
  Mathematical Economics 1 (1974), 67–96.
-/

namespace Unification.Signalling.GameTheory.CorrelatedEq

open Finset

noncomputable section

section General

variable {A₁ A₂ : Type*} [Fintype A₁] [Fintype A₂] (u₁ u₂ : A₁ → A₂ → ℝ)

/-- DEFINITION. A probability distribution on profiles. -/
def IsDist (p : A₁ × A₂ → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- DEFINITION. Correlated equilibrium: obeying the recommendation is optimal for each player. -/
def IsCE (p : A₁ × A₂ → ℝ) : Prop :=
  IsDist p ∧
  (∀ a a' : A₁, 0 ≤ ∑ b, p (a, b) * (u₁ a b - u₁ a' b)) ∧
  (∀ b b' : A₂, 0 ≤ ∑ a, p (a, b) * (u₂ a b - u₂ a b'))

/-- PROVED. The correlated equilibria are a convex set. -/
theorem isCE_convex : Convex ℝ {p : A₁ × A₂ → ℝ | IsCE u₁ u₂ p} := by
  intro p hp q hq s t hs ht hst
  obtain ⟨⟨hp0, hp1⟩, hp2, hp3⟩ := hp
  obtain ⟨⟨hq0, hq1⟩, hq2, hq3⟩ := hq
  refine ⟨⟨fun x => ?_, ?_⟩, fun a a' => ?_, fun b b' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hp0 x; have := hq0 x; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hp1, hq1]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
      ← mul_sum]
    have := hp2 a a'; have := hq2 a a'; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
      ← mul_sum]
    have := hp3 b b'; have := hq3 b b'; positivity

/-- PROVED. The correlated equilibria are cut out of the simplex by finitely many weak linear
inequalities, indexed by `(A₁ × A₁) ⊕ (A₂ × A₂)`. -/
theorem isCE_iff_halfspaces (p : A₁ × A₂ → ℝ) :
    IsCE u₁ u₂ p ↔ IsDist p ∧ ∀ k : (A₁ × A₁) ⊕ (A₂ × A₂),
      0 ≤ (match k with
        | .inl (a, a') => ∑ b, p (a, b) * (u₁ a b - u₁ a' b)
        | .inr (b, b') => ∑ a, p (a, b) * (u₂ a b - u₂ a b')) := by
  constructor
  · rintro ⟨hd, h1, h2⟩
    refine ⟨hd, ?_⟩
    rintro (⟨a, a'⟩ | ⟨b, b'⟩)
    · exact h1 a a'
    · exact h2 b b'
  · rintro ⟨hd, h⟩
    exact ⟨hd, fun a a' => h (.inl (a, a')), fun b b' => h (.inr (b, b'))⟩

/-- DEFINITION. Player 1's expected payoff from action `a` against the mix `y`. -/
def U₁ (y : A₂ → ℝ) (a : A₁) : ℝ := ∑ b, y b * u₁ a b

/-- DEFINITION. Player 2's expected payoff from action `b` against the mix `x`. -/
def U₂ (x : A₁ → ℝ) (b : A₂) : ℝ := ∑ a, x a * u₂ a b

/-- DEFINITION. A mixed Nash equilibrium: no pure deviation improves on the expected payoff. -/
def IsNash (x : A₁ → ℝ) (y : A₂ → ℝ) : Prop :=
  (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1 ∧ (∀ b, 0 ≤ y b) ∧ ∑ b, y b = 1 ∧
  (∀ a', U₁ u₁ y a' ≤ ∑ a, x a * U₁ u₁ y a) ∧ (∀ b', U₂ u₂ x b' ≤ ∑ b, y b * U₂ u₂ x b)

/-- PROVED. Auxiliary step: at a mixed best reply, every action played with positive weight
earns the maximum: `x a (U a - U a') ≥ 0`. -/
theorem support_optimal {A : Type*} [Fintype A] (x U : A → ℝ) (hx : ∀ a, 0 ≤ x a)
    (hs : ∑ a, x a = 1) (hbr : ∀ a', U a' ≤ ∑ a, x a * U a) (a a' : A) :
    0 ≤ x a * (U a - U a') := by
  set M := ∑ a, x a * U a
  have hzero : ∑ a, x a * (U a - M) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul, M]; ring
  have hnp : ∀ a ∈ univ, x a * (U a - M) ≤ 0 :=
    fun a _ => mul_nonpos_of_nonneg_of_nonpos (hx a) (by linarith [hbr a])
  have heq := (Finset.sum_eq_zero_iff_of_nonpos hnp).mp hzero a (mem_univ _)
  have : x a * (U a - U a') = x a * (U a - M) + x a * (M - U a') := by ring
  rw [this, heq, zero_add]
  exact mul_nonneg (hx a) (by linarith [hbr a'])

/-- BRIDGE (Aumann 1974). Every mixed Nash equilibrium, as the product distribution, is a
correlated equilibrium. -/
theorem nash_isCE {x : A₁ → ℝ} {y : A₂ → ℝ} (h : IsNash u₁ u₂ x y) :
    IsCE u₁ u₂ (fun ab => x ab.1 * y ab.2) := by
  obtain ⟨hx0, hx1, hy0, hy1, h1, h2⟩ := h
  refine ⟨⟨fun ab => mul_nonneg (hx0 _) (hy0 _), ?_⟩, fun a a' => ?_, fun b b' => ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← mul_sum, hy1, mul_one, hx1]
  · have := support_optimal x (U₁ u₁ y) hx0 hx1 h1 a a'
    have e : ∑ b, x a * y b * (u₁ a b - u₁ a' b) = x a * (U₁ u₁ y a - U₁ u₁ y a') := by
      simp only [U₁, mul_sub, sum_sub_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro b _ <;> ring
    simp only
    rw [e]; exact this
  · have := support_optimal y (U₂ u₂ x) hy0 hy1 h2 b b'
    have e : ∑ a, x a * y b * (u₂ a b - u₂ a b') = y b * (U₂ u₂ x b - U₂ u₂ x b') := by
      simp only [U₂, mul_sub, sum_sub_distrib, mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro a _ <;> ring
    simp only
    rw [e]; exact this

end General

/-! ### Chicken -/

/-- DEFINITION. Chicken: `true` = yield (`C`), `false` = dare (`D`). Row player's payoff. -/
def ch₁ : Bool → Bool → ℝ
  | true, true => 6
  | true, false => 2
  | false, true => 7
  | false, false => 0

/-- DEFINITION. Column player's payoff (the game is symmetric). -/
def ch₂ (a b : Bool) : ℝ := ch₁ b a

/-- DEFINITION. Total payoff of a distribution. -/
def total (p : Bool × Bool → ℝ) : ℝ := ∑ x, p x * (ch₁ x.1 x.2 + ch₂ x.1 x.2)

/-- DEFINITION. Mixed strategies as probabilities of yielding. -/
def mix (q : ℝ) : Bool → ℝ := fun a => if a then q else 1 - q

/-- DEFINITION. Nash in chicken, in terms of yielding probabilities `x`, `y ∈ [0,1]`. -/
def ChickenNash (x y : ℝ) : Prop := IsNash ch₁ ch₂ (mix x) (mix y)

/-- PROVED. The Nash equilibria of chicken: `(C,D)`, `(D,C)`, and both yielding w.p. `2/3`. -/
theorem chicken_nash_iff (x y : ℝ) :
    ChickenNash x y ↔ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 2 / 3 ∧ y = 2 / 3) := by
  unfold ChickenNash IsNash U₁ U₂ mix
  simp only [Fintype.sum_bool, Bool.forall_bool, ch₁, ch₂, ↓reduceIte, Bool.false_eq_true]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, -, ⟨hy0, hy1⟩, -, ⟨a1, a2⟩, ⟨b1, b2⟩⟩
    -- a1, a2: no gain from D or C for player 1; b1, b2 for player 2
    have k1 : x * (2 + 4 * y - 7 * y) ≥ 0 ∧ (1 - x) * (7 * y - (2 + 4 * y)) ≥ 0 := by
      constructor <;> nlinarith
    have k2 : y * (2 + 4 * x - 7 * x) ≥ 0 ∧ (1 - y) * (7 * x - (2 + 4 * x)) ≥ 0 := by
      constructor <;> nlinarith
    rcases lt_trichotomy y (2 / 3) with hy | hy | hy
    · have : x = 1 := by nlinarith
      subst this
      have : y = 0 := by nlinarith
      left; exact ⟨rfl, this⟩
    · subst hy
      rcases lt_trichotomy x (2 / 3) with hx | hx | hx
      · nlinarith
      · right; right; exact ⟨hx, rfl⟩
      · nlinarith
    · have : x = 0 := by nlinarith
      subst this
      have : y = 1 := by nlinarith
      right; left; exact ⟨rfl, this⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- DEFINITION. Total payoff of the mixed profile `(x, y)`. -/
def nashTotal (x y : ℝ) : ℝ := total (fun ab => mix x ab.1 * mix y ab.2)

/-- PROVED. Every Nash equilibrium of chicken has total at most `28/3`; the pure ones `9`. -/
theorem nash_total_le {x y : ℝ} (h : ChickenNash x y) : nashTotal x y ≤ 28 / 3 := by
  rcases (chicken_nash_iff x y).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [nashTotal, total, mix, Fintype.sum_prod_type, ch₁, ch₂] <;> norm_num

/-- PROVED. A public signal choosing Nash equilibrium `k` with probability `w k` gives a total
that is the weighted average of their totals, hence at most `28/3`. -/
theorem public_signal_total_le {ι : Type*} (s : Finset ι) (w : ι → ℝ) (xs ys : ι → ℝ)
    (hw0 : ∀ k ∈ s, 0 ≤ w k) (hw1 : ∑ k ∈ s, w k = 1) (hN : ∀ k ∈ s, ChickenNash (xs k) (ys k)) :
    total (fun ab => ∑ k ∈ s, w k * (mix (xs k) ab.1 * mix (ys k) ab.2)) ≤ 28 / 3 := by
  have : total (fun ab => ∑ k ∈ s, w k * (mix (xs k) ab.1 * mix (ys k) ab.2)) =
      ∑ k ∈ s, w k * nashTotal (xs k) (ys k) := by
    simp only [total, nashTotal, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro k _; apply sum_congr rfl; intro ab _; ring
  rw [this]
  calc ∑ k ∈ s, w k * nashTotal (xs k) (ys k) ≤ ∑ k ∈ s, w k * (28 / 3) :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (nash_total_le (hN k hk)) (hw0 k hk)
    _ = 28 / 3 := by rw [← sum_mul, hw1, one_mul]

/-- DEFINITION. The traffic light: `(C,D)` and `(D,C)` with probability `1/2` each. -/
def light (x : Bool × Bool) : ℝ := if x.1 = x.2 then 0 else 1 / 2

/-- PROVED. The traffic light is a correlated equilibrium with total `9`, equal to the pure
Nash totals and below `28/3`. -/
theorem traffic_light : IsCE ch₁ ch₂ light ∧ total light = 9 := by
  refine ⟨⟨⟨fun x => ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · unfold light; split_ifs <;> norm_num
  · simp [light, Fintype.sum_prod_type]; norm_num
  · simp [light, Bool.forall_bool, ch₁]; norm_num
  · simp [light, Bool.forall_bool, ch₁, ch₂]; norm_num
  · simp [light, total, Fintype.sum_prod_type, ch₁, ch₂]; norm_num

/-- DEFINITION. Aumann's device: uniform on `(C,C)`, `(C,D)`, `(D,C)`. -/
def aumann (x : Bool × Bool) : ℝ := if x = (false, false) then 0 else 1 / 3

/-- BRIDGE (Aumann 1974). Aumann's device is a correlated equilibrium of chicken with total
`10`, above every Nash total. -/
theorem aumann_device : IsCE ch₁ ch₂ aumann ∧ total aumann = 10 ∧ 28 / 3 < total aumann := by
  refine ⟨⟨⟨fun x => ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · unfold aumann; split_ifs <;> norm_num
  · simp [aumann, Fintype.sum_prod_type]; norm_num
  · simp [aumann, Bool.forall_bool, ch₁]; norm_num
  · simp [aumann, Bool.forall_bool, ch₁, ch₂]; norm_num
  · simp [aumann, total, Fintype.sum_prod_type, ch₁, ch₂]; norm_num
  · simp [aumann, total, Fintype.sum_prod_type, ch₁, ch₂]; norm_num

/-- PROVED. Every correlated equilibrium of chicken has total at most `21/2`. -/
theorem ce_total_le {p : Bool × Bool → ℝ} (h : IsCE ch₁ ch₂ p) : total p ≤ 21 / 2 := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  have c1 := h2 true false
  have c2 := h3 true false
  simp [Fintype.sum_prod_type, ch₁, ch₂] at h1 c1 c2
  simp [total, Fintype.sum_prod_type, ch₁, ch₂]
  have := h0 (false, false)
  nlinarith

/-- DEFINITION. The best correlated equilibrium. -/
def best (x : Bool × Bool) : ℝ :=
  if x = (true, true) then 1 / 2 else if x = (false, false) then 0 else 1 / 4

/-- PROVED. `best` is a correlated equilibrium with total exactly `21/2`. -/
theorem best_ce : IsCE ch₁ ch₂ best ∧ total best = 21 / 2 := by
  refine ⟨⟨⟨fun x => ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · unfold best; split_ifs <;> norm_num
  · simp [best, Fintype.sum_prod_type]; norm_num
  · simp [best, Bool.forall_bool, ch₁]; norm_num
  · simp [best, Bool.forall_bool, ch₁, ch₂]; norm_num
  · simp [best, total, Fintype.sum_prod_type, ch₁, ch₂]; norm_num

end

end Unification.Signalling.GameTheory.CorrelatedEq

#print axioms Unification.Signalling.GameTheory.CorrelatedEq.isCE_convex
#print axioms Unification.Signalling.GameTheory.CorrelatedEq.nash_isCE
#print axioms Unification.Signalling.GameTheory.CorrelatedEq.chicken_nash_iff
#print axioms Unification.Signalling.GameTheory.CorrelatedEq.public_signal_total_le
#print axioms Unification.Signalling.GameTheory.CorrelatedEq.aumann_device
#print axioms Unification.Signalling.GameTheory.CorrelatedEq.ce_total_le
#print axioms Unification.Signalling.GameTheory.CorrelatedEq.best_ce
