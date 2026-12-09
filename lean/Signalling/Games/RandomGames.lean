/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option linter.unusedSectionVars false

/-!
# Random games: on average exactly one pure equilibrium, and equilibria are scarce

With independent, continuously distributed payoffs, each player's best reply to each profile
of the others' actions is unique almost surely, uniformly distributed over that player's
actions, and independent across players and across the others' profiles. This file takes that
best-reply structure as the model: a draw is a choice of best-reply function for every player,
each draw equally likely. A pure Nash equilibrium is a profile at which every player's action is
its best reply to the others. `ArgmaxUniform` proves that i.i.d. continuous payoffs make
each best reply uniform; `IndependentReplies` proves, for two players, that the whole draw is
uniform (independent across profiles and players) and that the expected count is `1` from the
payoffs directly; `ManyPlayerReplies` does the same for any finite number of players, so the
results here are derived from i.i.d. payoffs (`ManyPlayerReplies.expected_eq_model`).

* `two_player_expected_one`: in an `m × n` two-player game, summed over all `n^m · m^n` draws
  of best-reply functions, the number of pure equilibria totals exactly the number of draws:
  the expected number of pure equilibria is exactly `1`, for every `m` and `n`
  (`two_player_expected_one_real`).
* `two_player_profile_prob`: each fixed profile is an equilibrium in exactly a
  `1/(m n)` fraction of draws; `two_player_expected_fraction`: the expected fraction of
  profiles that are equilibria is `1/(m n)`; `square_profile_prob`: `1/N²` for `N × N`.
* `expected_one`: the same for any finite number of players with any finite nonempty action
  sets: the expected number of pure equilibria is exactly `1` (`expected_one_real`).

The probability of no pure equilibrium (which tends to `1/e` in the two-player `N × N` case)
is in `NoEquilibrium`.

## References
* M. Dresher, *Probability of a pure equilibrium point in n-person games*, J. Comb. Theory 8
  (1970), 134–145. [verify]
* I. Y. Powers, *Limiting distributions of the number of pure strategy Nash equilibria in
  N-person games*, Int. J. Game Theory 19 (1990), 277–286. [verify]
* K. Goldberg, A. J. Goldman & M. Newman, *The probability of an equilibrium point*, J. Res.
  Nat. Bur. Standards 72B (1968), 93–101. [verify]
-/

open Finset

namespace Unification.Signalling.GameTheory.RandomGames

noncomputable section

/-! ### Fibres of evaluation -/

section Fib

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Number of functions `X → Y` sending `x` to `y`. -/
def fib (x : X) (y : Y) : ℕ := (univ.filter fun f : X → Y => f x = y).card

theorem fib_eq (x : X) (y y' : Y) : fib x y = fib x y' := by
  unfold fib
  refine Finset.card_bij' (fun f _ => fun z => Equiv.swap y y' (f z))
    (fun f _ => fun z => Equiv.swap y y' (f z)) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rw [hf, Equiv.swap_apply_left]
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    rw [hf, Equiv.swap_apply_right]
  · intro f _; funext z; simp
  · intro f _; funext z; simp

/-- Every value is taken at `x` by the same number of functions: `|Y| · fib x y = |(X → Y)|`. -/
theorem card_mul_fib (x : X) (y : Y) : Fintype.card Y * fib x y = Fintype.card (X → Y) := by
  rw [← Finset.card_univ (α := X → Y),
    Finset.card_eq_sum_card_fiberwise (f := fun f : X → Y => f x) (t := univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  have : ∀ y' ∈ (univ : Finset Y), (univ.filter fun f : X → Y => f x = y').card = fib x y :=
    fun y' _ => fib_eq x y' y
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end Fib

/-! ### Two players -/

section Two

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- DEFINITION. A draw: the row player's best reply to each column, and the column player's
best reply to each row. -/
abbrev Draw (A B : Type*) := (B → A) × (A → B)

/-- DEFINITION. `(i, j)` is a pure Nash equilibrium of the draw `(r, c)`. -/
def IsNE2 (d : Draw A B) (ij : A × B) : Prop := d.1 ij.2 = ij.1 ∧ d.2 ij.1 = ij.2

instance (d : Draw A B) : DecidablePred (IsNE2 d) := fun _ => by unfold IsNE2; infer_instance

/-- DEFINITION. Number of pure equilibria of a draw. -/
def numNE2 (d : Draw A B) : ℕ := (univ.filter (IsNE2 d)).card

theorem card_draws_NE2 (ij : A × B) :
    (univ.filter fun d : Draw A B => IsNE2 d ij).card = fib ij.2 ij.1 * fib ij.1 ij.2 := by
  have : (univ.filter fun d : Draw A B => IsNE2 d ij) =
      (univ.filter fun r : B → A => r ij.2 = ij.1) ×ˢ (univ.filter fun c : A → B => c ij.1 = ij.2) := by
    ext d
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
    simp [IsNE2]
  rw [this, Finset.card_product]; rfl

/-- BRIDGE. Each profile is an equilibrium in exactly a `1/(|A| |B|)` fraction of draws. -/
theorem two_player_profile_prob (ij : A × B) :
    Fintype.card A * Fintype.card B * (univ.filter fun d : Draw A B => IsNE2 d ij).card =
      Fintype.card (Draw A B) := by
  rw [card_draws_NE2, Fintype.card_prod, ← card_mul_fib ij.2 ij.1, ← card_mul_fib ij.1 ij.2]
  ring

/-- BRIDGE. Summed over all draws, the number of pure equilibria equals the number of draws. -/
theorem two_player_expected_one [Nonempty A] [Nonempty B] :
    ∑ d : Draw A B, numNE2 d = Fintype.card (Draw A B) := by
  have hswap : ∑ d : Draw A B, numNE2 d =
      ∑ ij : A × B, (univ.filter fun d : Draw A B => IsNE2 d ij).card := by
    unfold numNE2
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hpos : 0 < Fintype.card A * Fintype.card B :=
    Nat.mul_pos Fintype.card_pos Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [hswap, Finset.mul_sum]
  simp only [two_player_profile_prob, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    smul_eq_mul]

/-- BRIDGE. The expected number of pure equilibria is exactly `1`. -/
theorem two_player_expected_one_real [Nonempty A] [Nonempty B] :
    (∑ d : Draw A B, (numNE2 d : ℝ)) / Fintype.card (Draw A B) = 1 := by
  have h := two_player_expected_one (A := A) (B := B)
  have hpos : (0 : ℝ) < Fintype.card (Draw A B) := by exact_mod_cast Fintype.card_pos
  rw [← Nat.cast_sum, h, div_self hpos.ne']

/-- BRIDGE. The expected fraction of profiles that are pure equilibria is exactly
`1/(|A| |B|)`. -/
theorem two_player_expected_fraction [Nonempty A] [Nonempty B] :
    (∑ d : Draw A B, (numNE2 d : ℝ) / (Fintype.card A * Fintype.card B)) /
        Fintype.card (Draw A B) = 1 / (Fintype.card A * Fintype.card B) := by
  rw [← Finset.sum_div, div_div, mul_comm ((Fintype.card A : ℝ) * Fintype.card B), ← div_div,
    two_player_expected_one_real]

/-- BRIDGE. In an `N × N` game each profile is an equilibrium with probability `1/N²`. -/
theorem square_profile_prob {N : ℕ} (hN : 0 < N) (ij : Fin N × Fin N) :
    ((univ.filter fun d : Draw (Fin N) (Fin N) => IsNE2 d ij).card : ℝ) /
        Fintype.card (Draw (Fin N) (Fin N)) = 1 / (N : ℝ) ^ 2 := by
  have h := two_player_profile_prob ij
  simp only [Fintype.card_fin] at h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hD : (0 : ℝ) < Fintype.card (Draw (Fin N) (Fin N)) := by
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    exact_mod_cast Fintype.card_pos
  rw [div_eq_div_iff hD.ne' (by positivity), ← h]
  push_cast
  ring

end Two

/-! ### Any number of players -/

section Many

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : ι → Type*) [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- DEFINITION. Profiles of the players other than `k`. -/
abbrev Others (k : ι) := ∀ j : {j // j ≠ k}, A j

/-- DEFINITION. A draw: every player's best reply to every profile of the others. -/
abbrev BR := ∀ k, Others A k → A k

/-- The others' part of a profile. -/
def restrict (s : ∀ i, A i) (k : ι) : Others A k := fun j => s j

/-- DEFINITION. `s` is a pure Nash equilibrium of the draw `F`. -/
def IsNE (F : BR A) (s : ∀ i, A i) : Prop := ∀ k, F k (restrict A s k) = s k

instance (F : BR A) : DecidablePred (IsNE A F) := fun _ => by unfold IsNE; infer_instance

/-- DEFINITION. Number of pure equilibria of a draw. -/
def numNE (F : BR A) : ℕ := (univ.filter (IsNE A F)).card

theorem card_draws_NE (s : ∀ i, A i) :
    (univ.filter fun F : BR A => IsNE A F s).card = ∏ k, fib (restrict A s k) (s k) := by
  have : (univ.filter fun F : BR A => IsNE A F s) =
      Fintype.piFinset fun k => univ.filter fun f : Others A k → A k => f (restrict A s k) = s k := by
    ext F
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp [IsNE]
  rw [this, Fintype.card_piFinset]; rfl

/-- BRIDGE. Each profile is an equilibrium in exactly a `1/∏ₖ |Aₖ|` fraction of draws. -/
theorem profile_prob (s : ∀ i, A i) :
    (∏ k, Fintype.card (A k)) * (univ.filter fun F : BR A => IsNE A F s).card =
      Fintype.card (BR A) := by
  rw [card_draws_NE, ← Finset.prod_mul_distrib, Fintype.card_pi]
  exact Finset.prod_congr rfl fun k _ => card_mul_fib _ _

/-- BRIDGE. For any finite number of players with finite nonempty action sets, summed over
all draws the number of pure equilibria equals the number of draws. -/
theorem expected_one [∀ i, Nonempty (A i)] :
    ∑ F : BR A, numNE A F = Fintype.card (BR A) := by
  have hswap : ∑ F : BR A, numNE A F =
      ∑ s : (∀ i, A i), (univ.filter fun F : BR A => IsNE A F s).card := by
    unfold numNE
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hpos : 0 < ∏ k, Fintype.card (A k) :=
    Finset.prod_pos fun k _ => Fintype.card_pos
  apply Nat.eq_of_mul_eq_mul_left hpos
  rw [hswap, Finset.mul_sum]
  simp only [profile_prob, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_pi]

/-- BRIDGE. The expected number of pure equilibria is exactly `1`. -/
theorem expected_one_real [∀ i, Nonempty (A i)] :
    (∑ F : BR A, (numNE A F : ℝ)) / Fintype.card (BR A) = 1 := by
  have h := expected_one A
  have hpos : (0 : ℝ) < Fintype.card (BR A) := by exact_mod_cast Fintype.card_pos
  rw [← Nat.cast_sum, h, div_self hpos.ne']

end Many

end

end Unification.Signalling.GameTheory.RandomGames

#print axioms Unification.Signalling.GameTheory.RandomGames.card_mul_fib
#print axioms Unification.Signalling.GameTheory.RandomGames.two_player_profile_prob
#print axioms Unification.Signalling.GameTheory.RandomGames.two_player_expected_one
#print axioms Unification.Signalling.GameTheory.RandomGames.two_player_expected_one_real
#print axioms Unification.Signalling.GameTheory.RandomGames.two_player_expected_fraction
#print axioms Unification.Signalling.GameTheory.RandomGames.square_profile_prob
#print axioms Unification.Signalling.GameTheory.RandomGames.profile_prob
#print axioms Unification.Signalling.GameTheory.RandomGames.expected_one
#print axioms Unification.Signalling.GameTheory.RandomGames.expected_one_real
