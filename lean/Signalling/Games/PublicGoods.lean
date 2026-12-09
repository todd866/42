/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Public goods with altruistic punishment

`n` individuals play a one-shot public-goods game. Each either defects (`D`), contributes
(`C`), or contributes and punishes (`P`). A contribution costs its maker `γ > 0`; the pot is
multiplied by `r` and shared equally among all `n`, so a contributor gets back `rγ/n` of its own
contribution. A punisher pays `k ≥ 0` for each defector it punishes, and each defector loses
`p` for each punisher. Payoff of `i` in profile `σ`:

`(rγ/n)·(number of contributors) − γ·[i contributes] − p·(punishers among others)·[i defects]
 − k·(defectors among others)·[i punishes]`.

* `freeRide_dominant`: with `r < n` and no punisher among the others, defecting earns strictly
  more than contributing or punishing, whatever the others do.
* `contribute_beats_defect_iff`: for any profile, switching from `D` to `C` strictly raises
  `i`'s payoff iff `p · (punishers among the others) > (1 − r/n) · γ`.
* `secondOrder_freeRider`: switching from `P` to `C` raises `i`'s payoff by exactly
  `k · (defectors among the others)`. Punishing never pays, and costs strictly whenever `k > 0`
  and someone defects: the second-order free-rider problem.
* `allPunish_nash_iff`: "everyone punishes" is a Nash equilibrium iff
  `(1 − r/n) · γ ≤ p · (n − 1)`.
* `allPunish_C_eq_P`: when everyone punishes, a switch from `P` to `C` leaves the switcher's
  payoff unchanged (there is no defector to punish), so the equilibrium is weak.

## References
* E. Fehr & S. Gächter, *Altruistic punishment in humans*, Nature 415 (2002), 137–140.
* R. Boyd, H. Gintis, S. Bowles & P. J. Richerson, *The evolution of altruistic punishment*,
  Proc. Natl. Acad. Sci. USA 100 (2003), 3531–3535.
* T. Yamagishi, *The provision of a sanctioning system as a public good*, J. Pers. Soc. Psychol.
  51 (1986), 110–116 (second-order free riding).
-/

open Finset

namespace Unification.Signalling.GameTheory.PublicGoods

noncomputable section

/-- Defect, contribute, or contribute and punish. -/
inductive Strat
  | D
  | C
  | P
  deriving DecidableEq

variable {n : ℕ}

/-- Number of individuals other than `i` whose strategy satisfies `q`. -/
def others (σ : Fin n → Strat) (i : Fin n) (q : Strat → Prop) [DecidablePred q] : ℕ :=
  ((univ.erase i).filter fun j => q (σ j)).card

/-- DEFINITION. Payoff of `i` in profile `σ`. -/
def pay (r γ p k : ℝ) (σ : Fin n → Strat) (i : Fin n) : ℝ :=
  r * γ / n * ((if σ i = .D then 0 else 1) + others σ i (· ≠ .D)) -
    (if σ i = .D then 0 else γ) -
    (if σ i = .D then p * others σ i (· = .P) else 0) -
    (if σ i = .P then k * others σ i (· = .D) else 0)

theorem others_update (σ : Fin n → Strat) (i : Fin n) (s : Strat)
    (q : Strat → Prop) [DecidablePred q] :
    others (Function.update σ i s) i q = others σ i q := by
  unfold others
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Payoff of `i` after switching to `s`, in terms of the others' counts. -/
theorem pay_update (r γ p k : ℝ) (σ : Fin n → Strat) (i : Fin n) (s : Strat) :
    pay r γ p k (Function.update σ i s) i =
      r * γ / n * ((if s = .D then 0 else 1) + others σ i (· ≠ .D)) -
        (if s = .D then 0 else γ) - (if s = .D then p * others σ i (· = .P) else 0) -
        (if s = .P then k * others σ i (· = .D) else 0) := by
  unfold pay
  simp only [Function.update_self, others_update]

/-- BRIDGE. With `r < n`, `γ > 0`, `k ≥ 0` and no punisher among the others, defecting earns
strictly more than contributing and than punishing. -/
theorem freeRide_dominant {r γ p k : ℝ} (hn : 0 < n) (hr : r < n) (hγ : 0 < γ) (hk : 0 ≤ k)
    (σ : Fin n → Strat) (i : Fin n) (hnoP : others σ i (· = .P) = 0) :
    pay r γ p k (Function.update σ i .C) i < pay r γ p k (Function.update σ i .D) i ∧
      pay r γ p k (Function.update σ i .P) i < pay r γ p k (Function.update σ i .D) i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hgain : r * γ / n < γ := by rw [div_lt_iff₀ hn']; nlinarith
  have hD : (0 : ℝ) ≤ others σ i (· = .D) := Nat.cast_nonneg _
  simp only [pay_update, hnoP]
  simp
  constructor <;> nlinarith

/-- BRIDGE. Switching from defecting to contributing strictly raises `i`'s payoff iff
`p · (punishers among the others) > (1 − r/n) · γ`. -/
theorem contribute_beats_defect_iff {r γ p k : ℝ} (hn : 0 < n) (σ : Fin n → Strat)
    (i : Fin n) :
    pay r γ p k (Function.update σ i .D) i < pay r γ p k (Function.update σ i .C) i ↔
      (1 - r / n) * γ < p * others σ i (· = .P) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [pay_update]
  simp
  have : r * γ / n = r / n * γ := by ring
  constructor <;> intro h <;> nlinarith

/-- BRIDGE (exact form of the second-order free-rider problem). Switching from punishing to
contributing raises `i`'s payoff by exactly `k · (defectors among the others)`. -/
theorem secondOrder_freeRider (r γ p k : ℝ) (σ : Fin n → Strat) (i : Fin n) :
    pay r γ p k (Function.update σ i .C) i - pay r γ p k (Function.update σ i .P) i =
      k * others σ i (· = .D) := by
  simp only [pay_update]
  simp

/-- DEFINITION. No individual can strictly raise its payoff by switching strategy. -/
def IsNash (r γ p k : ℝ) (σ : Fin n → Strat) : Prop :=
  ∀ i s, pay r γ p k (Function.update σ i s) i ≤ pay r γ p k σ i

theorem others_allP (i : Fin n) :
    others (fun _ => Strat.P) i (· = .P) = n - 1 ∧ others (fun _ => Strat.P) i (· = .D) = 0 ∧
      others (fun _ => Strat.P) i (· ≠ .D) = n - 1 := by
  unfold others
  simp [Finset.card_erase_of_mem]

/-- BRIDGE. With `n ≥ 1`, "everyone punishes" is a Nash equilibrium iff
`(1 − r/n) · γ ≤ p · (n − 1)`. -/
theorem allPunish_nash_iff {r γ p k : ℝ} (hn : 0 < n) :
    IsNash r γ p k (fun _ : Fin n => Strat.P) ↔ (1 - r / n) * γ ≤ p * ((n : ℝ) - 1) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hself : ∀ i : Fin n, (fun _ : Fin n => Strat.P) = Function.update (fun _ => Strat.P) i .P :=
    fun i => by simp
  constructor
  · intro h
    have i : Fin n := ⟨0, hn⟩
    have h1 := h i .D
    rw [hself i, Function.update_idem, pay_update, pay_update] at h1
    obtain ⟨hP, hD, hC⟩ := others_allP i
    rw [hP, hD, hC, hcast] at h1
    simp at h1
    have : r * γ / n = r / n * γ := by ring
    nlinarith
  · intro h i s
    rw [hself i, Function.update_idem, pay_update, pay_update]
    obtain ⟨hP, hD, hC⟩ := others_allP i
    rw [hP, hD, hC, hcast]
    have : r * γ / n = r / n * γ := by ring
    cases s <;> simp
    nlinarith

/-- PROVED. When everyone punishes, a single switch from punishing to contributing leaves the
switcher's payoff unchanged, for every threshold: there is no defector to punish. -/
theorem allPunish_C_eq_P (r γ p k : ℝ) (i : Fin n) :
    pay r γ p k (Function.update (fun _ : Fin n => Strat.P) i .C) i =
      pay r γ p k (fun _ : Fin n => Strat.P) i := by
  have h := secondOrder_freeRider r γ p k (fun _ : Fin n => Strat.P) i
  rw [(others_allP i).2.1] at h
  have hself : Function.update (fun _ : Fin n => Strat.P) i .P = fun _ => Strat.P := by simp
  rw [hself] at h
  simp at h
  linarith

end

end Unification.Signalling.GameTheory.PublicGoods

#print axioms Unification.Signalling.GameTheory.PublicGoods.freeRide_dominant
#print axioms Unification.Signalling.GameTheory.PublicGoods.contribute_beats_defect_iff
#print axioms Unification.Signalling.GameTheory.PublicGoods.secondOrder_freeRider
#print axioms Unification.Signalling.GameTheory.PublicGoods.allPunish_nash_iff
#print axioms Unification.Signalling.GameTheory.PublicGoods.allPunish_C_eq_P
