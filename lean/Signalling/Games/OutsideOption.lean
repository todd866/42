/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.unusedSectionVars false

/-!
# The outside-option principle in alternating-offers bargaining

Rubinstein's game (`RubinsteinSPE`) with one change: when individual 2 responds to an offer, it
may also walk away and take an outside option worth `w`, which ends the game (individual 1 then
gets `0`). In a stationary profile with immediate agreement, individual 2 as responder accepts
any share at least the better of the option and the discounted value of proposing next period,
so (`IsStationaryEqW`)

* `r₂ = max w (δ₂ x₂)`, `x₁ = 1 - r₂` (individual 1 proposes),
* `r₁ = δ₁ x₁`, `x₂ = 1 - r₁` (individual 2 proposes).

* `outside_option_principle` (PROVED-WEAKER): the conditions have exactly one solution, and in
  it individual 1's share is `min x* (1 - w)`, where `x* = (1 - δ₂)/(1 - δ₁δ₂)` is the
  Rubinstein share without the option.
* `option_irrelevant_iff` (PROVED-WEAKER): the option changes the split iff it exceeds
  individual 2's Rubinstein share as responder, `w > 1 - x*`. A threat to walk away that would
  not be carried out on its merits leaves the split where it was; an option that binds
  replaces discounting as the constraint, and the split becomes `(1 - w, w)` rather than a
  compromise between the two.

Scope. The weaker label is because only the stationary one-shot conditions are used, as in
`Rubinstein`; the derivation of these conditions from subgame perfection of the game with the
option is not formalised here (the method of `RubinsteinSPE` would apply).

## Reference
* K. Binmore, A. Shaked & J. Sutton, *An outside option experiment*, Quarterly Journal of
  Economics 104 (1989), 753–770. [verify: the principle is stated there and in Binmore,
  Rubinstein & Wolinsky 1986]
-/

namespace Unification.Signalling.GameTheory.OutsideOption

noncomputable section

/-- DEFINITION. The stationary conditions with individual 2's outside option `w`. -/
def IsStationaryEqW (δ₁ δ₂ w x₁ x₂ : ℝ) : Prop :=
  x₁ = 1 - max w (δ₂ * x₂) ∧ x₂ = 1 - δ₁ * x₁

/-- DEFINITION. Individual 1's Rubinstein share without an option. -/
def xstar (δ₁ δ₂ : ℝ) : ℝ := (1 - δ₂) / (1 - δ₁ * δ₂)

/-- PROVED. Auxiliary step. -/
theorem xstar_mul {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (_h2 : 0 ≤ δ₂) (h2' : δ₂ < 1) :
    xstar δ₁ δ₂ * (1 - δ₁ * δ₂) = 1 - δ₂ := by
  have : 0 < 1 - δ₁ * δ₂ := by nlinarith
  exact div_mul_cancel₀ _ this.ne'

/-- PROVED. Auxiliary step. -/
theorem one_sub_xstar {δ₁ δ₂ : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (h2 : 0 ≤ δ₂) (h2' : δ₂ < 1) :
    1 - xstar δ₁ δ₂ = δ₂ * (1 - δ₁ * xstar δ₁ δ₂) := by
  linear_combination -1 * xstar_mul h1 h1' h2 h2'

/-- PROVED-WEAKER (Binmore, Shaked & Sutton 1989, stationary conditions only). The stationary
conditions have exactly one solution; individual 1's share is `min x* (1 - w)`. -/
theorem outside_option_principle {δ₁ δ₂ w : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (h2 : 0 ≤ δ₂)
    (h2' : δ₂ < 1) (x₁ x₂ : ℝ) :
    IsStationaryEqW δ₁ δ₂ w x₁ x₂ ↔
      x₁ = min (xstar δ₁ δ₂) (1 - w) ∧ x₂ = 1 - δ₁ * min (xstar δ₁ δ₂) (1 - w) := by
  have hden : 0 < 1 - δ₁ * δ₂ := by nlinarith
  have hxs := one_sub_xstar h1 h1' h2 h2'
  have hd12 : δ₁ * δ₂ < 1 := by nlinarith
  have hx := xstar_mul h1 h1' h2 h2'
  constructor
  · rintro ⟨e1, e2⟩
    subst e2
    -- `x₁` solves `x₁ = 1 - max w (δ₂ (1 - δ₁ x₁))`.
    have key : x₁ = min (xstar δ₁ δ₂) (1 - w) := by
      rcases le_total w (δ₂ * (1 - δ₁ * x₁)) with hw | hw
      · rw [max_eq_right hw] at e1
        have hx : x₁ = xstar δ₁ δ₂ := by
          unfold xstar
          rw [eq_div_iff hden.ne']
          linarith
        rw [hx, min_eq_left]
        rw [hx] at hw
        linarith
      · rw [max_eq_left hw] at e1
        rw [e1, min_eq_right]
        -- `1 - w ≤ x*`: otherwise `w < 1 - x*` and the option would not bind.
        by_contra hlt
        push Not at hlt
        rw [e1] at hw
        nlinarith [mul_lt_mul_of_pos_right hlt hden]
    exact ⟨key, by rw [key]⟩
  · rintro ⟨e1, e2⟩
    refine ⟨?_, by rw [e2, e1]⟩
    rw [e2, e1]
    rcases le_total (xstar δ₁ δ₂) (1 - w) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      linarith
    · rw [min_eq_right h]
      have : δ₂ * (1 - δ₁ * (1 - w)) ≤ w := by
        nlinarith [mul_le_mul_of_nonneg_right h hden.le]
      rw [max_eq_left this]

/-- PROVED-WEAKER. The option leaves individual 1's share at the Rubinstein value iff it does
not exceed individual 2's Rubinstein share as responder. -/
theorem option_irrelevant_iff {δ₁ δ₂ w : ℝ} (h1 : 0 ≤ δ₁) (h1' : δ₁ < 1) (h2 : 0 ≤ δ₂)
    (h2' : δ₂ < 1) {x₁ x₂ : ℝ} (h : IsStationaryEqW δ₁ δ₂ w x₁ x₂) :
    x₁ = xstar δ₁ δ₂ ↔ w ≤ 1 - xstar δ₁ δ₂ := by
  rw [((outside_option_principle h1 h1' h2 h2' x₁ x₂).mp h).1]
  constructor
  · intro e
    have := min_le_right (xstar δ₁ δ₂) (1 - w)
    linarith
  · intro hw
    exact min_eq_left (by linarith)

end

end Unification.Signalling.GameTheory.OutsideOption

#print axioms Unification.Signalling.GameTheory.OutsideOption.outside_option_principle
#print axioms Unification.Signalling.GameTheory.OutsideOption.option_irrelevant_iff
