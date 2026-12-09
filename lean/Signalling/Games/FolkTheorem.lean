/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option linter.unusedSectionVars false

/-!
# The Nash-threat folk theorem for the repeated prisoner's dilemma

Stage game: the prisoner's dilemma, `true` = cooperate, with `S < P < R < T` (`pd`). A feasible
payoff pair is `v = ∑ₓ p(x) u(x)` for a distribution `p` over the four action profiles (the
convex hull of the four payoff pairs).

The profile considered (Friedman's construction with a public randomising device): every
period a public signal draws a profile `x` with probability `p(x)` and both play it; after any
deviation both defect forever. With normalised discounted payoffs, the value on the path is
`vᵢ` and in the punishment phase `P` (mutual defection is a stage Nash equilibrium, so the
punishment phase is self-enforcing). The one-shot deviation conditions (`OneShotOK`) are: for
every profile `x` in the support and every own alternative `a'`,

  `(1 - δ) uᵢ(a', x₋ᵢ) + δ P ≤ (1 - δ) uᵢ(x) + δ vᵢ`.

* `folk` (PROVED-WEAKER, Friedman 1971): if both `vᵢ > P`, the conditions hold for every
  `δ ∈ [(T - S)/(T - S + m), 1)`, for any `m > 0` below both `vᵢ - P`. `folk_exists`: every
  feasible payoff pair strictly above the stage Nash payoff is sustained for all `δ` in the
  interval `[δ₀, 1)`, where the statement names
  `δ₀ = (T - S)/(T - S + min(v₁ - P, v₂ - P)) < 1`.
* `oneShot_ir`: conversely the conditions force `vᵢ ≥ P` (for `δ > 0`).
* `grim_threshold` (PROVED-WEAKER, one-shot conditions only): for the pure cooperative path, the conditions hold iff
  `δ ≥ (T - R)/(T - P)`, the grim-trigger threshold (proved on the full game tree, for all
  history-dependent strategies, in `GrimTrigger.grim_isSPE_iff`).
* `minmax_eq_P` (PROVED): in the prisoner's dilemma each player's minmax payoff equals the Nash
  payoff `P`: the best reply to any probability of cooperation earns at least `P`, and exactly
  `P` against defection. The link to the Fudenberg & Maskin (1986) minmax folk theorem is not
  formalised.

Scope (why PROVED-WEAKER). Only the one-shot deviation conditions of the stationary profile are
formalised; the step from them to subgame perfection in the infinite game with a public device
(the one-shot deviation principle) is not formalised here. The Fudenberg–Maskin theorem for
games where minmax is below every Nash payoff, and for more than two players, is not
formalised.

## References
* J. W. Friedman, *A non-cooperative equilibrium for supergames*, Review of Economic Studies 38
  (1971), 1–12.
* D. Fudenberg & E. Maskin, *The folk theorem in repeated games with discounting or with
  incomplete information*, Econometrica 54 (1986), 533–554.
-/

namespace Unification.Signalling.GameTheory.FolkTheorem

open Finset

noncomputable section

variable {T R P S : ℝ}

/-- DEFINITION. The prisoner's dilemma, row player's payoff (`true` = cooperate). -/
def pd (T R P S : ℝ) : Bool → Bool → ℝ
  | true, true => R
  | true, false => S
  | false, true => T
  | false, false => P

/-- DEFINITION. Player `i`'s payoff at the profile `x` (`i = false`: row, `true`: column). -/
def pay (T R P S : ℝ) (i : Bool) (x : Bool × Bool) : ℝ :=
  if i then pd T R P S x.2 x.1 else pd T R P S x.1 x.2

/-- DEFINITION. The profile `x` with player `i`'s action replaced by `a`. -/
def dev (i : Bool) (x : Bool × Bool) (a : Bool) : Bool × Bool := if i then (x.1, a) else (a, x.2)

/-- DEFINITION. The feasible payoff of `i` from the distribution `p`. -/
def v (T R P S : ℝ) (p : Bool × Bool → ℝ) (i : Bool) : ℝ := ∑ x, p x * pay T R P S i x

/-- DEFINITION. A distribution over profiles. -/
def IsDist (p : Bool × Bool → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- DEFINITION. The one-shot deviation conditions of the device-plus-reversion profile. -/
def OneShotOK (T R P S δ : ℝ) (p : Bool × Bool → ℝ) : Prop :=
  ∀ x, 0 < p x → ∀ i a, (1 - δ) * pay T R P S i (dev i x a) + δ * P ≤
    (1 - δ) * pay T R P S i x + δ * v T R P S p i

/-- PROVED. Auxiliary step: all stage payoffs lie in `[S, T]`. -/
theorem pay_mem (hSP : S < P) (hPR : P < R) (hRT : R < T) (i : Bool) (x : Bool × Bool) :
    S ≤ pay T R P S i x ∧ pay T R P S i x ≤ T := by
  rcases x with ⟨a, b⟩
  cases i <;> cases a <;> cases b <;> simp only [pay, pd, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by linarith, by linarith⟩

/-- PROVED-WEAKER (Friedman 1971; one-shot conditions only). If both players' feasible payoffs
exceed `P` by at least `m > 0`, the one-shot conditions hold for all `δ ≥ (T-S)/(T-S+m)`. -/
theorem folk (hSP : S < P) (hPR : P < R) (hRT : R < T) {p : Bool × Bool → ℝ} {m δ : ℝ}
    (hm : 0 < m) (hv : ∀ i, m ≤ v T R P S p i - P) (hδ : (T - S) / (T - S + m) ≤ δ)
    (hδ1 : δ < 1) : OneShotOK T R P S δ p := by
  intro x _ i a
  have h1 := pay_mem hSP hPR hRT i (dev i x a)
  have h2 := pay_mem hSP hPR hRT i x
  have hden : 0 < T - S + m := by linarith
  rw [div_le_iff₀ hden] at hδ
  have hg : pay T R P S i (dev i x a) - pay T R P S i x ≤ T - S := by linarith
  have key : (1 - δ) * (T - S) ≤ δ * m := by linarith
  have : (1 - δ) * (pay T R P S i (dev i x a) - pay T R P S i x) ≤ (1 - δ) * (T - S) :=
    mul_le_mul_of_nonneg_left hg (by linarith)
  have : δ * m ≤ δ * (v T R P S p i - P) := by
    apply mul_le_mul_of_nonneg_left (hv i)
    have : 0 ≤ (T - S) / (T - S + m) := div_nonneg (by linarith) hden.le
    have hT : 0 < T - S := by linarith
    nlinarith
  nlinarith

/-- PROVED-WEAKER (Friedman 1971; one-shot conditions only). Every feasible payoff pair strictly
above `P` satisfies the one-shot conditions for all `δ ∈ [δ₀, 1)`, where
`δ₀ = (T - S)/(T - S + min(v₁ - P, v₂ - P)) < 1`. -/
theorem folk_exists (hSP : S < P) (hPR : P < R) (hRT : R < T) {p : Bool × Bool → ℝ}
    (hv : ∀ i, P < v T R P S p i) :
    ∃ δ₀, δ₀ = (T - S) / (T - S + min (v T R P S p false - P) (v T R P S p true - P)) ∧ δ₀ < 1 ∧
      ∀ δ, δ₀ ≤ δ → δ < 1 → OneShotOK T R P S δ p := by
  set m := min (v T R P S p false - P) (v T R P S p true - P)
  have hm : 0 < m := lt_min (by linarith [hv false]) (by linarith [hv true])
  have hmi : ∀ i, m ≤ v T R P S p i - P := by
    intro i; cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hden : 0 < T - S + m := by linarith
  refine ⟨(T - S) / (T - S + m), rfl, ?_, fun δ hδ hδ1 => folk hSP hPR hRT hm hmi hδ hδ1⟩
  rw [div_lt_one hden]; linarith

/-- PROVED. Auxiliary step: defecting never lowers one's stage payoff. -/
theorem defect_dominant (hSP : S < P) (hRT : R < T) (i : Bool) (x : Bool × Bool) :
    pay T R P S i x ≤ pay T R P S i (dev i x false) := by
  rcases x with ⟨a, b⟩
  cases i <;> cases a <;> cases b <;> simp [pay, pd, dev] <;> linarith

/-- PROVED. Individual rationality: the one-shot conditions with `δ > 0` force `vᵢ ≥ P`. -/
theorem oneShot_ir (hSP : S < P) (hRT : R < T) {p : Bool × Bool → ℝ} (hp : IsDist p) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (h : OneShotOK T R P S δ p) (i : Bool) :
    P ≤ v T R P S p i := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < p x := by
    by_contra hc
    push Not at hc
    have : ∑ x, p x ≤ 0 := Finset.sum_nonpos fun x _ => hc x
    linarith [hp.2]
  have h1 := h x hx i false
  have h2 := defect_dominant (T := T) (R := R) (P := P) hSP hRT i x
  have : (1 - δ) * pay T R P S i x ≤ (1 - δ) * pay T R P S i (dev i x false) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  have : δ * P ≤ δ * v T R P S p i := by linarith
  exact le_of_mul_le_mul_left this hδ0

/-- DEFINITION. Mutual cooperation for sure. -/
def coop (x : Bool × Bool) : ℝ := if x = (true, true) then 1 else 0

/-- PROVED-WEAKER (Friedman 1971; the grim-trigger threshold, one-shot conditions only). For the
cooperative path the one-shot conditions hold iff `δ ≥ (T - R)/(T - P)`. The full game-tree
version is `GrimTrigger.grim_isSPE_iff`. -/
theorem grim_threshold (_hSP : S < P) (hPR : P < R) (hRT : R < T) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (_hδ1 : δ < 1) : OneShotOK T R P S δ coop ↔ (T - R) / (T - P) ≤ δ := by
  have hv : ∀ i, v T R P S coop i = R := by
    intro i; cases i <;> simp [v, coop, pay, pd]
  have hTP : 0 < T - P := by linarith
  rw [div_le_iff₀ hTP]
  constructor
  · intro h
    have := h (true, true) (by simp [coop]) false false
    simp [pay, pd, dev, hv] at this
    linarith
  · intro h x hx i a
    have hx' : x = (true, true) := by
      by_contra hne; simp [coop, hne] at hx
    subst hx'
    rw [hv]
    cases i <;> cases a <;> simp [pay, pd, dev] <;> nlinarith

/-- PROVED. In the prisoner's dilemma the minmax payoff is `P`: against any probability `y` of
cooperation by the other, the better reply earns at least `P`, and against `y = 0` exactly `P`. -/
theorem minmax_eq_P (hSP : S < P) (hPR : P < R) (hRT : R < T) :
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 → P ≤ max (y * R + (1 - y) * S) (y * T + (1 - y) * P)) ∧
      max ((0 : ℝ) * R + (1 - 0) * S) (0 * T + (1 - 0) * P) = P := by
  refine ⟨fun y hy0 hy1 => le_trans ?_ (le_max_right _ _), ?_⟩
  · nlinarith [mul_nonneg hy0 (by linarith : (0 : ℝ) ≤ T - P)]
  · simp only [zero_mul, sub_zero, one_mul, zero_add]
    exact max_eq_right hSP.le

end

end Unification.Signalling.GameTheory.FolkTheorem

#print axioms Unification.Signalling.GameTheory.FolkTheorem.folk
#print axioms Unification.Signalling.GameTheory.FolkTheorem.oneShot_ir
#print axioms Unification.Signalling.GameTheory.FolkTheorem.grim_threshold
#print axioms Unification.Signalling.GameTheory.FolkTheorem.minmax_eq_P
