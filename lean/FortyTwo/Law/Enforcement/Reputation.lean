/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Keeping faith against a reputation: a stationary decision problem

The shared engine for informal enforcement in `FortyTwo.Law.Enforcement`.

One person faces the same choice at every *decision epoch*: **keep** faith (pay the debt, deliver
the goods, stay honest as an agent) or **break** it (cheat). Each action `a` has

* a stage payoff `u a ≥ 0`, and
* a continuation weight `β a ∈ [0, 1)`: the expected discount factor at which the person reaches
  the next decision epoch *still trusted*. Any path on which the person is not trusted again earns
  `0` (the outside option, normalised).

Examples (worked out in the sibling modules):

* bilateral grim trigger: keep `(b, δ)`, break `(b + g, 0)`;
* community enforcement where word of a cheat reaches the community with probability `r`:
  keep `(b, δ)`, break `(b + g, δ·(1 - r))` (`FortyTwo.Law.Enforcement.Dixit`);
* an agent who, once fired for cheating, is rehired with probability `h` per period:
  break `(α, δh/(1 - δ + δh))` (`FortyTwo.Law.Enforcement.Community`).

A pure *plan* is any sequence `ℕ → Bool` saying, epoch by epoch, whether to break (`true`). Its
value is the expected discounted payoff
`value plan = ∑ₖ (∏_{j<k} β (plan j)) · u (plan k)`.

## Main result

* `keep_optimal_iff`: keeping faith forever is optimal among **all** plans iff
  `u_break ≤ (1 - β_break) · u_keep / (1 - β_keep)`.

Plans are indexed by decision epochs, not calendar periods. In the rehiring example a plan could
in principle depend on how long the person waited to be rehired; such plans are not covered
here. (Because waiting carries no information and no choice, they cannot do better: that is the
standard one-shot-deviation logic, recorded as a THESIS for this module, not proved.)
-/

namespace FortyTwo.Law.Enforcement.Reputation

open Finset

noncomputable section

/-- DEFINITION. A stationary keep-or-break problem. `true` is *break*, `false` is *keep*. -/
structure Problem where
  /-- Stage payoff from keeping faith. -/
  uKeep : ℝ
  /-- Continuation weight after keeping faith. -/
  βKeep : ℝ
  /-- Stage payoff from breaking faith. -/
  uBreak : ℝ
  /-- Continuation weight after breaking faith. -/
  βBreak : ℝ

/-- DEFINITION. Standing assumptions: payoffs nonnegative, weights in `[0, 1)`. -/
structure Problem.Valid (P : Problem) : Prop where
  uKeep_nonneg : 0 ≤ P.uKeep
  uBreak_nonneg : 0 ≤ P.uBreak
  βKeep_nonneg : 0 ≤ P.βKeep
  βKeep_lt_one : P.βKeep < 1
  βBreak_nonneg : 0 ≤ P.βBreak
  βBreak_lt_one : P.βBreak < 1

namespace Problem

variable (P : Problem)

/-- Stage payoff of an action (`true` = break). -/
def u : Bool → ℝ
  | true => P.uBreak
  | false => P.uKeep

/-- Continuation weight of an action (`true` = break). -/
def β : Bool → ℝ
  | true => P.βBreak
  | false => P.βKeep

/-- DEFINITION. Probability-and-discount weight of reaching epoch `k` still trusted. -/
def weight (plan : ℕ → Bool) (k : ℕ) : ℝ := ∏ j ∈ range k, P.β (plan j)

/-- DEFINITION. Expected discounted payoff earned at epoch `k`. -/
def term (plan : ℕ → Bool) (k : ℕ) : ℝ := P.weight plan k * P.u (plan k)

/-- DEFINITION. Value of a plan. -/
def value (plan : ℕ → Bool) : ℝ := ∑' k, P.term plan k

/-- The plan that always keeps faith. -/
def keepAlways : ℕ → Bool := fun _ => false

/-- The plan that breaks faith at the first epoch and keeps it thereafter. -/
def breakOnce : ℕ → Bool := fun k => k == 0

/-- Value of keeping faith forever, in closed form. -/
def keepValue : ℝ := P.uKeep / (1 - P.βKeep)

variable {P}

lemma u_nonneg (hP : P.Valid) (a : Bool) : 0 ≤ P.u a := by
  cases a
  · exact hP.uKeep_nonneg
  · exact hP.uBreak_nonneg

lemma β_nonneg (hP : P.Valid) (a : Bool) : 0 ≤ P.β a := by
  cases a
  · exact hP.βKeep_nonneg
  · exact hP.βBreak_nonneg

lemma β_le_max (a : Bool) : P.β a ≤ max P.βKeep P.βBreak := by
  cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma u_le_max (a : Bool) : P.u a ≤ max P.uKeep P.uBreak := by
  cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma weight_nonneg (hP : P.Valid) (plan : ℕ → Bool) (k : ℕ) : 0 ≤ P.weight plan k :=
  prod_nonneg fun j _ => β_nonneg hP (plan j)

lemma weight_le_pow (hP : P.Valid) (plan : ℕ → Bool) (k : ℕ) :
    P.weight plan k ≤ (max P.βKeep P.βBreak) ^ k := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight, prod_range_succ, pow_succ]
    exact mul_le_mul ih (β_le_max _) (β_nonneg hP _)
      (pow_nonneg (le_trans hP.βKeep_nonneg (le_max_left _ _)) _)

lemma term_nonneg (hP : P.Valid) (plan : ℕ → Bool) (k : ℕ) : 0 ≤ P.term plan k :=
  mul_nonneg (weight_nonneg hP plan k) (u_nonneg hP _)

/-- Every plan has a well-defined (absolutely convergent) value. -/
theorem summable_term (hP : P.Valid) (plan : ℕ → Bool) : Summable (P.term plan) := by
  have hm0 : 0 ≤ max P.βKeep P.βBreak := le_trans hP.βKeep_nonneg (le_max_left _ _)
  have hm1 : max P.βKeep P.βBreak < 1 := max_lt hP.βKeep_lt_one hP.βBreak_lt_one
  refine Summable.of_nonneg_of_le (term_nonneg hP plan) (fun k => ?_)
    ((summable_geometric_of_lt_one hm0 hm1).mul_left (max P.uKeep P.uBreak))
  rw [term, mul_comm]
  exact mul_le_mul (u_le_max _) (weight_le_pow hP plan k) (weight_nonneg hP plan k)
    (le_trans hP.uKeep_nonneg (le_max_left _ _))

/-- One-step recursion for the weights. -/
lemma weight_succ (plan : ℕ → Bool) (k : ℕ) :
    P.weight plan (k + 1) = P.β (plan 0) * P.weight (fun j => plan (j + 1)) k := by
  rw [weight, prod_range_succ', mul_comm]
  rfl

/-- One-step recursion for finite-horizon values: the Bellman decomposition. -/
lemma partial_succ (plan : ℕ → Bool) (N : ℕ) :
    ∑ k ∈ range (N + 1), P.term plan k =
      P.u (plan 0) + P.β (plan 0) * ∑ k ∈ range N, P.term (fun j => plan (j + 1)) k := by
  rw [sum_range_succ', add_comm, mul_sum]
  congr 1
  · simp [term, weight]
  · refine sum_congr rfl fun k _ => ?_
    rw [term, weight_succ, term, mul_assoc]

lemma keepValue_fixed (hP : P.Valid) : P.uKeep + P.βKeep * P.keepValue = P.keepValue := by
  have h : (1 - P.βKeep) ≠ 0 := by linarith [hP.βKeep_lt_one]
  unfold keepValue
  field_simp
  ring

lemma keepValue_nonneg (hP : P.Valid) : 0 ≤ P.keepValue :=
  div_nonneg hP.uKeep_nonneg (by linarith [hP.βKeep_lt_one])

/-- Under the no-gain condition every finite-horizon value is bounded by `keepValue`. -/
lemma partial_le (hP : P.Valid) (hc : P.uBreak ≤ (1 - P.βBreak) * P.keepValue) :
    ∀ (N : ℕ) (plan : ℕ → Bool), ∑ k ∈ range N, P.term plan k ≤ P.keepValue := by
  intro N
  induction N with
  | zero => intro plan; simpa using keepValue_nonneg hP
  | succ N ih =>
    intro plan
    rw [partial_succ]
    have hrest := ih (fun j => plan (j + 1))
    cases h0 : plan 0
    · show P.uKeep + P.βKeep * _ ≤ _
      have := mul_le_mul_of_nonneg_left hrest hP.βKeep_nonneg
      linarith [keepValue_fixed hP]
    · show P.uBreak + P.βBreak * _ ≤ _
      have := mul_le_mul_of_nonneg_left hrest hP.βBreak_nonneg
      nlinarith

/-- PROVED. Keeping faith forever is worth `u_keep / (1 - β_keep)`. -/
theorem value_keepAlways (hP : P.Valid) : P.value keepAlways = P.keepValue := by
  have hterm : P.term keepAlways = fun k => P.uKeep * P.βKeep ^ k := by
    funext k
    simp [term, weight, keepAlways, u, β, mul_comm]
  rw [value, hterm, tsum_mul_left, tsum_geometric_of_lt_one hP.βKeep_nonneg hP.βKeep_lt_one,
    keepValue, div_eq_mul_inv]

/-- PROVED. Breaking faith once and keeping it thereafter is worth
`u_break + β_break · u_keep / (1 - β_keep)`. -/
theorem value_breakOnce (hP : P.Valid) :
    P.value breakOnce = P.uBreak + P.βBreak * P.keepValue := by
  have hs := summable_term hP breakOnce
  rw [value, hs.tsum_eq_zero_add]
  have h0 : P.term breakOnce 0 = P.uBreak := by simp [term, weight, breakOnce, u]
  have hk : (fun k => P.term breakOnce (k + 1)) = fun k => P.βBreak * P.term keepAlways k := by
    funext k
    rw [term, weight_succ, term]
    simp [breakOnce, keepAlways, β, u, mul_assoc]
    left; left; rfl
  rw [h0, hk, tsum_mul_left]
  congr 2
  exact value_keepAlways hP

/-- **PROVED. Keeping faith is optimal among all plans iff breaking does not pay once.**
For a valid problem, `value plan ≤ value keepAlways` for every plan `ℕ → Bool` iff
`u_break ≤ (1 - β_break) · u_keep / (1 - β_keep)`. -/
theorem keep_optimal_iff (hP : P.Valid) :
    (∀ plan, P.value plan ≤ P.value keepAlways) ↔
      P.uBreak ≤ (1 - P.βBreak) * P.keepValue := by
  rw [value_keepAlways hP]
  constructor
  · intro h
    have := h breakOnce
    rw [value_breakOnce hP] at this
    linarith
  · intro hc plan
    exact Real.tsum_le_of_sum_range_le (term_nonneg hP plan) (fun N => partial_le hP hc N plan)

end Problem

end

end FortyTwo.Law.Enforcement.Reputation
