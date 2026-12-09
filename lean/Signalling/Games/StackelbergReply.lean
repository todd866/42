/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.FudenbergLevine

set_option linter.unusedSectionVars false

/-!
# Discharging the Stackelberg premise for a finite stage game

`FudenbergLevine.payoff_bound` assumed `StackelbergPremise`: when the short-run opponent predicts
the commitment action `a*` with probability above `1 − ε`, its reply gives the long-run player at
least `v`. Here that premise is proved for a finite stage game with a pure commitment action.

The long-run player has finitely many actions `A`, the short-run player finitely many `B`, with
payoffs `u₁ u₂ : A → B → ℝ`, `|u₂| ≤ M`. The action `b*` is a *strict* best reply to `a*` with gap
`g > 0`: `u₂ a* b + g ≤ u₂ a* b*` for every `b ≠ b*`. In period `t` the normal type plays the mixed
action `s t` (with `s t a* = r t`); the short-run player's predicted distribution of the long-run
action is `predDist`: the belief `μ_t` on `a*` plus `1 − μ_t` times `s t`.

* `predDist_self`: the predicted probability of `a*` is exactly `pred μ_t (r t)`.
* `strict_reply`: if the predicted probability of `a*` exceeds `1 − ε` and `ε (g + 2M) < g`, the
  short-run player's only best reply is `b*`.
* `stackelberg_premise`: hence the premise holds with `v = u₁ a* b*`, the long-run player's payoff
  from `a*` against its strict best reply (not shown here to be the Stackelberg payoff, which
  would need `a*` to maximise that over actions).
* `payoff_bound_stage`: the Fudenberg–Levine bound of `FudenbergLevine.payoff_bound`, with
  `StackelbergPremise` discharged under a strict reply gap `g`, `|u₂| ≤ M`, `ε (g + 2M) < g`, and a
  best reply in every period.

## References
* D. Fudenberg & D. K. Levine, *Reputation and equilibrium selection in games with a patient
  player*, Econometrica 57 (1989), 759–778.
-/

open Finset

namespace Unification.Signalling.GameTheory.StackelbergReply

open FudenbergLevine

noncomputable section

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

/-- DEFINITION. The short-run player's predicted distribution of the long-run action, given
belief `μ` in the commitment type (which plays `a0`) and the normal type's mixed action `s`. -/
def predDist (μ : ℝ) (a0 : A) (s : A → ℝ) : A → ℝ :=
  fun a => μ * (if a = a0 then 1 else 0) + (1 - μ) * s a

/-- PROVED. The predicted probability of the commitment action is `pred μ (s a0)`. -/
theorem predDist_self (μ : ℝ) (a0 : A) (s : A → ℝ) : predDist μ a0 s a0 = pred μ (s a0) := by
  simp [predDist, pred]

/-- PROVED. `predDist` is a probability distribution. -/
theorem predDist_dist {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (a0 : A) {s : A → ℝ}
    (hs0 : ∀ a, 0 ≤ s a) (hs1 : ∑ a, s a = 1) :
    (∀ a, 0 ≤ predDist μ a0 s a) ∧ ∑ a, predDist μ a0 s a = 1 := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold predDist
    have := hs0 a
    split_ifs <;> nlinarith
  · simp only [predDist, sum_add_distrib, ← mul_sum, hs1]
    simp

/-- DEFINITION. The short-run player's expected payoff from `b` against the distribution `α`. -/
def expU (u₂ : A → B → ℝ) (α : A → ℝ) (b : B) : ℝ := ∑ a, α a * u₂ a b

/-- DEFINITION. `b` is a best reply to `α`. -/
def IsBR (u₂ : A → B → ℝ) (α : A → ℝ) (b : B) : Prop := ∀ b', expU u₂ α b' ≤ expU u₂ α b

/-- PROVED. If the predicted probability of `a0` exceeds `1 − ε`, with `ε (g + 2M) < g`, every best
reply is the strict best reply `bs` to `a0`. -/
theorem strict_reply {u₂ : A → B → ℝ} {M g ε : ℝ} {a0 : A} {bs : B}
    (hM : ∀ a b, |u₂ a b| ≤ M) (hg : 0 < g) (hgap : ∀ b, b ≠ bs → u₂ a0 b + g ≤ u₂ a0 bs)
    (hε : ε * (g + 2 * M) < g) {α : A → ℝ} (hα0 : ∀ a, 0 ≤ α a) (hα1 : ∑ a, α a = 1)
    (hpred : 1 - ε < α a0) {b : B} (hbr : IsBR u₂ α b) : b = bs := by
  by_contra hb
  have hle := hbr bs
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM a0 bs)
  set d : A → ℝ := fun a => α a * (u₂ a bs - u₂ a b)
  have hdiff : expU u₂ α bs - expU u₂ α b = ∑ a, d a := by
    simp only [expU, d, ← sum_sub_distrib, mul_sub]
  have hsplit : ∑ a, d a = d a0 + ∑ a ∈ univ.erase a0, d a :=
    (add_sum_erase univ d (mem_univ a0)).symm
  have hd0 : α a0 * g ≤ d a0 := by
    have := hgap b hb
    exact mul_le_mul_of_nonneg_left (by linarith) (hα0 a0)
  have hrest : -(2 * M) * ∑ a ∈ univ.erase a0, α a ≤ ∑ a ∈ univ.erase a0, d a := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    have h1 := abs_le.mp (hM a bs)
    have h2 := abs_le.mp (hM a b)
    have : -(2 * M) ≤ u₂ a bs - u₂ a b := by linarith [h1.1, h2.2]
    have := mul_le_mul_of_nonneg_left this (hα0 a)
    simp only [d]
    linarith
  have hmass : ∑ a ∈ univ.erase a0, α a = 1 - α a0 := by
    have := add_sum_erase univ α (mem_univ a0)
    linarith
  rw [hmass] at hrest
  have hpos : 0 < ∑ a, d a := by
    rw [hsplit]
    nlinarith
  linarith

/-- BRIDGE (Fudenberg–Levine, finite stage game, pure commitment action). If in each period the
short-run player best-replies to its predicted distribution, the long-run player plays `a0`,
and `ε (g + 2M) < g`, then `StackelbergPremise` holds with `v = u₁ a0 bs`. -/
theorem stackelberg_premise {u₁ u₂ : A → B → ℝ} {M g ε : ℝ} {a0 : A} {bs : B}
    (hM : ∀ a b, |u₂ a b| ≤ M) (hg : 0 < g) (hgap : ∀ b, b ≠ bs → u₂ a0 b + g ≤ u₂ a0 bs)
    (hε : ε * (g + 2 * M) < g) {μ₀ : ℝ} (hμ0 : 0 < μ₀) (hμ1 : μ₀ ≤ 1) {r : ℕ → ℝ}
    (s : ℕ → A → ℝ) (hs0 : ∀ t a, 0 ≤ s t a) (hs1 : ∀ t, ∑ a, s t a = 1)
    (hsr : ∀ t, s t a0 = r t) (b : ℕ → B)
    (hb : ∀ t, IsBR u₂ (predDist (post μ₀ r t) a0 (s t)) (b t)) (T : ℕ) :
    StackelbergPremise μ₀ r ε (u₁ a0 bs) (fun t => u₁ a0 (b t)) T := by
  have hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1 := by
    intro t
    rw [← hsr t]
    refine ⟨hs0 t a0, ?_⟩
    rw [← hs1 t]
    exact single_le_sum (fun a _ => hs0 t a) (mem_univ a0)
  intro t _ hpred
  have hm := post_mem hμ0 hμ1 hr t
  have hd := predDist_dist hm.1.le hm.2 a0 (hs0 t) (hs1 t)
  have hp : 1 - ε < predDist (post μ₀ r t) a0 (s t) a0 := by
    rw [predDist_self, hsr]; exact hpred
  have := strict_reply hM hg hgap hε hd.1 hd.2 hp (hb t)
  simp [this]

/-- BRIDGE (Fudenberg–Levine payoff bound, finite stage game, premise discharged). Under the
hypotheses of `stackelberg_premise`, with `m ≤ u₁ a0 b` for every `b`, the normalised discounted payoff of
playing `a0` for `T` periods is at least `(1 − δ^T) v − (1 − δ) L (v − m)`, `v = u₁ a0 bs`,
`L = log μ₀ / log (1 − ε)`. -/
theorem payoff_bound_stage {u₁ u₂ : A → B → ℝ} {M g ε : ℝ} {a0 : A} {bs : B}
    (hM : ∀ a b, |u₂ a b| ≤ M) (hg : 0 < g) (hgap : ∀ b, b ≠ bs → u₂ a0 b + g ≤ u₂ a0 bs)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hε : ε * (g + 2 * M) < g) {μ₀ : ℝ} (hμ0 : 0 < μ₀)
    (hμ1 : μ₀ ≤ 1) {r : ℕ → ℝ} (s : ℕ → A → ℝ) (hs0 : ∀ t a, 0 ≤ s t a)
    (hs1 : ∀ t, ∑ a, s t a = 1) (hsr : ∀ t, s t a0 = r t) (b : ℕ → B)
    (hb : ∀ t, IsBR u₂ (predDist (post μ₀ r t) a0 (s t)) (b t)) {m δ : ℝ}
    (hm : ∀ b', m ≤ u₁ a0 b') (hδ : 0 < δ) (hδ1 : δ < 1) (T : ℕ) :
    (1 - δ ^ T) * u₁ a0 bs - (1 - δ) * (Real.log μ₀ / Real.log (1 - ε)) * (u₁ a0 bs - m) ≤
      (1 - δ) * ∑ t ∈ range T, δ ^ t * u₁ a0 (b t) := by
  have hr : ∀ t, 0 ≤ r t ∧ r t ≤ 1 := by
    intro t
    rw [← hsr t]
    refine ⟨hs0 t a0, ?_⟩
    rw [← hs1 t]
    exact single_le_sum (fun a _ => hs0 t a) (mem_univ a0)
  exact payoff_bound (x := fun t => u₁ a0 (b t)) hμ0 hμ1 hr hε0 hε1 (hm bs) (fun t => hm (b t))
    (stackelberg_premise hM hg hgap hε hμ0 hμ1 s hs0 hs1 hsr b hb T) hδ hδ1

end

end Unification.Signalling.GameTheory.StackelbergReply

#print axioms Unification.Signalling.GameTheory.StackelbergReply.strict_reply
#print axioms Unification.Signalling.GameTheory.StackelbergReply.payoff_bound_stage
