/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

/-!
# Submission after defeat as an evolutionarily stable strategy, stylised

Price, Sloman, Gardner, Gilbert & Rohde (1994, *The social competition hypothesis of
depression*, British Journal of Psychiatry 164, 309–315 [verify]); Gilbert & Allan (1998,
*The role of defeat and entrapment (arrested flight) in depression: an exploration of an
evolutionary view*, Psychological Medicine 28, 585–598 [verify]); Maynard Smith & Price (1973,
*The logic of … conflict* [title abridged], Nature 246, 15–18 [verify]) for the stability
criterion. Contests are between people.

## Model (DEFINITION)

Two people contest a resource worth `V`. A first round decides a provisional winner, each side
with probability `1/2`. The provisional loser then either

* **submits** (strategy `S`): displays submission, which ends the contest; the loser pays a
  small cost `c` and the winner takes `V`; or
* **persists** (strategy `P`): escalates; the fight continues, both pay the escalation cost
  `C`, and each wins the resource with probability `1/2`.

Expected payoffs (row player against column player):

* `E(S, S) = (V − c)/2`, `E(P, P) = V/2 − C`,
* `E(S, P) = (−c + V/2 − C)/2`, `E(P, S) = (V + V/2 − C)/2`.

A strategy `s` is evolutionarily stable against `t` (Maynard Smith & Price) if
`E(s, s) > E(t, s)`, or `E(s, s) = E(t, s)` and `E(s, t) > E(t, t)`.

## Main results

* `gain_SS`, `gain_SP` (PROVED): `E(S, S) − E(P, S)` and `E(S, P) − E(P, P)` both equal
  `(2(C − c) − V)/4`.
* `submit_ess_iff` (PROVED): submission is evolutionarily stable iff `2 (C − c) > V`: the
  escalation cost saved by submitting exceeds half the resource.
* `persist_ess_iff` (PROVED): persisting is evolutionarily stable iff `2 (C − c) < V`.
* `exactly_one` (PROVED): away from the boundary `2 (C − c) = V`, exactly one of the two is
  stable.
-/

namespace Anthro.Mind.SocialRank

/-- DEFINITION. The two strategies after a provisional loss. -/
inductive Strat
  | submit
  | persist
  deriving DecidableEq

open Strat

/-- DEFINITION. Expected payoff of the row strategy against the column strategy. -/
noncomputable def E (V C c : ℝ) : Strat → Strat → ℝ
  | submit, submit => (V - c) / 2
  | persist, persist => V / 2 - C
  | submit, persist => (-c + (V / 2 - C)) / 2
  | persist, submit => (V + (V / 2 - C)) / 2

/-- DEFINITION. Evolutionary stability of `s` against the other strategy `t`. -/
def IsESS (V C c : ℝ) (s t : Strat) : Prop :=
  E V C c t s < E V C c s s ∨ (E V C c s s = E V C c t s ∧ E V C c t t < E V C c s t)

/-- PROVED. `E(S, S) − E(P, S) = (2(C − c) − V)/4`. -/
theorem gain_SS (V C c : ℝ) :
    E V C c submit submit - E V C c persist submit = (2 * (C - c) - V) / 4 := by
  simp only [E]; ring

/-- PROVED. `E(S, P) − E(P, P) = (2(C − c) − V)/4`. -/
theorem gain_SP (V C c : ℝ) :
    E V C c submit persist - E V C c persist persist = (2 * (C - c) - V) / 4 := by
  simp only [E]; ring

/-- PROVED. Submission is evolutionarily stable iff `2 (C − c) > V`. -/
theorem submit_ess_iff (V C c : ℝ) : IsESS V C c submit persist ↔ V < 2 * (C - c) := by
  have h1 := gain_SS V C c
  have h2 := gain_SP V C c
  unfold IsESS
  constructor
  · rintro (h | ⟨_, h⟩) <;> linarith
  · intro h; left; linarith

/-- PROVED. Persisting is evolutionarily stable iff `2 (C − c) < V`. -/
theorem persist_ess_iff (V C c : ℝ) : IsESS V C c persist submit ↔ 2 * (C - c) < V := by
  have h1 := gain_SS V C c
  have h2 := gain_SP V C c
  unfold IsESS
  constructor
  · rintro (h | ⟨_, h⟩) <;> linarith
  · intro h; left; linarith

/-- PROVED. Away from the boundary, exactly one strategy is stable. -/
theorem exactly_one {V C c : ℝ} (h : V ≠ 2 * (C - c)) :
    (IsESS V C c submit persist ∧ ¬ IsESS V C c persist submit) ∨
      (IsESS V C c persist submit ∧ ¬ IsESS V C c submit persist) := by
  rw [submit_ess_iff, persist_ess_iff]
  rcases lt_or_gt_of_ne h with h | h
  · left; exact ⟨h, by linarith⟩
  · right; exact ⟨h, by linarith⟩

end Anthro.Mind.SocialRank
