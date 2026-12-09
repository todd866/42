/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Anthro.States.EliteContest
import Anthro.SocialStructure.NonlinearCompetition

/-!
# Throughline: the elite contest is the group contest at exponent one

Two modules formalise a Tullock-form contest separately:

* `Unification.Anthro.States.EliteContest.payoff`: an aspirant spending `x` against total
  rival spending `S` receives `V · x / (x + S) - x`;
* `Unification.Anthro.SocialStructure.contestShare`: a prize `R` split among groups in
  proportion to `Z_g ^ a`, with weights `Q`.

`elite_payoff_eq_contestShare` proves that the first is the second with exponent `a = 1`
and unit weights, less the spending. `elite_positions_fully_allocated` then derives the
fact that the elite contest hands out its whole prize from `contestShare_total` of the
group-competition module (which is stated with the upstream weighted mean `wMean`).

Labels: both theorems are PROVED (bridges between modules of this repository).
-/

namespace Unification.Throughline.Contest

open Finset Unification.Anthro.Price

variable {γ : Type*} [DecidableEq γ]

/-- PROVED. **The elite contest payoff is a contest share at `a = 1`.** For contestants `G`
with spending profile `x` and a contestant `g ∈ G`, the elite-contest payoff against the
others' total spending equals the group-contest share of the prize `V` (unit weights,
exponent `1`) minus `g`'s own spending. -/
theorem elite_payoff_eq_contestShare (G : Finset γ) (V : ℝ) (x : γ → ℝ) {g : γ}
    (hg : g ∈ G) :
    Unification.Anthro.States.EliteContest.payoff V (x g) (∑ h ∈ G.erase g, x h) =
      Unification.Anthro.SocialStructure.contestShare G (fun _ => 1) V 1 x g - x g := by
  unfold Unification.Anthro.States.EliteContest.payoff
    Unification.Anthro.SocialStructure.contestShare
  simp only [Real.rpow_one, one_mul]
  rw [add_sum_erase G x hg]

/-- PROVED. **All elite positions are handed out.** When total spending is nonzero, the
contestants' winnings (payoff plus own spending) add up to the prize `V`. Derived from
`contestShare_total` of the group-competition module through
`elite_payoff_eq_contestShare`. -/
theorem elite_positions_fully_allocated (G : Finset γ) (V : ℝ) (x : γ → ℝ)
    (hS : ∑ h ∈ G, x h ≠ 0) :
    ∑ g ∈ G, (Unification.Anthro.States.EliteContest.payoff V (x g)
        (∑ h ∈ G.erase g, x h) + x g) = V := by
  have htot := Unification.Anthro.SocialStructure.contestShare_total (G := G)
    (Q := fun _ => 1) V 1 x (by simpa only [Real.rpow_one, one_mul] using hS)
  have hsum : ∑ g ∈ G, (Unification.Anthro.States.EliteContest.payoff V (x g)
        (∑ h ∈ G.erase g, x h) + x g) =
      ∑ g ∈ G, (fun _ => (1 : ℝ)) g *
        Unification.Anthro.SocialStructure.contestShare G (fun _ => 1) V 1 x g := by
    refine sum_congr rfl fun g hg => ?_
    rw [elite_payoff_eq_contestShare G V x hg]
    ring
  rw [hsum]
  exact htot

end Unification.Throughline.Contest
