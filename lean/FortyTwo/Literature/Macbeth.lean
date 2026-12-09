/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Anthro.States.Olson
import Anthro.States.EliteContest

/-!
# *Macbeth*: a Fruitless Crown and a Short Horizon

**CONJECTURE (`macbethConjecture`):** Reading Macbeth's reign through two landed modules. The
Weird Sisters' prophecy (*"Thou shalt get kings, though thou be none"*, Act I, Scene 3) fixes
Macbeth's dynastic horizon at his own life (*"Upon my head they plac'd a fruitless crown, / And
put a barren sceptre in my gripe"*, Act III, Scene 1). In Olson's stationary-bandit model
(`Anthro.States.Olson`) a ruler with a short horizon takes everything. The same prophecy
multiplies the credible claimants to the crown, which in a Tullock contest
(`Anthro.States.EliteContest`) raises what the claimants together burn in the fight.

## What the formal model proves

1. **A barren sceptre takes everything (`fruitless_crown_takes_everything`).** If the weight
   Macbeth puts on future yield is at most `1/2`, his revenue-maximising rate is `1`: the
   roving-bandit regime of purges and confiscation (*"I am in blood / Stepp'd in so far"*).
2. **A line of kings would take less (`a_line_of_kings_takes_less`).** For horizons
   `1/2 ≤ δ < δ'`, the longer horizon sets a strictly lower rate. Malcolm, who expects heirs,
   has more reason than Macbeth to leave Scotland productive.
3. **More claimants, more waste (`more_claimants_more_waste`,
   `each_claimant_expects_less`).** With `n` claimants contesting a crown of value `V`, total
   equilibrium spending is `(n - 1)/n · V`, strictly rising in `n`, while each claimant's
   expected rent `V/n²` falls.

## Where the formal reading stops

The Olson model has a ruler choosing a tax rate; Macbeth chooses murders, and the play is about
what they do to him (*"Macbeth does murder sleep"*), to Lady Macbeth, and to the moral order
that the play restores. The task's preferred pairing, selectorate theory (a small winning
coalition held by private goods, with loyalty failing once a challenger can offer the
coalition a better place), is stated here as a NAMED PREMISE in prose, not proved: Angus's
*"Those he commands move only in command, / Nothing in love"* (Act V, Scene 2) is the moment
that premise describes. The witches, the supernatural soliciting, and the equivocation of the
prophecies are outside the model.
-/

namespace FortyTwo.Literature.Macbeth

noncomputable section

open FortyTwo.Primitives
open Unification.Anthro.States.Olson
open Unification.Anthro.States.EliteContest

/-- Epistemic tag: identifying Macbeth's reign with the short-horizon stationary bandit and a
Tullock contest for the crown is a conjecture. -/
def macbethConjecture : ClaimStatus := .conjecture

/-- **A barren sceptre takes everything:** with horizon weight `0 ≤ δ ≤ 1/2`, the optimal rate
is `1` and no rate in `[0, 1]` does better (`horizon_tax`). -/
theorem fruitless_crown_takes_everything {δ : ℝ} (h0 : 0 ≤ δ) (h : δ ≤ 1 / 2) :
    optimalTax δ = 1 ∧ ∀ t, 0 ≤ t → t ≤ 1 → horizonObjective δ t ≤ horizonObjective δ 1 := by
  obtain ⟨-, hmax, hlow, -⟩ := horizon_tax h0
  have h1 := hlow h
  refine ⟨h1, fun t ht0 ht1 => ?_⟩
  have := hmax t ht0 ht1
  rwa [h1] at this

/-- **With no weight on the future the rule is pure plunder:** at `δ = 0` the rate `1` is the
unique maximiser (`roving_bandit`). -/
theorem no_heir_no_restraint :
    optimalTax 0 = 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, horizonObjective 0 t = horizonObjective 0 1 → t = 1 :=
  ⟨roving_bandit.1, roving_bandit.2.2.2⟩

/-- **A line of kings takes less:** for `1/2 ≤ δ < δ'`, `optimalTax δ' < optimalTax δ`
(`horizon_comparative_static`). -/
theorem a_line_of_kings_takes_less {δ δ' : ℝ} (h1 : 1 / 2 ≤ δ) (h12 : δ < δ') :
    optimalTax δ' < optimalTax δ :=
  (horizon_comparative_static h1 h12).1

/-- **More claimants, more waste:** total equilibrium spending `(n - 1)/n · V` rises strictly
with the number of claimants (`total_expenditure`, `total_expenditure_strictMono`). -/
theorem more_claimants_more_waste {V : ℝ} (hV : 0 < V) {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    (n : ℝ) * nashEffort V n < (m : ℝ) * nashEffort V m := by
  rw [total_expenditure V hn, total_expenditure V (by omega)]
  exact total_expenditure_strictMono hV hn hnm

/-- **Each claimant expects less as claimants multiply:** at the symmetric equilibrium each of
`n ≥ 2` claimants nets `V/n²` (`nash_rent`). -/
theorem each_claimant_expects_less {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) :
    payoff V (nashEffort V n) ((n - 1 : ℝ) * nashEffort V n) = V / n ^ 2 :=
  nash_rent V hn hV

/-- **Macbeth and Malcolm in one statement:** a ruler with horizon at most `1/2` takes
everything, while one with a longer horizon `δ' > δ ≥ 1/2` sets a strictly lower rate. -/
theorem macbeth_vs_malcolm {δM δ δ' : ℝ} (hM0 : 0 ≤ δM) (hM : δM ≤ 1 / 2) (h1 : 1 / 2 ≤ δ)
    (h12 : δ < δ') :
    optimalTax δM = 1 ∧ optimalTax δ' < optimalTax δ :=
  ⟨(fruitless_crown_takes_everything hM0 hM).1, a_line_of_kings_takes_less h1 h12⟩

end

end FortyTwo.Literature.Macbeth
