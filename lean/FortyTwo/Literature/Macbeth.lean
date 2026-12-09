/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Anthro.States.Olson
import Anthro.States.EliteContest

/-!
# *Macbeth*: a Fruitless Crown and a Short Horizon

**THESIS (`macbethConjecture`, tagged `ClaimStatus.conjecture`):** the reading below is a thesis; each cited theorem is PROVED or BRIDGE only in the model it states, as labelled. Reading Macbeth's reign through two landed modules. The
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
   (PROVED, cf. `horizon_tax`.)
2. **A line of kings would take less (`a_line_of_kings_takes_less`).** PROVED (cf.
   `horizon_comparative_static`): for horizons `1/2 ≤ δ < δ'`, the longer horizon sets a strictly
   lower rate. `macbeth_vs_malcolm` puts the two together: `δM ≤ 1/2 < δ'` gives
   `optimalTax δM = 1` and `optimalTax δ' < optimalTax δM`. That Malcolm, who expects heirs, has
   more reason than Macbeth to leave Scotland productive is THESIS.
3. **More claimants, more waste (`more_claimants_more_waste`,
   `claimant_rent_is_value_over_n_squared`, `claimant_rent_falls_with_claimants`).** With `n`
   claimants contesting a crown of value `V`, total equilibrium spending is `(n - 1)/n · V`,
   strictly rising in `n` (PROVED, cf. `total_expenditure`, `total_expenditure_strictMono`); each
   claimant's equilibrium rent is `V/n²` (PROVED, cf. `nash_rent`), and for `2 ≤ n < m` the rent
   with `m` claimants is strictly smaller (PROVED).

## Where the formal reading stops

The Olson model has a ruler choosing a tax rate; Macbeth chooses murders, and the play is about
what they do to him (*"Macbeth does murder sleep"*), to Lady Macbeth, and to the moral order
that the play restores. Selectorate theory (a small winning
coalition held by private goods, with loyalty failing once a challenger can offer the
coalition a better place) is stated here as a NAMED PREMISE in prose, not proved: Angus's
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

/-- PROVED (cf. `horizon_tax`). **A barren sceptre takes everything:** with horizon weight
`0 ≤ δ ≤ 1/2`, the optimal rate is `1` and no rate in `[0, 1]` does better. -/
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

/-- PROVED (cf. `horizon_comparative_static`). **A line of kings takes less:** for
`1/2 ≤ δ < δ'`, `optimalTax δ' < optimalTax δ`. -/
theorem a_line_of_kings_takes_less {δ δ' : ℝ} (h1 : 1 / 2 ≤ δ) (h12 : δ < δ') :
    optimalTax δ' < optimalTax δ :=
  (horizon_comparative_static h1 h12).1

/-- PROVED (model corollary; cf. `total_expenditure`, `total_expenditure_strictMono`). **More
claimants, more waste:** total equilibrium spending `(n - 1)/n · V` rises strictly with the
number of claimants. -/
theorem more_claimants_more_waste {V : ℝ} (hV : 0 < V) {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    (n : ℝ) * nashEffort V n < (m : ℝ) * nashEffort V m := by
  rw [total_expenditure V hn, total_expenditure V (by omega)]
  exact total_expenditure_strictMono hV hn hnm

/-- PROVED (cf. `nash_rent`). **Equilibrium rent:** at the symmetric equilibrium each of
`n ≥ 2` claimants nets `V/n²`. -/
theorem claimant_rent_is_value_over_n_squared {V : ℝ} (hV : 0 < V) {n : ℕ} (hn : 2 ≤ n) :
    payoff V (nashEffort V n) ((n - 1 : ℝ) * nashEffort V n) = V / n ^ 2 :=
  nash_rent V hn hV

/-- **The claimants' equilibrium rent falls as claimants multiply:** for `2 ≤ n < m`, the rent
with `m` claimants is strictly below the rent with `n`. PROVED (from
`claimant_rent_is_value_over_n_squared`). -/
theorem claimant_rent_falls_with_claimants {V : ℝ} (hV : 0 < V) {n m : ℕ} (hn : 2 ≤ n)
    (hnm : n < m) :
    payoff V (nashEffort V m) ((m - 1 : ℝ) * nashEffort V m) <
      payoff V (nashEffort V n) ((n - 1 : ℝ) * nashEffort V n) := by
  rw [claimant_rent_is_value_over_n_squared hV hn,
    claimant_rent_is_value_over_n_squared hV (by omega : 2 ≤ m)]
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnm' : (n : ℝ) < m := by exact_mod_cast hnm
  exact div_lt_div_of_pos_left hV (by positivity) (by nlinarith)

/-- PROVED (cf. `fruitless_crown_takes_everything`, `a_line_of_kings_takes_less`). **Macbeth
and Malcolm:** a ruler with horizon `δM ≤ 1/2` sets rate `1`, and a ruler with horizon
`δ' > 1/2` sets a strictly lower rate than he does. -/
theorem macbeth_vs_malcolm {δM δ' : ℝ} (hM0 : 0 ≤ δM) (hM : δM ≤ 1 / 2) (h' : 1 / 2 < δ') :
    optimalTax δM = 1 ∧ optimalTax δ' < optimalTax δM := by
  have h1 := (fruitless_crown_takes_everything hM0 hM).1
  have h2 := a_line_of_kings_takes_less (le_refl (1 / 2 : ℝ)) h'
  have h3 := (fruitless_crown_takes_everything (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl).1
  refine ⟨h1, ?_⟩
  rw [h1]
  rwa [h3] at h2

end

end FortyTwo.Literature.Macbeth
