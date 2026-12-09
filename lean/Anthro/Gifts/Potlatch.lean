/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Competitive giving as an all-pay contest (stylised)

Two rivals give away (or destroy) wealth to win a status prize worth `V > 0` to each; the larger
gift wins, and both gifts are spent whatever happens: an all-pay auction. M. R. Baye,
D. Kovenock and C. G. de Vries (1996), "The all-pay auction with complete information",
*Economic Theory* 8(2):291–305, doi 10.1007/BF01211819; Y.-K. Che and I. Gale (1998), "Caps on
political lobbying", *American Economic Review* 88(3):643–651 [verify]. Only the incentive
structure is modelled.

A mixed strategy is given by its distribution function. A bid `b` against an opponent whose bid
has distribution function `F` (no atom at `b`, or ties resolved as stated) earns
`V·F(b) - b`. A profile is an equilibrium iff every bid in each rival's support earns that rival's
maximal payoff (NAMED PREMISE: the standard indifference characterisation of mixed equilibria).

## Symmetric rivals

* `sym_indifferent`, `sym_no_better`: against the uniform distribution on `[0, V]`, every bid in
  `[0, V]` earns `0` and no bid `b ≥ 0` earns more: uniform bids on `[0, V]` form a symmetric equilibrium.
* `sym_expected_gift`, `sym_full_dissipation`: each rival's expected gift is `V/2`, so the two
  together give away `V` in expectation: the whole prize (BRIDGE, Baye–Kovenock–de Vries).

## A wealth cap

The poorer rival can give at most `W`, with `0 < W < V`; all ties go to the richer rival
(NAMED PREMISE). Candidate equilibrium: the richer rival bids uniformly with density `1/V` on
`[0, W)` and puts the remaining mass `1 - W/V` on `W`; the poorer rival bids `0` with probability
`1 - W/V` and with density `1/V` on `(0, W]`.

* `cap_poor_indifferent`: every bid in `[0, W]` earns the poorer rival `0`.
* `cap_rich_indifferent`, `cap_rich_no_better`: every bid in `[0, W]` earns the richer rival
  `V - W`, and no bid `b ≥ 0` earns more.
* `cap_poor_win_prob`: the poorer rival wins with probability exactly `W²/(2V²)`.
  `cap_rich_win_prob`: its complement is `1 - W²/(2V²)`; this is the richer rival's win
  probability because a bid never beats the richer rival's atom at `W` and ties elsewhere have
  probability `0` (a reading of `poorWinProb`, not a separate theorem). It is not `1 - W/(2V)`:
  `naive_poor_win` shows the latter is what uniform bids on `[0, W]` against uniform bids on
  `[0, V]` would give, and `naive_not_equilibrium` shows that pairing is not an equilibrium.
* `cap_expected_gifts`: expected gifts `W - W²/(2V)` (richer) and `W²/(2V)` (poorer); total
  expected giving is `W`, a fraction `W/V` of the prize.

Readings (that potlatch rivalry converted wealth into rank, and that a cap on what one side can
give hands the rank to the other) are THESIS.
-/

namespace Unification.Anthro.Gifts.Potlatch

open intervalIntegral

noncomputable section

/-- Payoff of bid `b` against an opponent with distribution function `F`. -/
def payoff (V : ℝ) (F : ℝ → ℝ) (b : ℝ) : ℝ := V * F b - b

/-! ## Symmetric rivals -/

open Classical in
/-- Distribution function of the uniform distribution on `[0, V]`. -/
def uniformCDF (V b : ℝ) : ℝ := if b ≤ 0 then 0 else if b ≤ V then b / V else 1

theorem sym_indifferent {V b : ℝ} (hV : 0 < V) (hb0 : 0 ≤ b) (hbV : b ≤ V) :
    payoff V (uniformCDF V) b = 0 := by
  unfold payoff uniformCDF
  split_ifs with h1
  · have : b = 0 := le_antisymm h1 hb0
    subst this; ring
  · field_simp; ring

theorem sym_no_better {V b : ℝ} (hV : 0 < V) (hb0 : 0 ≤ b) : payoff V (uniformCDF V) b ≤ 0 := by
  by_cases hbV : b ≤ V
  · rw [sym_indifferent hV hb0 hbV]
  · unfold payoff uniformCDF
    have h1 : ¬ b ≤ 0 := by linarith
    simp only [h1, hbV, ↓reduceIte]
    linarith

/-- Expected gift under the uniform distribution on `[0, V]`. -/
theorem sym_expected_gift {V : ℝ} (hV : 0 < V) : ∫ b in (0 : ℝ)..V, b * (1 / V) = V / 2 := by
  rw [intervalIntegral.integral_mul_const, integral_id]
  field_simp
  ring

/-- **Full dissipation**: the two expected gifts add up to the prize. -/
theorem sym_full_dissipation {V : ℝ} (hV : 0 < V) :
    2 * ∫ b in (0 : ℝ)..V, b * (1 / V) = V := by
  rw [sym_expected_gift hV]; ring

/-! ## A wealth cap -/

open Classical in
/-- Distribution function of the richer rival's bid, evaluated just below `b` (what the poorer
rival must beat; all ties go to the richer rival). -/
def richCDFbelow (V W b : ℝ) : ℝ := if b ≤ 0 then 0 else if b ≤ W then b / V else 1

open Classical in
/-- Distribution function of the poorer rival's bid (atom `1 - W/V` at `0`). -/
def poorCDF (V W b : ℝ) : ℝ := if b < 0 then 0 else if b ≤ W then (V - W + b) / V else 1

/-- **The poorer rival is indifferent on `[0, W]`**, earning `0`. -/
theorem cap_poor_indifferent {V W b : ℝ} (hV : 0 < V) (hb0 : 0 ≤ b) (hbW : b ≤ W) :
    payoff V (richCDFbelow V W) b = 0 := by
  unfold payoff richCDFbelow
  split_ifs with h1
  · have : b = 0 := le_antisymm h1 hb0
    subst this; ring
  · field_simp; ring

/-- **The richer rival is indifferent on `[0, W]`**, earning `V - W`. -/
theorem cap_rich_indifferent {V W b : ℝ} (hV : 0 < V) (hb0 : 0 ≤ b) (hbW : b ≤ W) :
    payoff V (poorCDF V W) b = V - W := by
  unfold payoff poorCDF
  have h1 : ¬ b < 0 := not_lt.2 hb0
  simp only [h1, hbW, ↓reduceIte]
  field_simp; ring

/-- **... and no bid `b ≥ 0` earns the richer rival more.** -/
theorem cap_rich_no_better {V W b : ℝ} (hV : 0 < V) (hb0 : 0 ≤ b) :
    payoff V (poorCDF V W) b ≤ V - W := by
  by_cases hbW : b ≤ W
  · rw [cap_rich_indifferent hV hb0 hbW]
  · unfold payoff poorCDF
    have h1 : ¬ b < 0 := not_lt.2 hb0
    simp only [h1, hbW, ↓reduceIte]
    linarith

/-- The integrand's second factor is the chance that the poorer rival bids above `b`. -/
theorem poor_above {V W b : ℝ} (hV : 0 < V) (hb0 : 0 ≤ b) (hbW : b ≤ W) :
    1 - poorCDF V W b = (W - b) / V := by
  unfold poorCDF
  simp only [not_lt.2 hb0, hbW, ↓reduceIte]
  field_simp
  ring

/-- Probability that the poorer rival wins: the richer rival's density `1/V` on `[0, W)` times
the chance `1 - poorCDF V W b` that the poorer rival bids above `b`; the richer rival's atom at `W` is
never beaten. -/
def poorWinProb (V W : ℝ) : ℝ := ∫ b in (0 : ℝ)..W, 1 / V * (1 - poorCDF V W b)

/-- **The poorer rival wins with probability exactly `W²/(2V²)`.** -/
theorem cap_poor_win_prob {V W : ℝ} (hV : 0 < V) (hW : 0 ≤ W) :
    poorWinProb V W = W ^ 2 / (2 * V ^ 2) := by
  unfold poorWinProb
  have e : Set.EqOn (fun b : ℝ => 1 / V * (1 - poorCDF V W b))
      (fun b => (W - b) * (1 / V ^ 2)) (Set.uIcc 0 W) := by
    intro b hb
    rw [Set.uIcc_of_le hW] at hb
    simp only
    rw [poor_above hV hb.1 hb.2]
    field_simp
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
    intervalIntegrable_const intervalIntegral.intervalIntegrable_id, integral_const, integral_id]
  simp only [sub_zero, smul_eq_mul]
  field_simp
  ring

/-- **Expected gifts under the cap**: the richer rival gives `W - W²/(2V)` (density `1/V` on
`[0, W)`, atom `1 - W/V` at `W`), the poorer `W²/(2V)`; together `W`. -/
theorem cap_expected_gifts {V W : ℝ} (hV : 0 < V) :
    (∫ b in (0 : ℝ)..W, b * (1 / V)) + W * (1 - W / V) = W - W ^ 2 / (2 * V) ∧
      (∫ b in (0 : ℝ)..W, b * (1 / V)) = W ^ 2 / (2 * V) ∧
      ((∫ b in (0 : ℝ)..W, b * (1 / V)) + W * (1 - W / V)) +
        (∫ b in (0 : ℝ)..W, b * (1 / V)) = W := by
  have hI : (∫ b in (0 : ℝ)..W, b * (1 / V)) = W ^ 2 / (2 * V) := by
    rw [intervalIntegral.integral_mul_const, integral_id]
    field_simp
    ring
  refine ⟨?_, hI, ?_⟩ <;> rw [hI] <;> field_simp <;> ring

/-- Complement of `cap_poor_win_prob`. Read as the richer rival's win probability: a bid never
beats the richer rival's atom at `W`, and ties elsewhere have probability `0`. -/
theorem cap_rich_win_prob {V W : ℝ} (hV : 0 < V) (hW : 0 ≤ W) :
    1 - poorWinProb V W = 1 - W ^ 2 / (2 * V ^ 2) := by
  rw [cap_poor_win_prob hV hW]

/-- The cap formula reduces to the symmetric one at `W = V`: the poorer rival wins with
probability `1/2`. -/
theorem cap_symmetric_limit {V : ℝ} (hV : 0 < V) : poorWinProb V V = 1 / 2 := by
  rw [cap_poor_win_prob hV hV.le]
  field_simp

/-- **Where `1 - W/(2V)` comes from** (not an equilibrium): if the poorer rival bid uniformly on
`[0, W]` and the richer uniformly on `[0, V]`, the poorer would win with probability `W/(2V)`.
That pairing is not an equilibrium (`naive_not_equilibrium`). -/
theorem naive_poor_win {V W : ℝ} (hV : 0 < V) (hW : 0 < W) :
    ∫ b in (0 : ℝ)..W, 1 / W * (b / V) = W / (2 * V) := by
  have e : (fun b : ℝ => 1 / W * (b / V)) = fun b => b * (1 / (W * V)) := by
    funext b; field_simp
  rw [e, intervalIntegral.integral_mul_const, integral_id]
  field_simp
  ring

/-- **The naive pairing is not an equilibrium.** Against a poorer rival bidding uniformly on
`[0, W]` (distribution function `uniformCDF W`), every bid `b > W` earns the richer rival `V - b`,
strictly less than the `V - W` earned by bidding `W`. So uniform bids on `[0, V]` by the richer
rival include bids in `(W, V]` that do not earn the maximum. -/
theorem naive_not_equilibrium {V W b : ℝ} (hW : 0 < W) (hWb : W < b) :
    payoff V (uniformCDF W) b = V - b ∧ payoff V (uniformCDF W) W = V - W ∧
      payoff V (uniformCDF W) b < payoff V (uniformCDF W) W := by
  have hb : ¬ b ≤ 0 := by linarith
  have hbW : ¬ b ≤ W := not_le.2 hWb
  have h1 : payoff V (uniformCDF W) b = V - b := by
    unfold payoff uniformCDF; simp only [hb, hbW, ↓reduceIte]; ring
  have h2 : payoff V (uniformCDF W) W = V - W := by
    unfold payoff uniformCDF
    simp only [not_le.2 hW, le_refl, ↓reduceIte, div_self hW.ne']; ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; linarith

end

end Unification.Anthro.Gifts.Potlatch


open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
