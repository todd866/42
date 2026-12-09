/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Selectorate.Loyalty
import Anthro.Power.ReverseDominance
import Anthro.States.Olson

/-!
# Selectorate theory: rules of thumb as exact corollaries

B. Bueno de Mesquita and A. Smith (2011), *The Dictator's Handbook: Why Bad Behavior Is Almost
Always Good Politics*, PublicAffairs, ISBN 978-1-61039-044-6 [verify]; B. Bueno de Mesquita,
A. Smith, R. M. Siverson and J. D. Morrow (2003), *The Logic of Political Survival*, MIT Press,
doi 10.7551/mitpress/4292.001.0001. Each rule of thumb is stated below as an exact corollary of
the stylised models in `Loyalty`, `Power.ReverseDominance` and `States.Olson`. The prose readings
("this is how leaders should act", "this is why they act so") are THESIS.

* `rule1_keep_coalition_small`: a stable winning coalition in the participation game of
  `Power.ReverseDominance` has exactly `kmin` members (`stable_winning_eq_kmin`), and no winning
  size has a lower least loyalty cost. NAMED PREMISE (re-reading): the dominant's strength `E` in
  that game is read here as the strength the leader's coalition must exceed, and its members as
  the leader's backers.
* `rule2_replaceable_members`: for a fixed coalition, a larger selectorate strictly lowers the
  least private payment that keeps a member loyal.
* `rule3_take_money`: the leader's slack from a revenue base taxed as in Olson's stationary model
  is maximised at Olson's revenue-maximising rate `1/(1 + ε)`, whatever `W` and `S` are. So in
  this combination coalition size changes only how the take is split, not the tax rate; no
  trade-off between extraction and coalition size appears.
* `rule4_pay_just_enough`: the least loyal private payment is the challenger's promise discounted
  by the inclusion chance `W/S`; the challenger's best affordable promise is worth `R / min S p`
  to a defector; and the least total loyalty spending is `min p W` times that promise.
-/

namespace Unification.Anthro.Selectorate.Handbook

open Unification.Anthro.Selectorate.Loyalty

noncomputable section

/-- The least loyalty cost is weakly increasing in coalition size (any regime). -/
theorem loyaltyCost_mono_W {p S R W₁ W₂ : ℝ} (hp : 0 < p) (hS : 0 < S) (hR : 0 ≤ R)
    (h : W₁ ≤ W₂) : loyaltyCost p W₁ S R ≤ loyaltyCost p W₂ S R := by
  have := slack_anti_W hp hS hR h
  unfold slack at this
  linarith

/-- Slack is linear in revenue: `slack p W S R = R · slack p W S 1`. -/
theorem slack_linear (p W S R : ℝ) : slack p W S R = R * slack p W S 1 := by
  unfold slack loyaltyCost; ring

/-- **Rule 1: keep the coalition small.** In the participation game of `Power.ReverseDominance`
(with `E ≥ 0`, `e > 0`, `c > 0`), a stable winning coalition of size `k` has exactly
`kmin E e` members, and for every winning size `k'` its least loyalty cost (public-good price
`p > 0`, selectorate `S > 0`, revenue `R ≥ 0`) is at most that of `k'`. -/
theorem rule1_keep_coalition_small (P : Power.ReverseDominance.Params) (hE : 0 ≤ P.E)
    (he : 0 < P.e) (hc : 0 < P.c) {p S R : ℝ} (hp : 0 < p) (hS : 0 < S) (hR : 0 ≤ R) {k : ℕ}
    (hw : Power.ReverseDominance.Winning P.E P.e k) (hs : Power.ReverseDominance.Stable P k) :
    k = Power.ReverseDominance.kmin P.E P.e ∧
      ∀ k', Power.ReverseDominance.Winning P.E P.e k' →
        loyaltyCost p k S R ≤ loyaltyCost p k' S R := by
  have hk := Power.ReverseDominance.stable_winning_eq_kmin P hE he hc hw hs
  refine ⟨hk, fun k' hw' => ?_⟩
  have hle : Power.ReverseDominance.kmin P.E P.e ≤ k' :=
    (Power.ReverseDominance.additive_winning_iff hE he k').1 hw'
  rw [hk]
  exact loyaltyCost_mono_W hp hS hR (by exact_mod_cast hle)

/-- **Rule 2: prefer replaceable members.** For a coalition of `W > 0`, a challenger's private
promise `x_C > 0` and equal public goods, the least loyal private payment with selectorate `S₂`
is strictly below that with `S₁` whenever `0 < S₁ < S₂`. -/
theorem rule2_replaceable_members {W S₁ S₂ xC g : ℝ} (hW : 0 < W) (hS₁ : 0 < S₁) (h : S₁ < S₂)
    (hx : 0 < xC) :
    IsLeast {xI | Loyal W S₁ xI g xC g} (W / S₁ * xC) ∧
      IsLeast {xI | Loyal W S₂ xI g xC g} (W / S₂ * xC) ∧ W / S₂ * xC < W / S₁ * xC := by
  refine ⟨minimal_payment W S₁ xC g, minimal_payment W S₂ xC g, ?_⟩
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hW hS₁ h) hx

/-- **Rule 3: take money from the people.** With Olson's stationary revenue `A·t·(1 - t)^ε`
(`ε > 0`, `A ≥ 0`), the leader's slack at any tax `t ∈ [0, 1]` is at most her slack at
`t* = 1/(1 + ε)`, for every coalition `0 < W ≤ S` and price `p > 0`. -/
theorem rule3_take_money {p W S A ε t : ℝ} (hp : 0 < p) (hW : 0 < W) (hWS : W ≤ S)
    (hA : 0 ≤ A) (hε : 0 < ε) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    slack p W S (A * States.Olson.revenue ε t) ≤
      slack p W S (A * States.Olson.revenue ε (1 / (1 + ε))) := by
  rw [slack_linear p W S (A * _), slack_linear p W S (A * _)]
  have hs := (slack_bounds hp hW hWS zero_le_one).1
  have hr := (States.Olson.stationary_tax_max hε ht0 ht1).1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hA) hs

/-- **Rule 4: pay the essentials just enough.** With `p, W > 0`, `W ≤ S`, `R ≥ 0`:
(i) with equal public goods the least loyal private payment is `(W/S)·x_C`, the challenger's
promise discounted by the inclusion chance; (ii) a challenger with budget `R` can promise a
defector at most `R / min S p`, and that is attained; (iii) the least total loyalty spending is
`min p W · (R / min S p)`. -/
theorem rule4_pay_just_enough {p W S R xC g : ℝ} (hp : 0 < p) (hW : 0 < W) (hWS : W ≤ S)
    (hR : 0 ≤ R) :
    IsLeast {xI | Loyal W S xI g xC g} (W / S * xC) ∧
    IsGreatest {v | ∃ gC xC, ChallengerFeasible p W R gC xC ∧ v = W / S * xC + gC}
      (R / min S p) ∧
    IsLeast {c | ∃ gI xI, 0 ≤ gI ∧ 0 ≤ xI ∧
        (∀ gC xC, ChallengerFeasible p W R gC xC → W / S * xC + gC ≤ gI + xI) ∧
        c = p * gI + W * xI}
      (min p W * (R / min S p)) :=
  ⟨minimal_payment W S xC g, challenger_best_offer hp hW hWS hR,
    min_loyalty_cost hp hW hWS hR⟩

end

end Unification.Anthro.Selectorate.Handbook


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
