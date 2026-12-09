/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Selectorate theory: the loyalty norm and the leader's slack

B. Bueno de Mesquita, A. Smith, R. M. Siverson and J. D. Morrow (2003), *The Logic of Political
Survival*, MIT Press, doi 10.7551/mitpress/4292.001.0001. In the book a coalition member who
backs a challenger is not sure to be kept in the challenger's eventual coalition; the chance of
inclusion is of order `W/S`, and it applies to the continuation of an infinite-horizon game. The
model here is a stylised one-shot reading: one comparison of the incumbent's offer against the
challenger's promise. Discounting and the dynamic game are not modelled.

## Setting

The selectorate has `S` persons; the winning coalition has `W` of them, `0 < W ≤ S`.

* **Inclusion chance (`inclusion_prob`).** If the challenger's coalition is a uniformly chosen
  `W`-subset of the `S` selectors, a given selector is in it with probability `W/S`: the number of
  `W`-subsets containing a given person is `C(S-1, W-1)`, and `C(S-1, W-1)/C(S, W) = W/S`.
* **Defection lottery.** A member who defects gets the challenger's private good `x_C` and public
  good `g_C` if included (chance `π`), and only `g_C` if not: `defectValue π x_C g_C`.
  With `π = W/S` it is `(W/S)·x_C + g_C` (`defectValue_eq`).
* **Loyalty.** A member offered `x_I, g_I` by the incumbent stays loyal iff the defection value is
  at most `x_I + g_I` (`Loyal`).

## Results

* `loyal_iff_margin`: loyal iff the underpayment `x_C - x_I` is at most
  `(1 - W/S)·x_C + (g_I - g_C)`.
* `underpayment_margin`: with equal public goods the largest underpayment a loyal member accepts
  is exactly `(1 - W/S)·x_C`; it is strictly larger for smaller `W/S`.
* `minimal_payment`: with equal public goods the least loyal private payment is `(W/S)·x_C`.
* `challenger_best_offer`: a challenger with budget `R` (public good at price `p`, private goods
  split over `W`) can promise a defector at most `R / min S p`, and that is attained.
* `incumbent_min_cost`: the incumbent's least cost of giving each member welfare `V` is
  `min p W · V`.
* `min_loyalty_cost`: the least the incumbent must spend to keep every member loyal against every
  affordable challenger promise is `loyaltyCost p W S R = min p W · R / min S p`.
* **Slack.** `slack = R - loyaltyCost` is what the leader keeps. `slack_private_regime`: when
  `W ≤ S ≤ p` (private goods are the cheaper currency for both sides) it is `R·(1 - W/S)`, and
  strictly decreasing in `W/S` (`slack_strictAnti_ratio`). In general slack is weakly decreasing
  in `W` and weakly increasing in `S` (`slack_anti_W`, `slack_mono_S`) but is **not** a function
  of `W/S` alone (`slack_not_ratio_function`).
-/

namespace Unification.Anthro.Selectorate.Loyalty

open Finset

noncomputable section

/-! ## The inclusion chance `W/S` -/

/-- Number of `W`-member coalitions, drawn from selectors `Fin S`, that contain selector `i`. -/
def inclusionCount (S W : ℕ) (i : Fin S) : ℕ :=
  ((powersetCard W (univ : Finset (Fin S))).filter (fun T => i ∈ T)).card

/-- Coalitions containing `i` correspond to `(W-1)`-subsets of the other `S-1` selectors. -/
theorem inclusionCount_eq {S W : ℕ} (hW : 1 ≤ W) (i : Fin S) :
    inclusionCount S W i = (S - 1).choose (W - 1) := by
  classical
  unfold inclusionCount
  have h : ((powersetCard W (univ : Finset (Fin S))).filter (fun T => i ∈ T)).card =
      (powersetCard (W - 1) (univ.erase i)).card := by
    apply Finset.card_nbij' (fun T => T.erase i) (fun U => insert i U)
    · intro T hT
      simp only [mem_coe, mem_filter, mem_powersetCard] at hT
      simp only [mem_coe, mem_powersetCard]
      refine ⟨erase_subset_erase _ (subset_univ _), ?_⟩
      rw [card_erase_of_mem hT.2, hT.1.2]
    · intro U hU
      simp only [mem_coe, mem_powersetCard] at hU
      simp only [mem_coe, mem_filter, mem_powersetCard]
      have hi : i ∉ U := fun h => by simpa using hU.1 h
      refine ⟨⟨subset_univ _, ?_⟩, mem_insert_self _ _⟩
      rw [card_insert_of_notMem hi, hU.2]
      omega
    · intro T hT
      simp only [mem_coe, mem_filter, mem_powersetCard] at hT
      exact insert_erase hT.2
    · intro U hU
      simp only [mem_coe, mem_powersetCard] at hU
      have hi : i ∉ U := fun h => by simpa using hU.1 h
      exact erase_insert hi
  rw [h, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- **Inclusion chance is `W/S`.** For `1 ≤ W ≤ S`, the share of `W`-member coalitions of
`Fin S` that contain a given selector is `W/S`. -/
theorem inclusion_prob {S W : ℕ} (hW : 1 ≤ W) (hWS : W ≤ S) (i : Fin S) :
    (inclusionCount S W i : ℝ) / (S.choose W : ℝ) = (W : ℝ) / S := by
  rw [inclusionCount_eq hW]
  obtain ⟨n, rfl⟩ : ∃ n, S = n + 1 := ⟨S - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have key : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hc : ((n + 1).choose (k + 1) : ℝ) ≠ 0 := by
    have := Nat.choose_pos (show k + 1 ≤ n + 1 from hWS); positivity
  rw [div_eq_div_iff hc (by positivity)]
  linarith

/-! ## Defection and loyalty -/

/-- Expected value of defecting: with chance `π` the defector is in the challenger's coalition and
gets `x_C + g_C`; otherwise only the public good `g_C`. -/
def defectValue (π xC gC : ℝ) : ℝ := π * (xC + gC) + (1 - π) * gC

/-- With inclusion chance `W/S` the defection value is `(W/S)·x_C + g_C`. -/
theorem defectValue_eq (W S xC gC : ℝ) : defectValue (W / S) xC gC = W / S * xC + gC := by
  unfold defectValue; ring

/-- A member offered `x_I, g_I` stays loyal against a challenger promising `x_C, g_C`. -/
def Loyal (W S xI gI xC gC : ℝ) : Prop := defectValue (W / S) xC gC ≤ xI + gI

/-- **Exact underpayment margin.** Loyal iff `x_C - x_I ≤ (1 - W/S)·x_C + (g_I - g_C)`. -/
theorem loyal_iff_margin (W S xI gI xC gC : ℝ) :
    Loyal W S xI gI xC gC ↔ xC - xI ≤ (1 - W / S) * xC + (gI - gC) := by
  unfold Loyal; rw [defectValue_eq]; constructor <;> intro h <;> linarith

/-- **Largest accepted underpayment.** With equal public goods, a member accepts an underpayment
`u` (private offer `x_C - u`) iff `u ≤ (1 - W/S)·x_C`; so `(1 - W/S)·x_C` is the greatest
accepted underpayment. If `0 < x_C`, a smaller ratio `W/S` gives a strictly larger margin. -/
theorem underpayment_margin (W S xC g : ℝ) :
    IsGreatest {u | Loyal W S (xC - u) g xC g} ((1 - W / S) * xC) ∧
    ∀ {r₁ r₂ : ℝ}, 0 < xC → r₁ < r₂ → (1 - r₂) * xC < (1 - r₁) * xC := by
  refine ⟨⟨?_, fun u hu => ?_⟩, fun hx h => by nlinarith⟩
  · show Loyal W S _ g xC g
    rw [loyal_iff_margin]; linarith
  · have := (loyal_iff_margin W S _ g xC g).1 hu
    linarith

/-- **Loyal while underpaid.** If `0 < W < S` and `0 < x_C`, a member paid `(W/S)·x_C < x_C` (with
equal public goods) stays loyal. -/
theorem loyal_while_underpaid {W S xC g : ℝ} (hW : 0 < W) (hWS : W < S) (hx : 0 < xC) :
    W / S * xC < xC ∧ Loyal W S (W / S * xC) g xC g := by
  have hS : 0 < S := hW.trans hWS
  refine ⟨?_, ?_⟩
  · have : W / S < 1 := (div_lt_one hS).2 hWS
    nlinarith
  · unfold Loyal; rw [defectValue_eq]

/-- **Minimal loyalty payment.** With equal public goods, the least private payment that keeps a
member loyal is the challenger's promise discounted by the inclusion chance, `(W/S)·x_C`. -/
theorem minimal_payment (W S xC g : ℝ) :
    IsLeast {xI | Loyal W S xI g xC g} (W / S * xC) := by
  refine ⟨?_, fun xI h => ?_⟩
  · show Loyal W S _ g xC g
    unfold Loyal; rw [defectValue_eq]
  · have : defectValue (W / S) xC g ≤ xI + g := h
    rw [defectValue_eq] at this
    linarith

/-! ## The challenger's best promise and the incumbent's least cost -/

/-- A challenger with budget `R` can afford `g_C` units of public good at price `p` and private
good `x_C` for each of `W` members. -/
def ChallengerFeasible (p W R gC xC : ℝ) : Prop := 0 ≤ gC ∧ 0 ≤ xC ∧ p * gC + W * xC ≤ R

/-- **Challenger's best promise.** For `p, W > 0`, `W ≤ S` and `R ≥ 0`, the greatest defection
value an affordable promise can offer is `R / min S p`. -/
theorem challenger_best_offer {p W S R : ℝ} (hp : 0 < p) (hW : 0 < W) (hWS : W ≤ S)
    (hR : 0 ≤ R) :
    IsGreatest {v | ∃ gC xC, ChallengerFeasible p W R gC xC ∧ v = W / S * xC + gC}
      (R / min S p) := by
  have hS : 0 < S := hW.trans_le hWS
  have hm : 0 < min S p := lt_min hS hp
  refine ⟨?_, ?_⟩
  · rcases le_total S p with h | h
    · rw [min_eq_left h]
      refine ⟨0, R / W, ⟨le_rfl, by positivity, by field_simp; linarith⟩, ?_⟩
      field_simp; ring
    · rw [min_eq_right h]
      exact ⟨R / p, 0, ⟨by positivity, le_rfl, by field_simp; linarith⟩, by ring⟩
  · rintro v ⟨g, x, ⟨hg, hx, hb⟩, rfl⟩
    have h1 : W / S * x ≤ W * x / min S p := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg hW.le hx) hm (min_le_left _ _)
    have h2 : g ≤ p * g / min S p := by
      rw [le_div_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hg |>.trans_eq (mul_comm _ _)
    have h3 : W * x / min S p + p * g / min S p ≤ R / min S p := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hm.le
    linarith

/-- **Incumbent's least cost.** To give each of `W` members welfare at least `V ≥ 0` (public good
at price `p`, private goods at `W` per unit each), the least spending is `min p W · V`. -/
theorem incumbent_min_cost {p W V : ℝ} (hp : 0 < p) (hW : 0 < W) (hV : 0 ≤ V) :
    IsLeast {c | ∃ gI xI, 0 ≤ gI ∧ 0 ≤ xI ∧ V ≤ gI + xI ∧ c = p * gI + W * xI}
      (min p W * V) := by
  refine ⟨?_, ?_⟩
  · rcases le_total p W with h | h
    · rw [min_eq_left h]; exact ⟨V, 0, hV, le_rfl, by simp, by ring⟩
    · rw [min_eq_right h]; exact ⟨0, V, le_rfl, hV, by simp, by ring⟩
  · rintro c ⟨g, x, hg, hx, hV', rfl⟩
    have h1 : min p W * g ≤ p * g := mul_le_mul_of_nonneg_right (min_le_left _ _) hg
    have h2 : min p W * x ≤ W * x := mul_le_mul_of_nonneg_right (min_le_right _ _) hx
    have h3 : min p W * V ≤ min p W * (g + x) :=
      mul_le_mul_of_nonneg_left hV' (le_min hp.le hW.le)
    linarith

/-- The incumbent's least loyalty cost against a challenger with the same budget `R`. -/
def loyaltyCost (p W S R : ℝ) : ℝ := min p W * (R / min S p)

/-- The leader's kleptocratic slack: revenue left after the least loyalty cost. -/
def slack (p W S R : ℝ) : ℝ := R - loyaltyCost p W S R

/-- **Least cost of loyalty.** With `p, W > 0`, `W ≤ S`, `R ≥ 0`: the least the incumbent must spend
so that each member's welfare is at least every affordable challenger promise's defection value is
`loyaltyCost p W S R`. -/
theorem min_loyalty_cost {p W S R : ℝ} (hp : 0 < p) (hW : 0 < W) (hWS : W ≤ S) (hR : 0 ≤ R) :
    IsLeast {c | ∃ gI xI, 0 ≤ gI ∧ 0 ≤ xI ∧
        (∀ gC xC, ChallengerFeasible p W R gC xC → W / S * xC + gC ≤ gI + xI) ∧
        c = p * gI + W * xI}
      (loyaltyCost p W S R) := by
  have hS : 0 < S := hW.trans_le hWS
  have hm : 0 < min S p := lt_min hS hp
  obtain ⟨hbest, hub⟩ := challenger_best_offer hp hW hWS hR
  obtain ⟨hmin, hlb⟩ := incumbent_min_cost hp hW (div_nonneg hR hm.le)
  have key : ∀ gI xI, (∀ gC xC, ChallengerFeasible p W R gC xC → W / S * xC + gC ≤ gI + xI) ↔
      R / min S p ≤ gI + xI := by
    intro gI xI
    constructor
    · intro h
      obtain ⟨gC, xC, hf, he⟩ := hbest
      rw [he]; exact h gC xC hf
    · intro h gC xC hf
      exact (hub ⟨gC, xC, hf, rfl⟩).trans h
  refine ⟨?_, ?_⟩
  · obtain ⟨gI, xI, hg, hx, hV, hc⟩ := hmin
    exact ⟨gI, xI, hg, hx, (key gI xI).2 hV, hc⟩
  · rintro c ⟨gI, xI, hg, hx, hl, rfl⟩
    exact hlb ⟨gI, xI, hg, hx, (key gI xI).1 hl, rfl⟩

/-- For `0 < p`, `0 < W ≤ S` and `R ≥ 0`, slack is never negative and never exceeds `R`. -/
theorem slack_bounds {p W S R : ℝ} (hp : 0 < p) (hW : 0 < W) (hWS : W ≤ S) (hR : 0 ≤ R) :
    0 ≤ slack p W S R ∧ slack p W S R ≤ R := by
  have hS : 0 < S := hW.trans_le hWS
  have hm : 0 < min S p := lt_min hS hp
  have hle : min p W ≤ min S p := by
    rw [min_comm S p]; exact min_le_min_left p hWS
  unfold slack loyaltyCost
  constructor
  · rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ hm]
    exact (mul_le_mul_of_nonneg_right hle hR).trans_eq (mul_comm _ _)
  · have : 0 ≤ min p W * (R / min S p) := mul_nonneg (le_min hp.le hW.le) (by positivity)
    linarith

/-- **Private-goods regime.** When `W ≤ S ≤ p`, the loyalty cost is `R·(W/S)` and the slack is
`R·(1 - W/S)`. -/
theorem slack_private_regime {p W S R : ℝ} (hWS : W ≤ S) (hSp : S ≤ p) :
    loyaltyCost p W S R = R * (W / S) ∧ slack p W S R = R * (1 - W / S) := by
  have hWp : W ≤ p := hWS.trans hSp
  have hl : loyaltyCost p W S R = R * (W / S) := by
    unfold loyaltyCost
    rw [min_eq_right hWp, min_eq_left hSp]; ring
  exact ⟨hl, by unfold slack; rw [hl]; ring⟩

/-- **Slack falls as `W/S` rises (private-goods regime).** Two leaders with the same revenue
`R > 0` and the same public-good price `p`, each with `W ≤ S ≤ p`: the one with the smaller ratio
`W/S` keeps strictly more. -/
theorem slack_strictAnti_ratio {p R W₁ S₁ W₂ S₂ : ℝ} (hR : 0 < R)
    (h₁ : W₁ ≤ S₁) (hp₁ : S₁ ≤ p) (h₂ : W₂ ≤ S₂) (hp₂ : S₂ ≤ p)
    (hr : W₁ / S₁ < W₂ / S₂) : slack p W₂ S₂ R < slack p W₁ S₁ R := by
  rw [(slack_private_regime h₁ hp₁).2, (slack_private_regime h₂ hp₂).2]
  nlinarith

/-- **Larger coalition, weakly less slack** (any regime): for `0 < W₁ ≤ W₂`, `R ≥ 0`. -/
theorem slack_anti_W {p S R W₁ W₂ : ℝ} (hp : 0 < p) (hS : 0 < S) (hR : 0 ≤ R)
    (h : W₁ ≤ W₂) : slack p W₂ S R ≤ slack p W₁ S R := by
  unfold slack loyaltyCost
  have : min p W₁ ≤ min p W₂ := min_le_min_left p h
  have : 0 ≤ R / min S p := div_nonneg hR (lt_min hS hp).le
  nlinarith

/-- **Larger selectorate, weakly more slack** (any regime): for `0 < S₁ ≤ S₂`, `W > 0`, `R ≥ 0`. -/
theorem slack_mono_S {p W R S₁ S₂ : ℝ} (hp : 0 < p) (hW : 0 < W) (hS₁ : 0 < S₁) (hR : 0 ≤ R)
    (h : S₁ ≤ S₂) : slack p W S₁ R ≤ slack p W S₂ R := by
  unfold slack loyaltyCost
  have hm₁ : 0 < min S₁ p := lt_min hS₁ hp
  have hle : min S₁ p ≤ min S₂ p := min_le_min_right p h
  have : R / min S₂ p ≤ R / min S₁ p := div_le_div_of_nonneg_left hR hm₁ hle
  have : 0 ≤ min p W := le_min hp.le hW.le
  nlinarith

/-- **Slack is not a function of `W/S` alone** once the challenger may promise public goods. With
`p = 10`, `R = 1`: `(W, S) = (1, 2)` and `(10, 20)` share the ratio `1/2`, but slack is `1/2` and
`0`. -/
theorem slack_not_ratio_function :
    (1 : ℝ) / 2 = 10 / 20 ∧ slack 10 1 2 1 = 1 / 2 ∧ slack 10 10 20 1 = 0 := by
  unfold slack loyaltyCost
  norm_num [min_def]

end

end Unification.Anthro.Selectorate.Loyalty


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
