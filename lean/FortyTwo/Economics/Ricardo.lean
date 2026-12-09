/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Ricardo's comparative advantage: two goods, two countries, linear technology

Workers in country `A` need `a₁` hours to make a unit of good 1 and `a₂` hours for a unit of
good 2, and have `L_A` hours in all; in country `B` the numbers are `b₁`, `b₂`, `L_B`. Country
`A` has the comparative advantage in good 1 when `a₁ / a₂ ≤ b₁ / b₂`, written without division as
`a₁ b₂ ≤ a₂ b₁`. The autarky price of good 1 in units of good 2 is `a₁ / a₂` in `A` and
`b₁ / b₂` in `B`.

## Main results

* `specialisation_weakly_enlarges`: if `a₁ b₂ ≤ a₂ b₁`, every feasible world output is weakly
  exceeded, good by good, by a feasible output in which `A`'s workers make none of good 2 or
  `B`'s workers make none of good 1 (production follows comparative advantage).
* `specialisation_strictly_enlarges`: if `a₁ b₂ < a₂ b₁`, every feasible plan in which `A`'s
  workers make some of good 2 *and* `B`'s workers make some of good 1 is strictly beaten in
  *both* goods by another feasible plan.
* `gains_from_trade`: if `a₁ / a₂ < p < b₁ / b₂`, then at the terms of trade `p`, each country
  specialising in its comparative-advantage good can afford every bundle it could make for
  itself, and strictly more of both goods than any autarky bundle containing some of its import
  good.

## References

* D. Ricardo (1817), *On the Principles of Political Economy and Taxation*, chapter 7.
* The two-country linear model in this form is textbook material, e.g. P. R. Krugman,
  M. Obstfeld and M. J. Melitz, *International Economics: Theory and Policy*, chapter 3
  [verify: chapter number varies by edition].
-/

namespace FortyTwo.Economics.Ricardo

/-- DEFINITION. A production plan `(x₁, x₂)` is feasible for workers with unit labour
requirements `a₁, a₂` and `L` hours. -/
def Feasible (a₁ a₂ L x₁ x₂ : ℝ) : Prop := 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ a₁ * x₁ + a₂ * x₂ ≤ L

/-- BRIDGE (Ricardo 1817, weak form), proved here. If `A` has the comparative advantage in
good 1 (`a₁ b₂ ≤ a₂ b₁`), every feasible world output is weakly exceeded in both goods by a
feasible output in which `A` makes none of good 2 or `B` makes none of good 1. -/
theorem specialisation_weakly_enlarges {a₁ a₂ b₁ b₂ LA LB xA₁ xA₂ xB₁ xB₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) (hca : a₁ * b₂ ≤ a₂ * b₁)
    (hA : Feasible a₁ a₂ LA xA₁ xA₂) (hB : Feasible b₁ b₂ LB xB₁ xB₂) :
    ∃ yA₁ yA₂ yB₁ yB₂, Feasible a₁ a₂ LA yA₁ yA₂ ∧ Feasible b₁ b₂ LB yB₁ yB₂ ∧
      (yA₂ = 0 ∨ yB₁ = 0) ∧ xA₁ + xB₁ ≤ yA₁ + yB₁ ∧ xA₂ + xB₂ ≤ yA₂ + yB₂ := by
  obtain ⟨hA1, hA2, hAL⟩ := hA
  obtain ⟨hB1, hB2, hBL⟩ := hB
  -- move `t a₁ b₂` of good 2 out of `A`'s plan and `t a₂ b₂` of good 1 out of `B`'s plan
  have move : ∀ t, 0 ≤ t → t * (a₁ * b₂) ≤ xA₂ → t * (a₂ * b₂) ≤ xB₁ →
      Feasible a₁ a₂ LA (xA₁ + t * (a₂ * b₂)) (xA₂ - t * (a₁ * b₂)) ∧
      Feasible b₁ b₂ LB (xB₁ - t * (a₂ * b₂)) (xB₂ + t * (a₂ * b₁)) ∧
      xA₁ + xB₁ ≤ (xA₁ + t * (a₂ * b₂)) + (xB₁ - t * (a₂ * b₂)) ∧
      xA₂ + xB₂ ≤ (xA₂ - t * (a₁ * b₂)) + (xB₂ + t * (a₂ * b₁)) := by
    intro t ht h1 h2
    have hab1 : 0 ≤ a₂ * b₁ := le_trans (by positivity) hca
    refine ⟨⟨by positivity, by linarith, ?_⟩, ⟨by linarith, by positivity, ?_⟩, by linarith, ?_⟩
    · have : a₁ * (xA₁ + t * (a₂ * b₂)) + a₂ * (xA₂ - t * (a₁ * b₂)) = a₁ * xA₁ + a₂ * xA₂ := by
        ring
      linarith
    · have : b₁ * (xB₁ - t * (a₂ * b₂)) + b₂ * (xB₂ + t * (a₂ * b₁)) = b₁ * xB₁ + b₂ * xB₂ := by
        ring
      linarith
    · nlinarith
  have hk1 : 0 < a₁ * b₂ := by positivity
  have hk2 : 0 < a₂ * b₂ := by positivity
  rcases le_total (xA₂ / (a₁ * b₂)) (xB₁ / (a₂ * b₂)) with h | h
  · obtain ⟨f1, f2, w1, w2⟩ := move (xA₂ / (a₁ * b₂)) (by positivity)
      (by rw [div_mul_cancel₀ _ hk1.ne']) ((mul_le_mul_of_nonneg_right h hk2.le).trans
        (by rw [div_mul_cancel₀ _ hk2.ne']))
    refine ⟨_, _, _, _, f1, f2, Or.inl ?_, w1, w2⟩
    rw [div_mul_cancel₀ _ hk1.ne', sub_self]
  · obtain ⟨f1, f2, w1, w2⟩ := move (xB₁ / (a₂ * b₂)) (by positivity)
      ((mul_le_mul_of_nonneg_right h hk1.le).trans (by rw [div_mul_cancel₀ _ hk1.ne']))
      (by rw [div_mul_cancel₀ _ hk2.ne'])
    refine ⟨_, _, _, _, f1, f2, Or.inr ?_, w1, w2⟩
    rw [div_mul_cancel₀ _ hk2.ne', sub_self]

/-- BRIDGE (Ricardo 1817, strict form), proved here. If `a₁ b₂ < a₂ b₁`, any feasible plan in
which `A`'s workers make some of good 2 and `B`'s workers make some of good 1 is strictly beaten,
in both goods, by another feasible plan. -/
theorem specialisation_strictly_enlarges {a₁ a₂ b₁ b₂ LA LB xA₁ xA₂ xB₁ xB₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hca : a₁ * b₂ < a₂ * b₁)
    (hA : Feasible a₁ a₂ LA xA₁ xA₂) (hB : Feasible b₁ b₂ LB xB₁ xB₂)
    (hxA : 0 < xA₂) (hxB : 0 < xB₁) :
    ∃ yA₁ yA₂ yB₁ yB₂, Feasible a₁ a₂ LA yA₁ yA₂ ∧ Feasible b₁ b₂ LB yB₁ yB₂ ∧
      xA₁ + xB₁ < yA₁ + yB₁ ∧ xA₂ + xB₂ < yA₂ + yB₂ := by
  obtain ⟨hA1, hA2, hAL⟩ := hA
  obtain ⟨hB1, hB2, hBL⟩ := hB
  -- `m` lies strictly between `a₁ b₂` and `a₂ b₁`
  set m := (a₁ * b₂ + a₂ * b₁) / 2 with hm
  have hm1 : a₁ * b₂ < m := by rw [hm]; linarith
  have hm2 : m < a₂ * b₁ := by rw [hm]; linarith
  have hm0 : 0 < m := lt_trans (by positivity) hm1
  have k1 : 0 < a₁ * b₁ * b₂ := by positivity
  have k2 : 0 < b₂ * m := by positivity
  set t := min (xA₂ / (a₁ * b₁ * b₂)) (xB₁ / (b₂ * m)) with ht
  have ht0 : 0 < t := lt_min (div_pos hxA k1) (div_pos hxB k2)
  have ht1 : t * (a₁ * b₁ * b₂) ≤ xA₂ := (le_div_iff₀ k1).1 (min_le_left _ _)
  have ht2 : t * (b₂ * m) ≤ xB₁ := (le_div_iff₀ k2).1 (min_le_right _ _)
  refine ⟨xA₁ + t * (a₂ * b₁ * b₂), xA₂ - t * (a₁ * b₁ * b₂), xB₁ - t * (b₂ * m),
    xB₂ + t * (b₁ * m), ⟨by positivity, by linarith, ?_⟩, ⟨by linarith, by positivity, ?_⟩, ?_, ?_⟩
  · have : a₁ * (xA₁ + t * (a₂ * b₁ * b₂)) + a₂ * (xA₂ - t * (a₁ * b₁ * b₂)) =
        a₁ * xA₁ + a₂ * xA₂ := by ring
    linarith
  · have : b₁ * (xB₁ - t * (b₂ * m)) + b₂ * (xB₂ + t * (b₁ * m)) = b₁ * xB₁ + b₂ * xB₂ := by ring
    linarith
  · have : 0 < t * b₂ * (a₂ * b₁ - m) := mul_pos (mul_pos ht0 hb₂) (by linarith)
    nlinarith
  · have : 0 < t * b₁ * (m - a₁ * b₂) := mul_pos (mul_pos ht0 hb₁) (by linarith)
    nlinarith

/-! ### Gains from trade -/

/-- PROVED (helper). At a price `p` of good 1 (in units of good 2) above the autarky ratio
`a₁/a₂`, the value of any feasible plan is at most the value `p L / a₁` of specialising in
good 1, strictly less if the plan contains some of good 2. -/
lemma value_le_specialised {a₁ a₂ L p x₁ x₂ : ℝ} (ha₁ : 0 < a₁) (hp : 0 < p)
    (hpa : a₁ < p * a₂) (hx : Feasible a₁ a₂ L x₁ x₂) :
    p * x₁ + x₂ ≤ p * L / a₁ ∧ (0 < x₂ → p * x₁ + x₂ < p * L / a₁) := by
  obtain ⟨h1, h2, hL⟩ := hx
  have hpL := mul_le_mul_of_nonneg_left hL hp.le
  constructor
  · rw [le_div_iff₀ ha₁]
    nlinarith [mul_le_mul_of_nonneg_right hpa.le h2]
  · intro h2'
    rw [lt_div_iff₀ ha₁]
    nlinarith [mul_lt_mul_of_pos_right hpa h2']

/-- PROVED (helper). One country's gains from trade: if `a₁/a₂ < p`, a country of workers who
make only good 1 (`L / a₁` units) and trade at price `p` can afford every bundle they could make
for themselves, and for any such bundle with some of good 2, an affordable bundle with strictly
more of both goods. -/
lemma exporter_gains {a₁ a₂ L p : ℝ} (ha₁ : 0 < a₁) (hp : 0 < p) (hpa : a₁ < p * a₂) :
    (∀ c₁ c₂, Feasible a₁ a₂ L c₁ c₂ → p * c₁ + c₂ ≤ p * (L / a₁)) ∧
    (∀ c₁ c₂, Feasible a₁ a₂ L c₁ c₂ → 0 < c₂ →
      ∃ d₁ d₂, c₁ < d₁ ∧ c₂ < d₂ ∧ p * d₁ + d₂ ≤ p * (L / a₁)) := by
  have e : p * (L / a₁) = p * L / a₁ := by ring
  refine ⟨fun c₁ c₂ hc => e ▸ (value_le_specialised ha₁ hp hpa hc).1, fun c₁ c₂ hc h2 => ?_⟩
  have hlt := (value_le_specialised ha₁ hp hpa hc).2 h2
  set s := p * L / a₁ - (p * c₁ + c₂) with hs
  have s0 : 0 < s := by rw [hs]; linarith
  have hsp : 0 < s / (2 * p) := div_pos s0 (by positivity)
  refine ⟨c₁ + s / (2 * p), c₂ + s / 2, by linarith, by linarith, ?_⟩
  have : p * (c₁ + s / (2 * p)) = p * c₁ + s / 2 := by field_simp
  rw [e]; linarith

/-- BRIDGE (gains from trade in the Ricardian model), proved here. If the terms of trade `p`
(price of good 1 in units of good 2) lie strictly between the autarky price ratios,
`a₁/a₂ < p < b₁/b₂`, then: `A`'s workers, making only good 1 and trading at `p`, can afford every
bundle they could make for themselves, and strictly more of both goods than any autarky bundle
containing some of good 2; `B`'s workers, making only good 2, can likewise afford every autarky
bundle and strictly more of both goods than any autarky bundle containing some of good 1. -/
theorem gains_from_trade {a₁ a₂ b₁ b₂ LA LB p : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hb₂ : 0 < b₂) (hp : 0 < p) (hpa : a₁ / a₂ < p) (hpb : p < b₁ / b₂) :
    ((∀ c₁ c₂, Feasible a₁ a₂ LA c₁ c₂ → p * c₁ + c₂ ≤ p * (LA / a₁)) ∧
      (∀ c₁ c₂, Feasible a₁ a₂ LA c₁ c₂ → 0 < c₂ →
        ∃ d₁ d₂, c₁ < d₁ ∧ c₂ < d₂ ∧ p * d₁ + d₂ ≤ p * (LA / a₁))) ∧
    ((∀ c₁ c₂, Feasible b₁ b₂ LB c₁ c₂ → p * c₁ + c₂ ≤ LB / b₂) ∧
      (∀ c₁ c₂, Feasible b₁ b₂ LB c₁ c₂ → 0 < c₁ →
        ∃ d₁ d₂, c₁ < d₁ ∧ c₂ < d₂ ∧ p * d₁ + d₂ ≤ LB / b₂)) := by
  rw [div_lt_iff₀ ha₂] at hpa
  rw [lt_div_iff₀ hb₂] at hpb
  refine ⟨exporter_gains ha₁ hp hpa, ?_⟩
  -- `B` exports good 2 at price `1/p` (good 2 in units of good 1); swap the goods
  have hq : 0 < 1 / p := by positivity
  have hqb : b₂ < 1 / p * b₁ := by rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hp]; linarith
  obtain ⟨g1, g2⟩ := exporter_gains (L := LB) hb₂ hq hqb
  have conv : ∀ c₁ c₂ : ℝ, 1 / p * c₂ + c₁ ≤ 1 / p * (LB / b₂) → p * c₁ + c₂ ≤ LB / b₂ := by
    intro c₁ c₂ h
    have := mul_le_mul_of_nonneg_left h hp.le
    have e1 : p * (1 / p * c₂ + c₁) = c₂ + p * c₁ := by field_simp
    have e2 : p * (1 / p * (LB / b₂)) = LB / b₂ := by field_simp
    linarith
  have swapF : ∀ c₁ c₂, Feasible b₁ b₂ LB c₁ c₂ → Feasible b₂ b₁ LB c₂ c₁ := by
    rintro c₁ c₂ ⟨h1, h2, h3⟩; exact ⟨h2, h1, by linarith⟩
  refine ⟨fun c₁ c₂ hc => conv _ _ (g1 c₂ c₁ (swapF _ _ hc)), fun c₁ c₂ hc h1 => ?_⟩
  obtain ⟨d₂, d₁, h2, h1', hd⟩ := g2 c₂ c₁ (swapF _ _ hc) h1
  exact ⟨d₁, d₂, h1', h2, conv _ _ hd⟩

end FortyTwo.Economics.Ricardo
