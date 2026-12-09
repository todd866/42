/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Fisher's sex-ratio principle

Fisher (1930, *The Genetical Theory of Natural Selection*, ch. 6 [verify]) argued that
selection equalises parental expenditure on sons and daughters. The standard formal model is
that of Shaw & Mohler (1953, *The selective significance of the sex ratio*, American
Naturalist 87, 337–342 [verify]), with the ESS concept of Maynard Smith & Price (1973,
*The logic of animal conflict*, Nature 246, 15–18) and Maynard Smith (1982, *Evolution and the
Theory of Games*).

## Model (DEFINITION; our formalisation of the standard model)

Every parent has the same reproductive budget `B > 0`. A son costs `cm > 0` and a daughter
`cf > 0`. A parent's strategy is the share `x ∈ (0, 1)` of its budget spent on sons, so it
raises `x B / cm` sons and `(1 - x) B / cf` daughters. A population of `N > 0` parents all
playing the resident share `x*` produces `M = N x* B / cm` males and `F = N (1 - x*) B / cf`
females, and these produce `T x* > 0` offspring in the next generation. Every one of those
has exactly one mother and one father, so the expected number per male is `T / M` and per
female `T / F` (random mating). A rare mutant's fitness is its expected number of
grandchildren, `sons · T/M + daughters · T/F`, with `M, F` set by the resident (the rare-mutant
approximation, a modelling premise of the standard model).

## Main results

* `grandchildren_eq` (PROVED): the grandchild count equals
  `(T x* / N) · (x / x* + (1 - x)/(1 - x*))` (the Shaw–Mohler form). Costs and budget cancel:
  the invasion fitness depends only on investment shares.
* `neutral_against_equal_investment` (PROVED): against `x* = 1/2` every mutant has exactly the
  resident's fitness, so `1/2` is *not* a strict Nash equilibrium; Maynard Smith's second
  condition is needed.
* `fisher_ess_iff` (PROVED): among interior strategies, `x*` is an ESS iff `x* = 1/2`
  (equal investment). This is the uniqueness claim of Fisher's principle within this model.
* `sons_fraction_at_equal_investment` (PROVED): at equal investment the fraction of sons
  among offspring is `cf / (cm + cf)`; equal numbers only when sons and daughters cost the
  same.

Not modelled: local mate competition (Hamilton 1967), local resource competition, parental
condition (Trivers–Willard 1973), sex-differential mortality during the period of parental
care, and finite-population effects.
-/

namespace Anthro.LifeHistory.SexRatio

noncomputable section

/-- DEFINITION. Parameters of the Fisher–Shaw–Mohler model. -/
structure Params where
  /-- cost of one son -/
  cm : ℝ
  /-- cost of one daughter -/
  cf : ℝ
  /-- reproductive budget per parent -/
  B : ℝ
  /-- number of parents -/
  N : ℝ
  /-- next-generation births as a function of the resident strategy -/
  T : ℝ → ℝ
  cm_pos : 0 < cm
  cf_pos : 0 < cf
  B_pos : 0 < B
  N_pos : 0 < N
  T_pos : ∀ x, 0 < T x

namespace Params

variable (P : Params)

/-- DEFINITION. Sons raised by a parent investing share `x` in sons. -/
def sons (x : ℝ) : ℝ := x * P.B / P.cm

/-- DEFINITION. Daughters raised by a parent investing share `x` in sons. -/
def daughters (x : ℝ) : ℝ := (1 - x) * P.B / P.cf

/-- DEFINITION. Males in a resident population playing `xs`. -/
def males (xs : ℝ) : ℝ := P.N * P.sons xs

/-- DEFINITION. Females in a resident population playing `xs`. -/
def females (xs : ℝ) : ℝ := P.N * P.daughters xs

/-- DEFINITION. Expected grandchildren of a parent playing `x` in a resident population
playing `xs`: each grandchild has one father and one mother, so each male has `T/M` and
each female `T/F` offspring on average. -/
def grandchildren (x xs : ℝ) : ℝ :=
  P.sons x * (P.T xs / P.males xs) + P.daughters x * (P.T xs / P.females xs)

/-- PROVED. Shaw–Mohler form of the invasion fitness. -/
theorem grandchildren_eq {x xs : ℝ} (hxs0 : 0 < xs) (hxs1 : xs < 1) :
    P.grandchildren x xs = P.T xs / P.N * (x / xs + (1 - x) / (1 - xs)) := by
  have h1 : (1 - xs) ≠ 0 := by linarith
  have := P.cm_pos; have := P.cf_pos; have := P.B_pos; have := P.N_pos
  unfold grandchildren males females sons daughters
  field_simp

/-- DEFINITION. Evolutionarily stable strategy (Maynard Smith & Price 1973) for a fitness
`W mutant resident`, among strategies `S`: every other strategy either does strictly worse
against the resident, or does equally well and then strictly worse than the resident does
against the mutant. -/
def IsESS (W : ℝ → ℝ → ℝ) (S : Set ℝ) (xs : ℝ) : Prop :=
  ∀ x ∈ S, x ≠ xs → W x xs < W xs xs ∨ (W x xs = W xs xs ∧ W x x < W xs x)

/-- PROVED. Against equal investment every mutant (any share `x`) is exactly neutral. -/
theorem neutral_against_equal_investment (x : ℝ) :
    P.grandchildren x (1 / 2) = P.grandchildren (1 / 2) (1 / 2) := by
  rw [P.grandchildren_eq (by norm_num) (by norm_num),
    P.grandchildren_eq (by norm_num) (by norm_num)]
  ring

lemma half_beats_mutant_resident {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hx : x ≠ 1 / 2) :
    P.grandchildren x x < P.grandchildren (1 / 2) x := by
  rw [P.grandchildren_eq hx0 hx1, P.grandchildren_eq hx0 hx1]
  have hTN : 0 < P.T x / P.N := div_pos (P.T_pos x) P.N_pos
  apply mul_lt_mul_of_pos_left _ hTN
  have h1x : 0 < 1 - x := by linarith
  have hsq : 0 < (2 * x - 1) ^ 2 := by
    have : 2 * x - 1 ≠ 0 := by
      intro h; apply hx; linarith
    positivity
  rw [div_add_div _ _ hx0.ne' h1x.ne', div_add_div _ _ hx0.ne' h1x.ne',
    div_lt_div_iff_of_pos_right (mul_pos hx0 h1x)]
  nlinarith

/-- PROVED (BRIDGE: Fisher 1930; Shaw & Mohler 1953). Among interior investment shares,
a resident share is evolutionarily stable iff it is equal investment, `x* = 1/2`. -/
theorem fisher_ess_iff {xs : ℝ} (hxs0 : 0 < xs) (hxs1 : xs < 1) :
    IsESS P.grandchildren (Set.Ioo 0 1) xs ↔ xs = 1 / 2 := by
  constructor
  · intro hESS
    by_contra hne
    have hTN : 0 < P.T xs / P.N := div_pos (P.T_pos xs) P.N_pos
    have h1 : 0 < 1 - xs := by linarith
    -- a mutant moving toward the scarcer sex's investment strictly gains
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set x := (xs + 1) / 2
      have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
      have hgain : P.grandchildren xs xs < P.grandchildren x xs := by
        rw [P.grandchildren_eq hxs0 hxs1, P.grandchildren_eq hxs0 hxs1]
        apply mul_lt_mul_of_pos_left _ hTN
        rw [div_add_div _ _ hxs0.ne' h1.ne', div_add_div _ _ hxs0.ne' h1.ne',
          div_lt_div_iff_of_pos_right (mul_pos hxs0 h1)]
        simp only [x]
        nlinarith
      rcases hESS x hx (by simp only [x]; intro h; linarith) with h | ⟨h, -⟩
      · linarith
      · linarith
    · set x := xs / 2
      have hx : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨by simp only [x]; linarith, by simp only [x]; linarith⟩
      have hgain : P.grandchildren xs xs < P.grandchildren x xs := by
        rw [P.grandchildren_eq hxs0 hxs1, P.grandchildren_eq hxs0 hxs1]
        apply mul_lt_mul_of_pos_left _ hTN
        rw [div_add_div _ _ hxs0.ne' h1.ne', div_add_div _ _ hxs0.ne' h1.ne',
          div_lt_div_iff_of_pos_right (mul_pos hxs0 h1)]
        simp only [x]
        nlinarith
      rcases hESS x hx (by simp only [x]; intro h; linarith) with h | ⟨h, -⟩
      · linarith
      · linarith
  · rintro rfl x ⟨hx0, hx1⟩ hx
    exact Or.inr ⟨P.neutral_against_equal_investment x,
      P.half_beats_mutant_resident hx0 hx1 hx⟩

/-- PROVED. At equal investment the fraction of sons among a parent's offspring is
`cf / (cm + cf)`. -/
theorem sons_fraction_at_equal_investment :
    P.sons (1 / 2) / (P.sons (1 / 2) + P.daughters (1 / 2)) = P.cf / (P.cm + P.cf) := by
  have := P.cm_pos; have := P.cf_pos; have := P.B_pos
  unfold sons daughters
  field_simp
  ring

/-- PROVED. At equal investment, sons and daughters are equally numerous iff they cost
the same. -/
theorem equal_numbers_iff_equal_costs :
    P.sons (1 / 2) = P.daughters (1 / 2) ↔ P.cm = P.cf := by
  have := P.cm_pos; have := P.cf_pos; have := P.B_pos
  unfold sons daughters
  constructor
  · intro h
    field_simp at h
    nlinarith
  · intro h
    rw [h]
    ring

end Params

end

end Anthro.LifeHistory.SexRatio
