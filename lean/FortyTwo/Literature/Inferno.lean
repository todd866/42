/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.PoliticalEconomy

/-!
# Dante Alighieri, *Inferno* (Cantos III, XXVI, XXXIII): *Contrapasso* as Rule Matched to Sin

**CONJECTURE (`infernoConjecture`):** Reading Dante's *Inferno* — specifically Canto III
(the gate *"All hope abandon ye who enter here"* and the neutral souls chasing a whirling
banner), Canto XXVI (Ulysses' fraudulent tongue locked in a tongue of flame for driving his
crew beyond the Pillars of Hercules), and Canto XXXIII (Count Ugolino frozen in Cocytus
gnawing Archbishop Ruggieri's skull after treacherous betrayal of trust) — through
`FortyTwo.Primitives` and `FortyTwo.PoliticalEconomy`.

## What the Formal Model Proves

1. ***Contrapasso* as an exact structure-matching bijection (`contrapasso_bijective`):**
   The mapping `contrapasso : InfernoSin → InfernoPenalty` is bijective: each structural
   distortion of agency or trust maps uniquely to its mirrored eternal punishment without
   mercy override (*"All hope abandon"*).
2. **Eternal lockout without override (`inferno_no_hope_lockout_negative_welfare`):**
   Fixing override/mercy agency to `a = 0` drives multilevel welfare strictly negative,
   whereas interior grace (`goodOptimum`) achieves strictly positive welfare.
3. **Canto XXVI — Ulysses' boundaryless agency collapses welfare
   (`canto26_ulysses_boundaryless_agency_collapses`):**
   Driving agency to the unconstrained boundary `a = B` (crossing the Pillars of Hercules
   without shared anchor `B - a = 0`) collapses multilevel welfare strictly below zero
   (`unconstrained_agency_collapses_welfare`), symmetrically to `a = 0` at `θ = 1 / 2`.
4. **Canto XXXIII — Treachery destroys cooperative trust
   (`canto33_treachery_collapses_trust_and_mercy`):**
   Under Cocytus betrayal (`reliability = 0`, maximal affront cost `cW`), rational actors
   abandon rule-trust for vendetta (`bestStrategy = .honour`), while a finite sin-tag code
   still cannot exhaust an `UndefinedGood` on a richer soul space.
-/

namespace FortyTwo.Literature.Inferno

noncomputable section

open FortyTwo.Primitives
open FortyTwo.PoliticalEconomy

/-- Epistemic tag: identifying Dante's *Inferno* (Cantos III, XXVI, XXXIII) with the
*contrapasso* and boundary-collapse model is a conjecture. -/
def infernoConjecture : ClaimStatus := .conjecture

/-- Representative sin structures across Cantos III, XXVI, and XXXIII. -/
inductive InfernoSin : Type
  /-- Canto III: refusal to choose either good or evil (the uncommitted neutrals). -/
  | refusalOfChoice
  /-- Canto XXVI: fraudulent counsel and unbounded transgressive agency past the Pillars. -/
  | unboundedFraudulentCounsel
  /-- Canto XXXIII: treacherous betrayal of civic/guest trust (Ruggieri & Ugolino). -/
  | treacherousBetrayal
  deriving DecidableEq, Repr

/-- Corresponding *contrapasso* penalties matched structurally to each sin. -/
inductive InfernoPenalty : Type
  /-- Canto III: chasing a blank whirling banner forever, stung by wasps and hornets. -/
  | endlessBlankBannerChase
  /-- Canto XXVI: encased eternally in a forked tongue of flame. -/
  | tongueOfFlame
  /-- Canto XXXIII: frozen in Cocytus ice gnawing the betrayer's skull. -/
  | frozenCocytusGnawing
  deriving DecidableEq, Repr

/-- *Contrapasso* map matching each sin to its mirrored penalty. -/
def contrapasso : InfernoSin → InfernoPenalty
  | .refusalOfChoice => .endlessBlankBannerChase
  | .unboundedFraudulentCounsel => .tongueOfFlame
  | .treacherousBetrayal => .frozenCocytusGnawing

/-- Inverse decoding recovering the sin from its mirrored *contrapasso* penalty. -/
def contrapassoInv : InfernoPenalty → InfernoSin
  | .endlessBlankBannerChase => .refusalOfChoice
  | .tongueOfFlame => .unboundedFraudulentCounsel
  | .frozenCocytusGnawing => .treacherousBetrayal

/-- ***Contrapasso* is an exact bijection matching penalty to sin.** -/
theorem contrapasso_bijective :
    Function.Bijective contrapasso ∧
      (∀ s : InfernoSin, contrapassoInv (contrapasso s) = s) ∧
      (∀ p : InfernoPenalty, contrapasso (contrapassoInv p) = p) := by
  have hleft : ∀ s : InfernoSin, contrapassoInv (contrapasso s) = s := fun s => by
    cases s <;> rfl
  have hright : ∀ p : InfernoPenalty, contrapasso (contrapassoInv p) = p := fun p => by
    cases p <;> rfl
  refine ⟨⟨fun a b h => by
    have := congrArg contrapassoInv h
    simpa [hleft] using this,
    fun p => ⟨contrapassoInv p, hright p⟩⟩, hleft, hright⟩

/-- **Canto III (*"All hope abandon ye who enter here"*): irrevocable lockout (`a = 0`)
holds welfare strictly negative.** -/
theorem inferno_no_hope_lockout_negative_welfare {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    multilevelWelfare B k θ 0 < 0 ∧
      0 < multilevelWelfare B k θ (goodOptimum B k θ) := by
  refine ⟨?_, ?_⟩
  · rw [total_rule_collapses_welfare]
    have hpos : 0 < k * (θ * B) ^ 2 := mul_pos hk (sq_pos_of_pos (mul_pos hθ0 hB))
    linarith
  · have hdiff := multilevelWelfare_diff_from_optimum (B := B) (k := k) (θ := θ)
      (a := θ * B) (by linarith)
    have hpos : 0 < multilevelWelfare B k θ (θ * B) := by
      unfold multilevelWelfare
      have : θ * B * (B - θ * B) - k * (θ * B - θ * B) ^ 2 = θ * (1 - θ) * B ^ 2 := by ring
      rw [this]
      exact mul_pos (mul_pos hθ0 (sub_pos.mpr hθ1)) (sq_pos_of_pos hB)
    have hnn : 0 ≤ (1 + k) * (θ * B - goodOptimum B k θ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- **Canto XXVI (Ulysses beyond the Pillars of Hercules): unconstrained agency (`a = B`)
collapses multilevel welfare symmetrically to rigid lockout (`a = 0`).** -/
theorem canto26_ulysses_boundaryless_agency_collapses {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ1 : θ < 1) :
    multilevelWelfare B k θ B < 0 ∧
      multilevelWelfare B k (1 / 2) 0 = multilevelWelfare B k (1 / 2) B ∧
      0 < multilevelWelfare B k (1 / 2) (B / 2) := by
  have hneg : multilevelWelfare B k θ B < 0 := by
    rw [unconstrained_agency_collapses_welfare]
    have hpos : 0 < k * ((1 - θ) * B) ^ 2 :=
      mul_pos hk (sq_pos_of_pos (mul_pos (sub_pos.mpr hθ1) hB))
    linarith
  have hsym : multilevelWelfare B k (1 / 2) 0 = multilevelWelfare B k (1 / 2) B := by
    unfold multilevelWelfare; ring
  have hmid : 0 < multilevelWelfare B k (1 / 2) (B / 2) := by
    unfold multilevelWelfare
    have : B / 2 * (B - B / 2) - k * (B / 2 - 1 / 2 * B) ^ 2 = B ^ 2 / 4 := by ring
    rw [this]
    exact div_pos (sq_pos_of_pos hB) (by norm_num)
  exact ⟨hneg, hsym, hmid⟩

/-- **Canto XXXIII (Ugolino and Ruggieri in Cocytus): treachery destroying trust reliability
(`r = 0`) traps actors in vendetta (`.honour`), while a finite 3-category sin table cannot
exhaust a richer moral state space.** -/
theorem canto33_treachery_collapses_trust_and_mercy {Ω Val : Type*} [Fintype Ω]
    (sinTag : Ω → Fin 3) (G : UndefinedGood Ω Val) (hΩ : 3 < Fintype.card Ω)
    {L cW cH sPen D η : ℝ} (hgain : cH < η * (D + cW)) :
    bestStrategy ⟨L, 0, cW, cH, sPen, D, η⟩ = .honour ∧
      ¬ ∃ f : Fin 3 → Val, ∀ ω : Ω, f (sinTag ω) = G.eval ω := by
  refine ⟨?_, low_dim_rule_cannot_determine_good sinTag G hΩ⟩
  unfold bestStrategy
  have hlt : lossHonour ⟨L, 0, cW, cH, sPen, D, η⟩ < lossRule ⟨L, 0, cW, cH, sPen, D, η⟩ := by
    rw [honour_beats_rule_iff]
    simp only [zero_mul, sub_pos]
    exact hgain
  simp [hlt]

end

end FortyTwo.Literature.Inferno
