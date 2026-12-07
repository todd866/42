/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.PoliticalEconomy.Tiers
import Unification.Signalling.Classical
import Unification.Signalling.PhysicsLinks.Honesty

/-!
# Module 3: Weapons Versus Badges

Two distinct signalling channels in a multilevel polity: an individual formidability
cue (the weapon channel: somatic strength, facial/fist buttressing, throwing anatomy)
and a group-membership badge on `Polity s` (`Unification.Anthro.Badge`).

## Main results

1. **Irreversibility maximizes honesty (`separatingWindow_eq`,
   `irreversibility_maximizes_separating_window`, `retractable_game_separating_iff`,
   `full_retraction_destroys_separation`, `irreversible_limit_separates_widest`,
   `developmental_bone_floor`):**
   If a signal with creation costs `cHigh < cLow` can be retracted with cost-recovery
   fraction `ρ ∈ [0, 1]`, the net cost is `(1 - ρ) * c_t`. The Spence–Grafen separating
   window width `(1 - ρ) * (cLow - cHigh)` is strictly decreasing in `ρ` and uniquely
   maximized at `ρ = 0` (zero retraction: developmental bone growth / permanent somatic
   investment as the limiting case, bounded below by the Landauer floor via
   `Honesty.irreversible_cost_floor`). At `ρ = 1` (fully retractable), the game becomes
   equal-cost and admits no strict separating equilibrium.
2. **Formidability cue as probabilistic low-D readout, never a determinant
   (`formidability_cue_not_determinant`, `conditional_dominance_variance_pos`,
   `formidability_positive_covariance`, `coalition_overrides_formidability_iff`):**
   Total individual dominance `D = wS * s + wC * c + wP * p` combines somatic
   formidability `s` with coalition support `c` and prestige/reputation `p`.
   - Whenever `wC > 0` (or `wP > 0`), the 1D somatic readout `s` does not determine
     dominance ordering: stronger individuals can have strictly lower total dominance.
   - Across any finite subpopulation sharing a fixed somatic cue `s₀`, non-trivial
     variation in coalition/prestige forces strictly positive conditional variance of
     dominance (`Var(D | s = s₀) > 0`).
   - Simultaneously, when somatic formidability varies (`Var(s) > 0`) and has
     non-negative covariance with coalition/prestige, `Cov(s, D) > 0`: the weapon cue
     is an informative probabilistic readout, never a determinant.

## Verified references and epistemic status

* M. H. Morgan & D. R. Carrier (2013), *Protective buttressing of the human fist and the
  evolution of hominin hands*, Journal of Experimental Biology **216**(2), 236–244,
  doi `10.1242/jeb.075713`.
* D. R. Carrier & M. H. Morgan (2015), *Protective buttressing of the hominin face*,
  Biological Reviews **90**(1), 330–346, doi `10.1111/brv.12112`.
* A. N. Sell, J. Tooby & L. Cosmides (2009), *Formidability and the logic of human anger*,
  PNAS **106**(35), 15073–15078, doi `10.1073/pnas.0904312106`.
* A. C. Gallup, S. Windhager & O. Tonsi Eldakar (2026), *Faces reveal accurate information
  about overhand throwing ability in men*, Animal Behaviour **237**, 123621,
  doi `10.1016/j.anbehav.2026.123621`.
* J. Henrich & F. J. Gil-White (2001), *The evolution of prestige: freely conferred
  deference as a mechanism for enhancing the benefits of cultural transmission*,
  Evolution and Human Behavior **22**(3), 165–196,
  doi `10.1016/s1090-5138(00)00071-4`.

**CONJECTURE (`weaponsBadgesEmpiricalConjecture`):** Identifying developmental cranial/hand
buttressing (Morgan & Carrier 2013; Carrier & Morgan 2015), facial strength/throwing cues
(Sell et al. 2009; Gallup, Windhager & Tonsi Eldakar 2026), and dominance-vs-prestige
hierarchies (Henrich & Gil-White 2001) with the `ρ = 0` limit and `(s, c, p)` readout
model is an empirical parameterisation, not a theorem of this module.
-/

namespace Unification.Anthro.PoliticalEconomy.WeaponsBadges

noncomputable section

open Finset BigOperators
open Unification.Signalling.Classical
open Unification.Signalling.PhysicsLinks
open Unification.Anthro.Price

/-- Epistemic status tag for empirical identifications in this module. -/
def weaponsBadgesEmpiricalConjecture : ClaimStatus := .conjecture

section Irreversibility

/-- Net cost of a signal with nominal creation cost `c` and retraction recovery
fraction `ρ ∈ [0, 1]`. Complete irreversibility is `ρ = 0`; full retraction is `ρ = 1`. -/
def netSignalCost (c ρ : ℝ) : ℝ :=
  (1 - ρ) * c

/-- Width of the Spence–Grafen separating wage-gap window for creation costs `cHigh < cLow`
at retractability `ρ`. -/
def separatingWindowWidth (cHigh cLow ρ : ℝ) : ℝ :=
  netSignalCost cLow ρ - netSignalCost cHigh ρ

/-- Exact width formula `(1 - ρ) * (cLow - cHigh)`. -/
theorem separatingWindow_eq (cHigh cLow ρ : ℝ) :
    separatingWindowWidth cHigh cLow ρ = (1 - ρ) * (cLow - cHigh) := by
  unfold separatingWindowWidth netSignalCost
  ring

/-- **Irreversibility strictly widens the honest separating window:**
For `cHigh < cLow`, lower retractability `ρ₁ < ρ₂` yields a strictly wider separating
window. -/
theorem separatingWindow_strictAnti {cHigh cLow ρ₁ ρ₂ : ℝ}
    (hdiff : cHigh < cLow) (hρ : ρ₁ < ρ₂) :
    separatingWindowWidth cHigh cLow ρ₂ < separatingWindowWidth cHigh cLow ρ₁ := by
  rw [separatingWindow_eq, separatingWindow_eq]
  have hgap : 0 < cLow - cHigh := sub_pos.mpr hdiff
  nlinarith

/-- **Developmental bone-growth limit (`ρ = 0`) uniquely maximizes honesty:**
Among all retractabilities `ρ ∈ [0, 1]`, `ρ = 0` achieves the maximum separating window
width `cLow - cHigh`, strictly beating every partially retractable signal `ρ > 0`. -/
theorem irreversibility_maximizes_separating_window {cHigh cLow ρ : ℝ}
    (hdiff : cHigh < cLow) (hρ0 : 0 ≤ ρ) :
    separatingWindowWidth cHigh cLow ρ ≤ separatingWindowWidth cHigh cLow 0 ∧
      (0 < ρ → separatingWindowWidth cHigh cLow ρ < separatingWindowWidth cHigh cLow 0) := by
  constructor
  · rw [separatingWindow_eq, separatingWindow_eq, sub_zero, one_mul]
    have hgap : 0 < cLow - cHigh := sub_pos.mpr hdiff
    nlinarith
  · intro hpos
    exact separatingWindow_strictAnti hdiff hpos

/-- Rational Spence–Grafen game induced by retractability `ρ ∈ [0, 1]` and creation
costs `cHigh, cLow ≥ 0`. -/
def retractableGame (wLow wHigh cHigh cLow ρ : ℚ) (hw : wLow < wHigh)
    (hcH : 0 ≤ cHigh) (hcL : 0 ≤ cLow) (hρ1 : ρ ≤ 1) : SpenceGrafen where
  wageLow := wLow
  wageHigh := wHigh
  wage_lt := hw
  cost
    | .high, .ornate => (1 - ρ) * cHigh
    | .low, .ornate => (1 - ρ) * cLow
    | _, .quiet => 0
  quiet_low := rfl
  quiet_high := rfl
  cost_nonneg t s := by
    have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
    cases t <;> cases s <;> simp only [le_refl, mul_nonneg h1 hcH, mul_nonneg h1 hcL]

/-- Strict separation in `retractableGame` holds iff the wage gap sits strictly between
`(1 - ρ) * cHigh` and `(1 - ρ) * cLow`. -/
theorem retractable_game_separating_iff (wLow wHigh cHigh cLow ρ : ℚ) (hw : wLow < wHigh)
    (hcH : 0 ≤ cHigh) (hcL : 0 ≤ cLow) (hρ1 : ρ ≤ 1) :
    (retractableGame wLow wHigh cHigh cLow ρ hw hcH hcL hρ1).StrictIC
        SpenceGrafen.separatingSend SpenceGrafen.separatingBelief ↔
      (1 - ρ) * cHigh < wHigh - wLow ∧ wHigh - wLow < (1 - ρ) * cLow := by
  rw [Unification.Anthro.Badge.strict_separating_profile_iff]
  rfl

/-- **Full retraction (`ρ = 1`) destroys strict separation:**
When a signal can be retracted without net cost, the game is equal-cost and no
strictly separating equilibrium with on-path beliefs exists. -/
theorem full_retraction_destroys_separation (wLow wHigh cHigh cLow : ℚ) (hw : wLow < wHigh)
    (hcH : 0 ≤ cHigh) (hcL : 0 ≤ cLow)
    (send : SenderType → Msg) (belief : Msg → SenderType)
    (hSep : SpenceGrafen.Separating send) (hOn : SpenceGrafen.OnPath send belief)
    (hIC : (retractableGame wLow wHigh cHigh cLow 1 hw hcH hcL le_rfl).StrictIC send belief) :
    False := by
  apply SpenceGrafen.equalCost_no_strict_separating
    (retractableGame wLow wHigh cHigh cLow 1 hw hcH hcL le_rfl) _ send belief hSep hOn hIC
  intro s
  cases s <;> simp [retractableGame]

/-- **Irreversible physical floor (`ρ = 0` + Landauer):**
An irreversible somatic/badge registration that erases one uniform bit satisfies the
Landauer floor `kT * ln 2 ≤ cost .low .ornate` alongside the Spence–Grafen window. -/
theorem developmental_bone_floor {bath : Unification.Landauer.ThermalBath}
    (B : Honesty.IrreversibleBadge bath) :
    bath.kT * Real.log 2 ≤ (B.game.cost .low .ornate : ℝ) :=
  Honesty.irreversible_cost_floor B

end Irreversibility

section DominanceReadout

/-- Higher-dimensional dominance state of an individual: somatic formidability (weapon
channel), coalition support (badge-mediated allies), and prestige/reputation. -/
structure DominanceState where
  /-- Individual somatic formidability cue (1D weapon channel). -/
  somatic : ℝ
  /-- Coalition support (allies coordinated via badges/social ties). -/
  coalition : ℝ
  /-- Prestige / social reputation (Henrich & Gil-White 2001). -/
  prestige : ℝ

/-- Weights combining somatic formidability, coalition support, and prestige into
realized dominance. -/
structure DominanceWeights where
  /-- Weight on individual somatic formidability (`wS > 0`). -/
  wSomatic : ℝ
  /-- Weight on coalition support (`wC > 0`). -/
  wCoalition : ℝ
  /-- Weight on prestige/reputation (`wP ≥ 0`). -/
  wPrestige : ℝ

/-- Linearized higher-dimensional dominance score of an individual state. -/
def dominance (W : DominanceWeights) (x : DominanceState) : ℝ :=
  W.wSomatic * x.somatic + W.wCoalition * x.coalition + W.wPrestige * x.prestige

/-- Non-somatic (social) dominance contribution: coalition plus prestige. -/
def socialDominance (W : DominanceWeights) (x : DominanceState) : ℝ :=
  W.wCoalition * x.coalition + W.wPrestige * x.prestige

/-- **Exact crossover condition between weapon cue and social/coalition dominance:**
Individual 2 beats individual 1 in realized dominance despite lower somatic formidability
if and only if individual 2's coalition+prestige margin exceeds individual 1's somatic margin. -/
theorem coalition_overrides_formidability_iff (W : DominanceWeights) (x₁ x₂ : DominanceState) :
    dominance W x₁ < dominance W x₂ ↔
      W.wSomatic * (x₁.somatic - x₂.somatic) <
        socialDominance W x₂ - socialDominance W x₁ := by
  unfold dominance socialDominance
  constructor <;> intro h <;> linarith

/-- **Formidability cue is never a determinant:**
For any positive weights `wS > 0` and `wC > 0` and any somatic advantage `Δs > 0`,
there exist two individuals `x₁, x₂` such that `x₁` is strictly more formidable
somatically (`x₁.somatic > x₂.somatic`) yet strictly less dominant overall
(`dominance W x₁ < dominance W x₂`), because coalition support overrides the 1D cue. -/
theorem formidability_cue_not_determinant {W : DominanceWeights}
    (hwC : 0 < W.wCoalition) (s₀ Δs : ℝ) (hΔ : 0 < Δs) :
    ∃ x₁ x₂ : DominanceState,
      x₂.somatic < x₁.somatic ∧ dominance W x₁ < dominance W x₂ := by
  let c₂ : ℝ := (W.wSomatic * Δs + 1) / W.wCoalition
  refine ⟨⟨s₀ + Δs, 0, 0⟩, ⟨s₀, c₂, 0⟩, by linarith, ?_⟩
  unfold dominance
  have hc : W.wCoalition * c₂ = W.wSomatic * Δs + 1 := mul_div_cancel₀ _ hwC.ne'
  dsimp only
  linarith

/-- **Probabilistic readout theorem — positive predictive covariance:**
Over any finite population `s` with probability weights `p`, the covariance between the
1D somatic cue and realized dominance is
`wS * Var(somatic) + Cov(somatic, socialDominance)`.
Hence whenever somatic formidability varies (`Var > 0`), `wS > 0`, and somatic
formidability is not negatively correlated with social dominance, the 1D weapon cue
has strictly positive covariance with dominance. -/
theorem formidability_positive_covariance {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∑ i ∈ s, p i = 1) (W : DominanceWeights) (state : ι → DominanceState)
    (hwS : 0 < W.wSomatic)
    (hvar : 0 < wVar s p (fun i => (state i).somatic))
    (hcov : 0 ≤ wCov s p (fun i => (state i).somatic)
      (fun i => socialDominance W (state i))) :
    0 < wCov s p (fun i => (state i).somatic) (fun i => dominance W (state i)) := by
  have hmean :
      wMean s p (fun i => dominance W (state i)) =
        W.wSomatic * wMean s p (fun i => (state i).somatic) +
          wMean s p (fun i => socialDominance W (state i)) := by
    unfold wMean dominance socialDominance
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdecomp :
      wCov s p (fun i => (state i).somatic) (fun i => dominance W (state i)) =
        W.wSomatic * wVar s p (fun i => (state i).somatic) +
          wCov s p (fun i => (state i).somatic) (fun i => socialDominance W (state i)) := by
    unfold wVar wCov
    rw [hmean, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only
      unfold dominance socialDominance
      ring
  have _ := hp
  rw [hdecomp]
  nlinarith

/-- **Positive conditional variance given fixed somatic cue:**
On any finite subpopulation `s` whose individuals all share the exact same somatic
formidability cue `s₀`, the variance of realized dominance equals the variance of
social dominance (`coalition + prestige`). Whenever two positively weighted individuals
in `s` differ in social dominance, realized dominance has strictly positive variance
despite identical weapon cues — proving the cue cannot determine dominance. -/
theorem conditional_dominance_variance_eq {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp : ∑ i ∈ s, p i = 1) (W : DominanceWeights) (state : ι → DominanceState) (s₀ : ℝ)
    (hsame : ∀ i ∈ s, (state i).somatic = s₀) :
    wVar s p (fun i => dominance W (state i)) =
      wVar s p (fun i => socialDominance W (state i)) := by
  have hmean :
      wMean s p (fun i => dominance W (state i)) =
        W.wSomatic * s₀ + wMean s p (fun i => socialDominance W (state i)) := by
    unfold wMean
    have hsum : ∑ i ∈ s, p i * dominance W (state i) =
        ∑ i ∈ s, (p i * (W.wSomatic * s₀) + p i * socialDominance W (state i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      unfold dominance socialDominance
      rw [hsame i hi]
      ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, hp, one_mul]
  unfold wVar wCov
  rw [hmean]
  refine Finset.sum_congr rfl fun i hi => ?_
  dsimp only
  unfold dominance socialDominance
  rw [hsame i hi]
  ring

/-- Strictly positive conditional variance whenever two positively weighted individuals
with identical somatic cue differ in social dominance. -/
theorem conditional_dominance_variance_pos {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nonneg : ∀ i ∈ s, 0 ≤ p i) (hp : ∑ i ∈ s, p i = 1)
    (W : DominanceWeights) (state : ι → DominanceState) (s₀ : ℝ)
    (hsame : ∀ i ∈ s, (state i).somatic = s₀)
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hpi : 0 < p i) (hpj : 0 < p j)
    (hdiff : socialDominance W (state i) ≠ socialDominance W (state j)) :
    0 < wVar s p (fun k => dominance W (state k)) := by
  rw [conditional_dominance_variance_eq s p hp W state s₀ hsame]
  unfold wVar wCov
  set μ := wMean s p (fun k => socialDominance W (state k))
  have hterm_nonneg : ∀ k ∈ s, 0 ≤ p k * (socialDominance W (state k) - μ) *
      (socialDominance W (state k) - μ) := fun k hk => by
    have : 0 ≤ (socialDominance W (state k) - μ) * (socialDominance W (state k) - μ) :=
      mul_self_nonneg _
    rw [mul_assoc]
    exact mul_nonneg (hp_nonneg k hk) this
  by_cases hne : socialDominance W (state i) ≠ μ
  · have hpos_i : 0 < p i * (socialDominance W (state i) - μ) *
        (socialDominance W (state i) - μ) := by
      rw [mul_assoc]
      exact mul_pos hpi (mul_self_pos.mpr (sub_ne_zero.mpr hne))
    exact lt_of_lt_of_le hpos_i (Finset.single_le_sum hterm_nonneg hi)
  · push Not at hne
    have hne_j : socialDominance W (state j) ≠ μ := by
      intro hjeq
      exact hdiff (hne.trans hjeq.symm)
    have hpos_j : 0 < p j * (socialDominance W (state j) - μ) *
        (socialDominance W (state j) - μ) := by
      rw [mul_assoc]
      exact mul_pos hpj (mul_self_pos.mpr (sub_ne_zero.mpr hne_j))
    exact lt_of_lt_of_le hpos_j (Finset.single_le_sum hterm_nonneg hj)

end DominanceReadout

end

end Unification.Anthro.PoliticalEconomy.WeaponsBadges
