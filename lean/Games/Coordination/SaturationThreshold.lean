/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Economics.Hardening.Complementarity
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Signalling.Games.Coordination
import Unification.Saturation

/-!
# Saturation of the gain from one more coordinator

Persons choose whether to coordinate. The payoff from coordinating is the part of
participation that still fits in a channel of capacity `C`: `N - forcedLoad C N`,
where `forcedLoad` is the overflow forced by `Unification.Saturation`. Below capacity
one more coordinator raises that payoff one-for-one. At and above capacity the
marginal payoff is zero, and the payoff is not differentiable at `C`.

The hardening game's tipping fraction is that capacity. A person hardens exactly when
the fraction of others who harden has reached saturation. Under the hypothesis that
the tipping cut and the saturation cut agree on every participation level, the tipping
fraction equals the capacity.

## Spine

* Imports `Unification.Saturation` from `whole` and uses `forcedLoad_eq_zero_of_le`,
  `forcedLoad_eq_sub_of_ge`, `forcedLoad_slope_above`, `forcedLoad_hasDerivAt_lt`,
  `forcedLoad_hasDerivAt_gt`, and `forcedLoad_not_differentiableAt` by name.
* Uses `Signalling.Games.Coordination` (`u`, `pureNE_iff`) for the matched payoff.
  A matched profile stays a pure equilibrium when the diagonal payoff is this
  saturated payoff and is positive.
* Uses `FortyTwo.Economics.Hardening.Complementarity.HardeningGame` (`tippingFraction`,
  `otherHardenFrac`, `personPayoff`, `specie_bestResponse_iff`). No second copy of
  the tipping fraction.

## What this does not say

Author's reading (THESIS, not proved): nothing here says that a real society tips
when a saturating code of who coordinates is full. The theorems are about the
payoff and the best response in the game.

## References

* M. Granovetter, *Threshold models of collective behavior*, American Journal of
  Sociology 83 (1978), 1420–1443. [verify]
* R. Cooper and A. John, *Coordinating coordination failures in Keynesian models*,
  Quarterly Journal of Economics 103 (1988), 441–463 (strategic complementarity). [verify]
* T. C. Schelling, *The Strategy of Conflict*, Harvard University Press (1960),
  for the pure coordination game reused from `Signalling.Games.Coordination`.
-/

namespace Games.Coordination.SaturationThreshold

noncomputable section

open Set
open Unification.Saturation
open FortyTwo.Economics.Hardening.Complementarity

/-! ### 1. Payoff that saturates at capacity -/

/-- DEFINITION. Payoff from coordination when `N` persons coordinate and the channel
has capacity `C`: participation minus the overflow `forcedLoad C N`. -/
def saturatedCoordPayoff (C N : ℝ) : ℝ := N - forcedLoad C N

/-- DEFINITION. Participation `N` has saturated capacity `C` when the coordination
payoff equals the capacity. -/
def AtSaturation (C N : ℝ) : Prop := saturatedCoordPayoff C N = C

/-- DEFINITION. Marginal payoff of moving participation from `N₁` to `N₂`. -/
def marginalPayoff (C N₁ N₂ : ℝ) : ℝ :=
  (saturatedCoordPayoff C N₂ - saturatedCoordPayoff C N₁) / (N₂ - N₁)

/-- DEFINITION. `p` is a saturation point of the coordination payoff at capacity `C`
when the payoff has slope `1` below `p` and slope `0` above `p`. -/
def IsSaturationPoint (C p : ℝ) : Prop :=
  (∀ N, N < p → HasDerivAt (saturatedCoordPayoff C) 1 N) ∧
    (∀ N, p < N → HasDerivAt (saturatedCoordPayoff C) 0 N)

/-- PROVED (from `forcedLoad_eq_zero_of_le`). At or below capacity the coordination
payoff equals participation. -/
theorem saturatedCoordPayoff_below {C N : ℝ} (h : N ≤ C) :
    saturatedCoordPayoff C N = N := by
  unfold saturatedCoordPayoff
  rw [forcedLoad_eq_zero_of_le h]
  ring

/-- PROVED (from `forcedLoad_eq_sub_of_ge`). At or above capacity the coordination
payoff equals the capacity. -/
theorem saturatedCoordPayoff_above {C N : ℝ} (h : C ≤ N) :
    saturatedCoordPayoff C N = C := by
  unfold saturatedCoordPayoff
  rw [forcedLoad_eq_sub_of_ge h]
  ring

/-- PROVED. Saturation is participation at or above capacity. -/
theorem atSaturation_iff {C N : ℝ} : AtSaturation C N ↔ C ≤ N := by
  constructor
  · intro h
    by_contra hlt
    have hpay : saturatedCoordPayoff C N = N := saturatedCoordPayoff_below (le_of_not_ge hlt)
    exact hlt (le_of_eq (h.symm.trans hpay))
  · intro h
    unfold AtSaturation
    exact saturatedCoordPayoff_above h

/-- PROVED (from `forcedLoad_hasDerivAt_lt`). Below capacity the coordination payoff
has derivative `1`. -/
theorem saturatedCoordPayoff_hasDerivAt_lt {C N : ℝ} (h : N < C) :
    HasDerivAt (saturatedCoordPayoff C) 1 N := by
  have hsub := (hasDerivAt_id N).sub (forcedLoad_hasDerivAt_lt h)
  simp only [sub_zero] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards with x
  simp [saturatedCoordPayoff, Pi.sub_apply, id]

/-- PROVED (from `forcedLoad_hasDerivAt_gt`). Above capacity the coordination payoff
has derivative `0`. -/
theorem saturatedCoordPayoff_hasDerivAt_gt {C N : ℝ} (h : C < N) :
    HasDerivAt (saturatedCoordPayoff C) 0 N := by
  have hsub := (hasDerivAt_id N).sub (forcedLoad_hasDerivAt_gt h)
  simp only [sub_self] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards with x
  simp [saturatedCoordPayoff, Pi.sub_apply, id]

/-- PROVED (from `forcedLoad_not_differentiableAt`). The coordination payoff is not
differentiable at capacity. -/
theorem saturatedCoordPayoff_not_differentiableAt (C : ℝ) :
    ¬ DifferentiableAt ℝ (saturatedCoordPayoff C) C := by
  intro hdiff
  have hid : DifferentiableAt ℝ (fun x : ℝ => x) C := differentiableAt_id
  have hsub : DifferentiableAt ℝ (fun x => x - saturatedCoordPayoff C x) C := hid.sub hdiff
  have heq : (fun x : ℝ => x - saturatedCoordPayoff C x) = forcedLoad C := by
    funext x
    unfold saturatedCoordPayoff
    ring
  rw [heq] at hsub
  exact forcedLoad_not_differentiableAt C hsub

/-! ### 2. The kink an extra coordinator makes -/

/-- PROVED (from `forcedLoad_slope_above`). At or above capacity the coordination
payoff does not change with participation. -/
theorem marginal_zero_above {C N₁ N₂ : ℝ} (h₁ : C ≤ N₁) (h₂ : C ≤ N₂) :
    saturatedCoordPayoff C N₂ - saturatedCoordPayoff C N₁ = 0 := by
  unfold saturatedCoordPayoff
  have hslope : forcedLoad C N₂ - forcedLoad C N₁ = N₂ - N₁ := forcedLoad_slope_above h₁ h₂
  linarith

/-- PROVED. Below capacity, one more coordinator raises the coordination payoff by `1`. -/
theorem extraCoordinator_marginal_one_below {C : ℝ} {k : ℕ}
    (hk : ((k + 1 : ℕ) : ℝ) ≤ C) :
    saturatedCoordPayoff C ((k + 1 : ℕ) : ℝ) - saturatedCoordPayoff C (k : ℝ) = 1 := by
  have hk0 : (k : ℝ) ≤ C := le_trans (by exact_mod_cast Nat.le_succ k) hk
  rw [saturatedCoordPayoff_below hk0, saturatedCoordPayoff_below hk]
  push_cast
  ring

/-- PROVED. At or above capacity, one more coordinator leaves the coordination payoff
unchanged. -/
theorem extraCoordinator_marginal_zero_above {C : ℝ} {k : ℕ} (hk : C ≤ (k : ℝ)) :
    saturatedCoordPayoff C ((k + 1 : ℕ) : ℝ) - saturatedCoordPayoff C (k : ℝ) = 0 := by
  have hk1 : C ≤ ((k + 1 : ℕ) : ℝ) := le_trans hk (by exact_mod_cast Nat.le_succ k)
  exact marginal_zero_above hk hk1

/-- PROVED. The marginal payoff is `1` when the step stays at or below capacity, and
`0` when the step starts at or above capacity. -/
theorem marginalPayoff_kink {C N₁ N₂ : ℝ} (hlt : N₁ < N₂) :
    (N₂ ≤ C → marginalPayoff C N₁ N₂ = 1) ∧
      (C ≤ N₁ → marginalPayoff C N₁ N₂ = 0) := by
  constructor
  · intro h₂
    have h₁ : N₁ ≤ C := le_trans (le_of_lt hlt) h₂
    unfold marginalPayoff
    rw [saturatedCoordPayoff_below h₁, saturatedCoordPayoff_below h₂]
    field_simp [sub_ne_zero.mpr hlt.ne]
  · intro h₁
    have h₂ : C ≤ N₂ := le_trans h₁ (le_of_lt hlt)
    unfold marginalPayoff
    rw [marginal_zero_above h₁ h₂, zero_div]

/-- PROVED. The capacity is a saturation point, and it is the only one. -/
theorem saturationPoint_unique {C p : ℝ} (h : IsSaturationPoint C p) : p = C := by
  rcases h with ⟨hlo, hhi⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmid_gt : p < (p + C) / 2 := by linarith
    have hmid_lt : (p + C) / 2 < C := by linarith
    have h0 := hhi _ hmid_gt
    have h1 := saturatedCoordPayoff_hasDerivAt_lt hmid_lt
    exact absurd (h1.unique h0) one_ne_zero
  · have hmid_gt : C < (C + p) / 2 := by linarith
    have hmid_lt : (C + p) / 2 < p := by linarith
    have h1 := hlo _ hmid_lt
    have h0 := saturatedCoordPayoff_hasDerivAt_gt hmid_gt
    exact absurd (h1.unique h0) one_ne_zero

/-- PROVED. The set of saturated participation levels is the ray at and above capacity,
so its infimum, the saturation point, equals the capacity. -/
theorem saturationPoint_eq_capacity (C : ℝ) :
    sInf {x : ℝ | AtSaturation C x} = C := by
  have hset : {x : ℝ | AtSaturation C x} = Ici C := by
    ext x
    simp [atSaturation_iff]
  rw [hset]
  exact csInf_Ici

/-! ### 3. Matched coordination -/

/-- PROVED. On a matched profile whose diagonal payoff is the saturated coordination
payoff, the payoff equals participation while participation is at or below capacity. -/
theorem matchedPayoff_below {N : ℕ} {d : Fin N → ℝ} {C n : ℝ} {i : Fin N}
    (hd : d i = saturatedCoordPayoff C n) (hn : n ≤ C) :
    Unification.Signalling.GameTheory.Coordination.u d i i = n := by
  simp [Unification.Signalling.GameTheory.Coordination.u, hd, saturatedCoordPayoff_below hn]

/-- PROVED. On a matched profile whose diagonal payoff is the saturated coordination
payoff, the payoff equals capacity once participation is at or above capacity. -/
theorem matchedPayoff_above {N : ℕ} {d : Fin N → ℝ} {C n : ℝ} {i : Fin N}
    (hd : d i = saturatedCoordPayoff C n) (hn : C ≤ n) :
    Unification.Signalling.GameTheory.Coordination.u d i i = C := by
  simp [Unification.Signalling.GameTheory.Coordination.u, hd, saturatedCoordPayoff_above hn]

/-- PROVED (uses `Coordination.pureNE_iff`). If every diagonal payoff is the saturated
coordination payoff of a positive level at or below capacity, every matched profile
is a pure Nash equilibrium. -/
theorem saturatedMatch_pureNE {N : ℕ} {d : Fin N → ℝ} {C : ℝ} {level : Fin N → ℝ}
    (hd : ∀ i, d i = saturatedCoordPayoff C (level i))
    (hpos : ∀ i, 0 < level i) (hbelow : ∀ i, level i ≤ C) (i : Fin N) :
    Unification.Signalling.GameTheory.Coordination.IsPureNE d i i := by
  have hpay : ∀ j, 0 < d j := by
    intro j
    rw [hd j, saturatedCoordPayoff_below (hbelow j)]
    exact hpos j
  exact (Unification.Signalling.GameTheory.Coordination.pureNE_iff hpay i i).mpr rfl

/-! ### 4. The tipping fraction is the saturation point -/

/-- PROVED (uses `HardeningGame.specie_bestResponse_iff`). In the hardening game, specie
is a weak best response for person `i` iff the fraction of other persons who harden
has saturated the coordination payoff at capacity `G.tippingFraction`. -/
theorem specie_iff_atSaturation (G : HardeningGame) (s : Fin G.n → Action) (i : Fin G.n) :
    G.personPayoff (Function.update s i .credit) i ≤
      G.personPayoff (Function.update s i .specie) i ↔
      AtSaturation G.tippingFraction (G.otherHardenFrac s i) := by
  rw [G.specie_bestResponse_iff, atSaturation_iff]

/-- PROVED. If a person tips at exactly the participation levels where the coordination
payoff has reached capacity `C`, then the tipping fraction equals that capacity. -/
theorem tipping_eq_saturation_of_threshold (G : HardeningGame) {C : ℝ}
    (h : ∀ x : ℝ, G.tippingFraction ≤ x ↔ AtSaturation C x) :
    G.tippingFraction = C := by
  have hle : G.tippingFraction ≤ C := (h C).2 (atSaturation_iff.mpr le_rfl)
  have hge : C ≤ G.tippingFraction :=
    atSaturation_iff.mp ((h G.tippingFraction).1 le_rfl)
  exact le_antisymm hle hge

/-- ILLUSTRATION. `atSaturation_iff` at capacity `G.tippingFraction`: the tipping cut
agrees with saturation because saturation is the ray at and above that capacity. -/
theorem threshold_holds_at_tippingFraction (G : HardeningGame) (x : ℝ) :
    G.tippingFraction ≤ x ↔ AtSaturation G.tippingFraction x :=
  atSaturation_iff.symm

/-- PROVED. The saturation point of the coordination payoff at capacity
`G.tippingFraction` — the infimum of participation levels that have saturated —
equals the hardening game's tipping fraction. -/
theorem tippingFraction_eq_saturationPoint (G : HardeningGame) :
    sInf {x : ℝ | AtSaturation G.tippingFraction x} = G.tippingFraction :=
  saturationPoint_eq_capacity G.tippingFraction

/-- PROVED. The hardening game's tipping fraction is a saturation point of the
coordination payoff, and the payoff is not differentiable there. -/
theorem tippingFraction_is_saturationPoint (G : HardeningGame) :
    IsSaturationPoint G.tippingFraction G.tippingFraction ∧
      ¬ DifferentiableAt ℝ (saturatedCoordPayoff G.tippingFraction) G.tippingFraction := by
  refine ⟨⟨?_, ?_⟩, saturatedCoordPayoff_not_differentiableAt _⟩
  · intro N hN
    exact saturatedCoordPayoff_hasDerivAt_lt hN
  · intro N hN
    exact saturatedCoordPayoff_hasDerivAt_gt hN

end

end Games.Coordination.SaturationThreshold

#print axioms Games.Coordination.SaturationThreshold.extraCoordinator_marginal_one_below
#print axioms Games.Coordination.SaturationThreshold.extraCoordinator_marginal_zero_above
#print axioms Games.Coordination.SaturationThreshold.marginalPayoff_kink
#print axioms Games.Coordination.SaturationThreshold.saturatedCoordPayoff_not_differentiableAt
#print axioms Games.Coordination.SaturationThreshold.saturationPoint_unique
#print axioms Games.Coordination.SaturationThreshold.saturationPoint_eq_capacity
#print axioms Games.Coordination.SaturationThreshold.saturatedMatch_pureNE
#print axioms Games.Coordination.SaturationThreshold.specie_iff_atSaturation
#print axioms Games.Coordination.SaturationThreshold.tipping_eq_saturation_of_threshold
#print axioms Games.Coordination.SaturationThreshold.tippingFraction_eq_saturationPoint
#print axioms Games.Coordination.SaturationThreshold.tippingFraction_is_saturationPoint
