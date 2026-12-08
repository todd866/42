/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Games.Replicator
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.OrderClosed

set_option linter.unusedSectionVars false

/-!
# Evolutionary stability: invasion barriers, Hawk–Dove, and Nash without ESS

Upstream `Games.Replicator.IsESS` states the evolutionarily stable strategy in its
two-condition form (Maynard Smith & Price 1973): a symmetric Nash condition and a
stability clause against alternative best replies. Because the Nash condition is a
field of that structure, "every ESS is Nash" read off `IsESS` is a projection, not a
theorem. This file supplies the content:

* `IsUninvadable`: the population definition. Against every distinct mutant `y` there
  is a barrier `ε₀ > 0` below which the resident strictly outscores the mutant in the
  post-entry population `(1 - ε) x* + ε y`.
* `isESS_iff_isUninvadable`: the two definitions agree. One direction is upstream
  `ess_invasion_barrier`; the converse is proved here.
* `isUninvadable_isSymmetricNash`: an uninvadable strategy is a symmetric Nash
  equilibrium. The Nash condition is derived from the barrier, not assumed.
* `notESS_of_alternative_best_reply` / `nash_not_ess`: the converse fails. In the game with
  payoffs `[[0,0],[0,1]]` the first pure strategy is a symmetric Nash equilibrium that
  a mutant playing the second strategy invades.
* Hawk–Dove with `0 < V < C`: `mixedHawk V C` (play Hawk with probability `V / C`) is
  an ESS (`hawkDove_isESS`), it is the only symmetric Nash equilibrium
  (`hawkDove_isSymmetricNash_iff`), hence the unique ESS (`hawkDove_isESS_iff`).

Two individuals contest a resource of value `V`. Hawk escalates; Dove displays and
retreats if the other escalates. Two Hawks split the resource and pay an injury cost
`C` with even chances: payoff `(V - C) / 2` each.

## References
* J. Maynard Smith & G. R. Price, *The logic of animal conflict*, Nature 246 (1973),
  15–18. [verify: the exact form of the two conditions in the 1973 paper]
* J. Maynard Smith, *Evolution and the Theory of Games*, Cambridge University Press
  (1982), the Hawk–Dove game. [verify: chapter]
* J. W. Weibull, *Evolutionary Game Theory*, MIT Press (1995), the equivalence of the
  two ESS definitions. [verify: proposition number]
-/

open Finset Filter Topology Games.Core Games.Replicator Unification.Landauer
open scoped BigOperators

namespace Unification.Signalling.GameTheory.ESS

noncomputable section

variable {A : Type*} [Fintype A]

/-! ### Post-entry payoffs are affine in the mutant share -/

/-- `u(z, (1 - ε) x* + ε y) = (1 - ε) u(z, x*) + ε u(z, y)`. -/
theorem expectedPayoff_convexMix (G : SymmetricGame A) (z xStar y : MixedStrategy A)
    (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    G.expectedPayoff z (convexMix xStar y ε h0 h1) =
      (1 - ε) * G.expectedPayoff z xStar + ε * G.expectedPayoff z y := by
  unfold SymmetricGame.expectedPayoff bilinearPayoff convexMix
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-! ### The population definition -/

/-- DEFINITION. `x*` is uninvadable: every distinct mutant `y` has an invasion barrier
`ε₀ > 0` such that, at every mutant share `ε ∈ (0, ε₀)` with `ε ≤ 1`, the resident earns
strictly more than the mutant in the post-entry population. -/
def IsUninvadable (G : SymmetricGame A) (xStar : MixedStrategy A) : Prop :=
  ∀ y : MixedStrategy A, y ≠ xStar →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε < ε₀ → (h1 : ε ≤ 1) →
      G.expectedPayoff y (convexMix xStar y ε hε.le h1) <
        G.expectedPayoff xStar (convexMix xStar y ε hε.le h1)

/-- Small positive shares below any barrier exist, and on them an affine gap with
negative intercept stays negative. -/
private theorem exists_small_share {d₁ d₂ ε₀ : ℝ} (hd₁ : d₁ < 0) (hε₀ : 0 < ε₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ ε ≤ 1 ∧ (1 - ε) * d₁ + ε * d₂ < 0 := by
  have hcont : Tendsto (fun ε : ℝ => (1 - ε) * d₁ + ε * d₂) (𝓝[>] 0) (𝓝 d₁) := by
    have : Tendsto (fun ε : ℝ => (1 - ε) * d₁ + ε * d₂) (𝓝 0) (𝓝 ((1 - 0) * d₁ + 0 * d₂)) :=
      ((continuous_const.sub continuous_id).mul continuous_const |>.add
        (continuous_id.mul continuous_const)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (1 - ε) * d₁ + ε * d₂ < 0 :=
    hcont.eventually (gt_mem_nhds hd₁)
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < min ε₀ 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_min hε₀ one_pos))
  obtain ⟨ε, h1, h2, h3⟩ := (hpos.and (hlt.and hneg)).exists
  exact ⟨ε, h1, lt_of_lt_of_le h2 (min_le_left _ _), (lt_of_lt_of_le h2 (min_le_right _ _)).le,
    h3⟩

/-- PROVED. Every uninvadable strategy is a symmetric Nash equilibrium. If some `y`
did strictly better against `x*` than `x*` does, `y` would invade at every small share. -/
theorem isUninvadable_isSymmetricNash {G : SymmetricGame A} {xStar : MixedStrategy A}
    (h : IsUninvadable G xStar) : G.IsSymmetricNash xStar := by
  intro y
  by_contra hlt
  push Not at hlt
  have hne : y ≠ xStar := by
    rintro rfl
    exact lt_irrefl _ hlt
  obtain ⟨ε₀, hε₀, hbar⟩ := h y hne
  obtain ⟨ε, hε, hεε₀, hε1, hgap⟩ :=
    exists_small_share (d₁ := G.expectedPayoff xStar xStar - G.expectedPayoff y xStar)
      (d₂ := G.expectedPayoff xStar y - G.expectedPayoff y y) (by linarith) hε₀
  have hb := hbar ε hε hεε₀ hε1
  rw [expectedPayoff_convexMix, expectedPayoff_convexMix] at hb
  nlinarith

/-- PROVED. The two-condition definition and the population definition agree. -/
theorem isESS_iff_isUninvadable (G : SymmetricGame A) (xStar : MixedStrategy A) :
    IsESS G xStar ↔ IsUninvadable G xStar := by
  constructor
  · intro hess y hne
    exact ess_invasion_barrier hess hne
  · intro h
    refine ⟨isUninvadable_isSymmetricNash h, fun y hne heq => ?_⟩
    obtain ⟨ε₀, hε₀, hbar⟩ := h y hne
    set ε := min (ε₀ / 2) (1 / 2) with hεdef
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    have hεε₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε1 : ε ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
    have hb := hbar ε hε hεε₀ hε1
    rw [expectedPayoff_convexMix, expectedPayoff_convexMix, heq] at hb
    by_contra hge
    push Not at hge
    nlinarith

/-- PROVED. Every ESS (two-condition form) is a symmetric Nash equilibrium, obtained by
passing through the population definition rather than by projecting the field. -/
theorem isESS_isSymmetricNash {G : SymmetricGame A} {xStar : MixedStrategy A}
    (h : IsESS G xStar) : G.IsSymmetricNash xStar :=
  isUninvadable_isSymmetricNash ((isESS_iff_isUninvadable G xStar).mp h)

/-! ### Nash without ESS -/

/-- PROVED. A symmetric Nash strategy fails to be an ESS whenever some distinct
alternative best reply does at least as well against itself as the resident does
against it. -/
theorem notESS_of_alternative_best_reply {G : SymmetricGame A} {xStar y : MixedStrategy A}
    (hne : y ≠ xStar) (heq : G.expectedPayoff y xStar = G.expectedPayoff xStar xStar)
    (hge : G.expectedPayoff xStar y ≤ G.expectedPayoff y y) : ¬ IsESS G xStar := by
  intro h
  have := h.stability y hne heq
  linarith

/-- The game with payoff matrix `[[0, 0], [0, 1]]`: an individual playing `1` against
`1` earns `1`; every other pairing earns `0`. -/
def weakGame : SymmetricGame (Fin 2) where
  payoff i j := if i = 1 ∧ j = 1 then 1 else 0

theorem weakGame_payoff_pure (i j : Fin 2) :
    weakGame.expectedPayoff (MixedStrategy.pure i) (MixedStrategy.pure j) =
      weakGame.payoff i j := by
  unfold SymmetricGame.expectedPayoff bilinearPayoff MixedStrategy.pure ProbDist.pointMass
  simp

/-- PROVED. The converse of `isESS_isSymmetricNash` fails: in `weakGame` the pure
strategy `0` is a symmetric Nash equilibrium and is not an ESS; the pure mutant `1`
earns the same against `0` and strictly more against itself. -/
theorem nash_not_ess :
    weakGame.IsSymmetricNash (MixedStrategy.pure 0) ∧ ¬ IsESS weakGame (MixedStrategy.pure 0) := by
  constructor
  · intro q
    unfold SymmetricGame.expectedPayoff bilinearPayoff weakGame MixedStrategy.pure
      ProbDist.pointMass
    simp
  · refine notESS_of_alternative_best_reply (y := MixedStrategy.pure 1) ?_ ?_ ?_
    · intro h
      have := congrArg (fun p : MixedStrategy (Fin 2) => p.prob 1) h
      simp [MixedStrategy.pure, ProbDist.pointMass] at this
    · rw [weakGame_payoff_pure, weakGame_payoff_pure]
      simp [weakGame]
    · rw [weakGame_payoff_pure, weakGame_payoff_pure]
      simp [weakGame]

/-! ### Hawk–Dove -/

/-- Expected payoff in a two-strategy symmetric game, in the weights on strategy `0`. -/
theorem expectedPayoff_fin2 (G : SymmetricGame (Fin 2)) (p q : MixedStrategy (Fin 2)) :
    G.expectedPayoff p q =
      p.prob 0 * q.prob 0 * G.payoff 0 0 + p.prob 0 * (1 - q.prob 0) * G.payoff 0 1 +
        (1 - p.prob 0) * q.prob 0 * G.payoff 1 0 +
          (1 - p.prob 0) * (1 - q.prob 0) * G.payoff 1 1 := by
  have hp : p.prob 1 = 1 - p.prob 0 := by
    have := p.sum_eq_one; rw [Fin.sum_univ_two] at this; linarith
  have hq : q.prob 1 = 1 - q.prob 0 := by
    have := q.sum_eq_one; rw [Fin.sum_univ_two] at this; linarith
  unfold SymmetricGame.expectedPayoff bilinearPayoff
  simp only [Fin.sum_univ_two, hp, hq]
  ring

/-- A two-strategy mixed strategy is determined by its weight on strategy `0`. -/
theorem fin2_ext {p q : MixedStrategy (Fin 2)} (h : p.prob 0 = q.prob 0) : p = q := by
  have hp : p.prob 1 = 1 - p.prob 0 := by
    have := p.sum_eq_one; rw [Fin.sum_univ_two] at this; linarith
  have hq : q.prob 1 = 1 - q.prob 0 := by
    have := q.sum_eq_one; rw [Fin.sum_univ_two] at this; linarith
  ext i
  fin_cases i
  · exact h
  · simp only [Fin.mk_one, Fin.isValue]; rw [hp, hq, h]

/-- DEFINITION. Hawk–Dove: strategy `0` is Hawk, `1` is Dove. Resource value `V`,
injury cost `C`. -/
def hawkDove (V C : ℝ) : SymmetricGame (Fin 2) where
  payoff
    | 0, 0 => (V - C) / 2
    | 0, 1 => V
    | 1, 0 => 0
    | 1, 1 => V / 2

/-- DEFINITION. Play Hawk with probability `V / C`. -/
def mixedHawk (V C : ℝ) (hV : 0 < V) (hVC : V < C) : MixedStrategy (Fin 2) :=
  MixedStrategy.bernoulli (V / C) (div_nonneg hV.le (hV.trans hVC).le)
    ((div_le_one (hV.trans hVC)).mpr hVC.le)

theorem mixedHawk_prob (V C : ℝ) (hV : 0 < V) (hVC : V < C) :
    (mixedHawk V C hV hVC).prob 0 = V / C := by
  simp [mixedHawk, MixedStrategy.bernoulli]

/-- PROVED. In Hawk–Dove the payoff advantage of `p` over `r` against `q` is
`(p_H - r_H) (V - q_H C) / 2`. -/
theorem hawkDove_gap (V C : ℝ) (p r q : MixedStrategy (Fin 2)) :
    (hawkDove V C).expectedPayoff p q - (hawkDove V C).expectedPayoff r q =
      (p.prob 0 - r.prob 0) * (V - q.prob 0 * C) / 2 := by
  rw [expectedPayoff_fin2, expectedPayoff_fin2]
  simp only [hawkDove]
  ring

/-- PROVED. With `0 < V < C`, playing Hawk with probability `V / C` is an ESS. -/
theorem hawkDove_isESS {V C : ℝ} (hV : 0 < V) (hVC : V < C) :
    IsESS (hawkDove V C) (mixedHawk V C hV hVC) := by
  have hC : 0 < C := hV.trans hVC
  have hx := mixedHawk_prob V C hV hVC
  refine ⟨fun q => ?_, fun x hne _ => ?_⟩
  · have hg := hawkDove_gap V C q (mixedHawk V C hV hVC) (mixedHawk V C hV hVC)
    rw [hx, div_mul_cancel₀ V hC.ne'] at hg
    linarith [show (q.prob 0 - V / C) * (V - V) / 2 = 0 by ring]
  · have hg := hawkDove_gap V C (mixedHawk V C hV hVC) x x
    rw [hx] at hg
    have hx0 : x.prob 0 ≠ V / C := fun h => hne (fin2_ext (h.trans hx.symm))
    have hsq : 0 < (V / C - x.prob 0) ^ 2 := by
      have : V / C - x.prob 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx0)
      positivity
    have hexp : (V / C - x.prob 0) * (V - x.prob 0 * C) / 2 =
        C / 2 * (V / C - x.prob 0) ^ 2 := by
      field_simp
    have : 0 < C / 2 * (V / C - x.prob 0) ^ 2 := by positivity
    linarith

/-- PROVED. With `0 < V < C`, the symmetric Nash equilibria of Hawk–Dove are exactly
the strategy that plays Hawk with probability `V / C`. -/
theorem hawkDove_isSymmetricNash_iff {V C : ℝ} (hV : 0 < V) (hVC : V < C)
    (x : MixedStrategy (Fin 2)) :
    (hawkDove V C).IsSymmetricNash x ↔ x = mixedHawk V C hV hVC := by
  have hC : 0 < C := hV.trans hVC
  constructor
  · intro hN
    apply fin2_ext
    rw [mixedHawk_prob]
    have hx0 := x.nonneg 0
    have hx1 := x.prob_le_one 0
    rcases lt_trichotomy (x.prob 0) (V / C) with hlt | heq | hgt
    · -- Hawk does strictly better against `x`.
      exfalso
      have hpos : 0 < V - x.prob 0 * C := by
        have : x.prob 0 * C < V := (lt_div_iff₀ hC).mp hlt
        linarith
      have hg := hawkDove_gap V C (MixedStrategy.pure 0) x x
      have hp0 : (MixedStrategy.pure (0 : Fin 2)).prob 0 = 1 := by
        simp [MixedStrategy.pure, ProbDist.pointMass]
      rw [hp0] at hg
      have hlt1 : x.prob 0 < 1 := lt_of_lt_of_le hlt ((div_le_one hC).mpr hVC.le)
      have := hN (MixedStrategy.pure 0)
      have : 0 < (1 - x.prob 0) * (V - x.prob 0 * C) / 2 := by
        have : 0 < 1 - x.prob 0 := by linarith
        positivity
      linarith
    · exact heq
    · -- Dove does strictly better against `x`.
      exfalso
      have hneg : V - x.prob 0 * C < 0 := by
        have : V < x.prob 0 * C := (div_lt_iff₀ hC).mp hgt
        linarith
      have hg := hawkDove_gap V C (MixedStrategy.pure 1) x x
      have hp1 : (MixedStrategy.pure (1 : Fin 2)).prob 0 = 0 := by
        simp [MixedStrategy.pure, ProbDist.pointMass]
      rw [hp1] at hg
      have hxpos : 0 < x.prob 0 := lt_of_le_of_lt (div_pos hV hC).le hgt
      have := hN (MixedStrategy.pure 1)
      have : 0 < (0 - x.prob 0) * (V - x.prob 0 * C) / 2 := by
        have h1 : 0 - x.prob 0 < 0 := by linarith
        have : 0 < (0 - x.prob 0) * (V - x.prob 0 * C) := mul_pos_of_neg_of_neg h1 hneg
        linarith
      linarith
  · rintro rfl
    exact (hawkDove_isESS hV hVC).nash

/-- PROVED. With `0 < V < C`, Hawk–Dove has exactly one ESS: play Hawk with
probability `V / C`. -/
theorem hawkDove_isESS_iff {V C : ℝ} (hV : 0 < V) (hVC : V < C) (x : MixedStrategy (Fin 2)) :
    IsESS (hawkDove V C) x ↔ x = mixedHawk V C hV hVC := by
  constructor
  · intro h
    exact (hawkDove_isSymmetricNash_iff hV hVC x).mp (isESS_isSymmetricNash h)
  · rintro rfl
    exact hawkDove_isESS hV hVC

end

end Unification.Signalling.GameTheory.ESS

#print axioms Unification.Signalling.GameTheory.ESS.expectedPayoff_convexMix
#print axioms Unification.Signalling.GameTheory.ESS.isUninvadable_isSymmetricNash
#print axioms Unification.Signalling.GameTheory.ESS.isESS_iff_isUninvadable
#print axioms Unification.Signalling.GameTheory.ESS.isESS_isSymmetricNash
#print axioms Unification.Signalling.GameTheory.ESS.notESS_of_alternative_best_reply
#print axioms Unification.Signalling.GameTheory.ESS.nash_not_ess
#print axioms Unification.Signalling.GameTheory.ESS.hawkDove_gap
#print axioms Unification.Signalling.GameTheory.ESS.hawkDove_isESS
#print axioms Unification.Signalling.GameTheory.ESS.hawkDove_isSymmetricNash_iff
#print axioms Unification.Signalling.GameTheory.ESS.hawkDove_isESS_iff
