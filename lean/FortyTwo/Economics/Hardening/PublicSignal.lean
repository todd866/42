/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Economics.Hardening.Complementarity
import Signalling.Games.FocalPoints
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Public Signals, Basin Shifts, and Focal-Point Selection

A public announcement that raises the cost of using the credit channel — for example, requiring
specie for a designated class of payments — shifts the tipping fraction of the `n`-person
hardening game (`FortyTwo.Economics.Hardening.Complementarity`) downward by `c / d`. Even when
the shock is too small to destroy the all-credit equilibrium, it can move a population from the
all-credit basin of attraction into the all-specie (hardened) basin.

Moreover, a public announcement acts as a shared low-dimensional code in the sense of
`Signalling.Games.FocalPoints`: by singling out the simple specie channel with a unique public
label among `N ≥ 3` settlement conventions, it makes coordinating on specie the unique
code-invariant focal rule — even when an unlabelled credit convention yields strictly higher
payoffs.

Persons act throughout (note holders, depositors, land purchasers, bank officers). The
historical reading of the July 1836 Specie Circular as one such shock among several is a
**THESIS** recorded in `docs/HARDENING.md`, not a theorem.

## Reuse and spine

* Imports and reuses `FortyTwo.Economics.Hardening.Complementarity` (transitive import into
  `whole` via `Saturation` → `Anthro.PoliticalEconomy.ChannelSaturation`; this module does not
  apply theorems from `Unification.Landauer`).
* Imports `Signalling.Games.FocalPoints` (and `Signalling.Games.Coordination`) and uses
  `FocalPoints.Focal`, `FocalPoints.rule`, `FocalPoints.rule_coordinates`, and
  `FocalPoints.code_value`.

## Main results

* `tippingFraction_shift`, `tippingFraction_strictAnti_cost`, `tippingFraction_multiShock`:
  raising credit cost by `c` (or a sum of shocks `∑ k, c k`) shifts the tipping fraction down by
  exact amount `c / d`.
* `basin_flip_band`, `exists_moderate_tipping_signal`: a moderate public signal (`0 < c < uC - uS`)
  preserves both equilibria while flipping every hardening fraction `x` in the band
  `(tippingFraction G - c / d, tippingFraction G)` from the credit basin into the specie basin.
* `profile_basin_flip`: on an `n`-person profile, synchronous best-response updating sends the
  population to `allCredit` before the announcement and to `allSpecie` after it.
* `specie_strictly_dominant_of_large_shock`: if `uC - uS < c`, `allCredit` ceases to be an
  equilibrium and `specie` becomes strictly dominant.
* `marginal_shock_tips_with_background`: two shocks neither of which suffices alone can cross
  the tipping threshold together ("one shock among several, not the sole cause").
* `publicSpecieLabel_focal`, `publicSignal_selects_focal_convention`: tie to
  `Signalling.Games.FocalPoints`, showing a public signal makes the simple specie convention
  uniquely focal with coordination probability `1 > 1 / N` even when Pareto-dominated by an
  unlabelled credit convention.
-/

namespace FortyTwo.Economics.Hardening.PublicSignal

noncomputable section

open Finset BigOperators
open FortyTwo.Economics.Hardening.Complementarity
open Unification.Signalling.GameTheory

/-! ### 1. Credit-cost shocks and tipping-fraction shift -/

/-- DEFINITION. The hardening game after a shock of cost `c` on using the credit channel
(lowering baseline credit payoff from `uC` to `uC - c`). -/
def shockedGame (G : HardeningGame) (c : ℝ) : HardeningGame where
  n := G.n
  hn := G.hn
  uC := G.uC - c
  uS := G.uS
  d := G.d
  hd := G.hd

/-- DEFINITION. Credit basin of attraction: hardening fractions strictly below the tipping
fraction, where `credit` is the unique strict best response. -/
def inCreditBasin (G : HardeningGame) (x : ℝ) : Prop :=
  x < G.tippingFraction

/-- DEFINITION. Hardened (specie) basin of attraction: hardening fractions strictly above the
tipping fraction, where `specie` is the unique strict best response. -/
def inSpecieBasin (G : HardeningGame) (x : ℝ) : Prop :=
  G.tippingFraction < x

/-- DEFINITION. One synchronous best-response step: each person `i` chooses `specie` if
`tippingFraction G < otherHardenFrac s i`, and `credit` otherwise. -/
def bestResponseStep (G : HardeningGame) (s : Fin G.n → Action) : Fin G.n → Action :=
  fun i => if G.tippingFraction < G.otherHardenFrac s i then .specie else .credit

/-- PROVED. Exact tipping-fraction shift under a public announcement raising credit cost by `c`:
`tippingFraction (shockedGame G c) = tippingFraction G - c / d`. -/
theorem tippingFraction_shift (G : HardeningGame) (c : ℝ) :
    (shockedGame G c).tippingFraction = G.tippingFraction - c / G.d := by
  unfold HardeningGame.tippingFraction shockedGame
  dsimp only
  ring

/-- PROVED. Any strictly positive credit-cost shock `c > 0` strictly lowers the tipping
fraction. -/
theorem tippingFraction_strictAnti_cost (G : HardeningGame) {c : ℝ} (hc : 0 < c) :
    (shockedGame G c).tippingFraction < G.tippingFraction := by
  rw [tippingFraction_shift]
  have : 0 < c / G.d := div_pos hc G.hd
  linarith

/-- PROVED. Additive multi-shock shift: a finite family of shocks `c : ι → ℝ` (e.g. external
specie drain, domestic tightening, public specie mandate) shifts the tipping fraction by
`-(∑ k ∈ S, c k) / d`. -/
theorem tippingFraction_multiShock {ι : Type*} (G : HardeningGame) (S : Finset ι) (c : ι → ℝ) :
    (shockedGame G (∑ k ∈ S, c k)).tippingFraction =
      G.tippingFraction - (∑ k ∈ S, c k) / G.d :=
  tippingFraction_shift G (∑ k ∈ S, c k)

/-! ### 2. Basin shift from credit equilibrium to hardened equilibrium -/

/-- PROVED. Any hardening fraction `x` in the band
`(tippingFraction G - c / d, tippingFraction G)` lies in the credit basin before the shock and
moves into the hardened (specie) basin after the shock. -/
theorem basin_flip_band (G : HardeningGame) {c x : ℝ}
    (hlo : G.tippingFraction - c / G.d < x) (hhi : x < G.tippingFraction) :
    inCreditBasin G x ∧ inSpecieBasin (shockedGame G c) x := by
  refine ⟨hhi, ?_⟩
  unfold inSpecieBasin
  rw [tippingFraction_shift]
  exact hlo

/-- PROVED. For any hardening fraction `x ∈ (0, tippingFraction G)` in a multiple-equilibrium
game (`uS < uC`, `uC - d < uS`), there exists a moderate public announcement cost `c > 0`
that preserves BOTH strict Nash equilibria (`allCredit` and `allSpecie`) yet moves `x` from the
credit basin into the hardened (specie) basin. -/
theorem exists_moderate_tipping_signal (G : HardeningGame)
    (hC : G.uS < G.uC) (hS : G.uC - G.d < G.uS)
    {x : ℝ} (hx0 : 0 < x) (hx : inCreditBasin G x) :
    ∃ c : ℝ, 0 < c ∧
      (shockedGame G c).IsStrictNashEq (shockedGame G c).allCredit ∧
      (shockedGame G c).IsStrictNashEq (shockedGame G c).allSpecie ∧
      inSpecieBasin (shockedGame G c) x := by
  -- Choose `c = G.uC - G.uS - G.d * (x / 2)`: strictly below `G.uC - G.uS` and strictly above
  -- `G.d * (G.tippingFraction - x)`.
  refine ⟨G.uC - G.uS - G.d * (x / 2), ?_, ?_, ?_, ?_⟩
  · have hmul : G.d * x < G.uC - G.uS := by
      unfold inCreditBasin HardeningGame.tippingFraction at hx
      rw [lt_div_iff₀ G.hd] at hx
      linarith
    nlinarith [G.hd]
  · apply HardeningGame.allCredit_strictNash
    unfold shockedGame
    dsimp only
    nlinarith [G.hd]
  · apply HardeningGame.allSpecie_strictNash
    unfold shockedGame
    dsimp only
    have hmul : G.d * x < G.uC - G.uS := by
      unfold inCreditBasin HardeningGame.tippingFraction at hx
      rw [lt_div_iff₀ G.hd] at hx
      linarith
    nlinarith [G.hd]
  · unfold inSpecieBasin
    rw [tippingFraction_shift]
    unfold HardeningGame.tippingFraction
    have hdne : G.d ≠ 0 := G.hd.ne'
    have heq : (G.uC - G.uS) / G.d - (G.uC - G.uS - G.d * (x / 2)) / G.d = x / 2 := by
      field_simp [hdne]
      ring
    rw [heq]
    linarith

/-- PROVED. Profile-level basin flip under synchronous best-response updating: if every person's
observed hardening fraction `otherHardenFrac s i` lies in the flip band
`(tippingFraction G - c / d, tippingFraction G)`, then:
1. before the announcement, `credit` is every person's unique strict best response and
   `bestResponseStep G s = allCredit`;
2. after the announcement, `specie` is every person's unique strict best response and
   `bestResponseStep (shockedGame G c) s = allSpecie`. -/
theorem profile_basin_flip (G : HardeningGame) (c : ℝ) (s : Fin G.n → Action)
    (hlo : ∀ i : Fin G.n, G.tippingFraction - c / G.d < G.otherHardenFrac s i)
    (hhi : ∀ i : Fin G.n, G.otherHardenFrac s i < G.tippingFraction) :
    (∀ i : Fin G.n,
      G.personPayoff (Function.update s i .specie) i <
        G.personPayoff (Function.update s i .credit) i) ∧
    bestResponseStep G s = G.allCredit ∧
    (∀ i : Fin G.n,
      (shockedGame G c).personPayoff (Function.update s i .credit) i <
        (shockedGame G c).personPayoff (Function.update s i .specie) i) ∧
    bestResponseStep (shockedGame G c) s = (shockedGame G c).allSpecie := by
  refine ⟨fun i => (G.credit_strictBestResponse_iff s i).mpr (hhi i), ?_, ?_, ?_⟩
  · funext i
    unfold bestResponseStep HardeningGame.allCredit
    exact ite_eq_right (not_lt.mpr (hhi i).le)
  · intro i
    rw [(shockedGame G c).specie_strictBestResponse_iff s i, tippingFraction_shift]
    exact hlo i
  · funext i
    unfold bestResponseStep HardeningGame.allSpecie
    rw [tippingFraction_shift]
    exact ite_eq_left (hlo i)

/-- PROVED. Severe public shock (`uC - uS < c`): the tipping fraction turns strictly negative,
`allCredit` ceases to be a Nash equilibrium, and `specie` strictly dominates `credit` for every
person under every profile. -/
theorem specie_strictly_dominant_of_large_shock (G : HardeningGame) {c : ℝ}
    (hc : G.uC - G.uS < c) :
    (shockedGame G c).tippingFraction < 0 ∧
      ¬ (shockedGame G c).IsNashEq (shockedGame G c).allCredit ∧
      ∀ (s : Fin G.n → Action) (i : Fin G.n),
        (shockedGame G c).personPayoff (Function.update s i .credit) i <
          (shockedGame G c).personPayoff (Function.update s i .specie) i := by
  have hneg : (shockedGame G c).tippingFraction < 0 := by
    unfold HardeningGame.tippingFraction shockedGame
    dsimp only
    exact div_neg_of_neg_of_pos (by linarith) G.hd
  have hdom : ∀ (s : Fin G.n → Action) (i : Fin G.n),
      (shockedGame G c).personPayoff (Function.update s i .credit) i <
        (shockedGame G c).personPayoff (Function.update s i .specie) i := by
    intro s i
    rw [(shockedGame G c).specie_strictBestResponse_iff s i]
    exact lt_of_lt_of_le hneg ((shockedGame G c).otherHardenFrac_mem_Icc s i).1
  refine ⟨hneg, ?_, hdom⟩
  intro hne
  have h0 : 0 < G.n := by have := G.hn; omega
  let i0 : Fin G.n := ⟨0, h0⟩
  have h1 := hne i0 .specie
  have h2 := hdom (shockedGame G c).allCredit i0
  have hupd : Function.update (shockedGame G c).allCredit i0 .credit =
      (shockedGame G c).allCredit := Function.update_eq_self i0 _
  rw [hupd] at h2
  linarith

/-- PROVED. One shock among several: if background pressure `c_bg` alone leaves `x` in the
credit basin and a public signal `c_pub` alone also leaves `x` in the credit basin, yet their
sum pushes `tippingFraction` below `x`, then the combined shock tips `x` into the hardened
basin even though neither shock was sufficient on its own. -/
theorem marginal_shock_tips_with_background (G : HardeningGame) {c_bg c_pub x : ℝ}
    (hbg : x < (shockedGame G c_bg).tippingFraction)
    (hpub : x < (shockedGame G c_pub).tippingFraction)
    (hcomb : G.tippingFraction - (c_bg + c_pub) / G.d < x) :
    inCreditBasin (shockedGame G c_bg) x ∧
      inCreditBasin (shockedGame G c_pub) x ∧
      inSpecieBasin (shockedGame G (c_bg + c_pub)) x := by
  refine ⟨hbg, hpub, ?_⟩
  unfold inSpecieBasin
  rw [tippingFraction_shift]
  exact hcomb

/-! ### 3. Tie to `Signalling.Games.FocalPoints` -/

/-- DEFINITION. Public announcement code over `N` settlement conventions (`Fin N`): the single
convention `i₀` designated by the public announcement (the simple specie channel) receives label
`true`, while all other (`N - 1`) complex/local credit conventions receive label `false`. -/
def publicSpecieLabel {N : ℕ} (i₀ : Fin N) : Fin N → Bool :=
  fun i => decide (i = i₀)

/-- PROVED. When there are at least `N ≥ 3` settlement conventions (one simple publicly
designated specie channel `i₀` and at least two unlabelled complex/local credit conventions),
the public announcement makes `i₀` the UNIQUE focal convention in the sense of
`Signalling.Games.FocalPoints.Focal`. -/
theorem publicSpecieLabel_focal {N : ℕ} (i₀ : Fin N) (hN : 3 ≤ N) :
    FocalPoints.Focal (publicSpecieLabel i₀) i₀ ∧
      ∃! i : Fin N, FocalPoints.Focal (publicSpecieLabel i₀) i := by
  have hi₀ : FocalPoints.Focal (publicSpecieLabel i₀) i₀ := by
    intro j hj
    unfold publicSpecieLabel at hj
    simp only [decide_true, decide_eq_true_eq] at hj
    exact hj
  refine ⟨hi₀, ⟨i₀, hi₀, fun y hy => ?_⟩⟩
  by_contra hne
  -- Since `N ≥ 3`, there exists a third convention `z` distinct from both `i₀` and `y`.
  have hcard : 2 < (Finset.univ : Finset (Fin N)).card := by simp; omega
  have hcard_sdiff : 0 < ((Finset.univ : Finset (Fin N)) \ {i₀, y}).card := by
    rw [Finset.card_sdiff, Finset.inter_univ]
    have hle : ({i₀, y} : Finset (Fin N)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_sdiff
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hz
  have hlab : publicSpecieLabel i₀ z = publicSpecieLabel i₀ y := by
    unfold publicSpecieLabel
    simp [hz.1, hne]
  exact hz.2 (hy z hlab)

/-- PROVED (tie to `Signalling.Games.FocalPoints`).
Suppose persons face `N ≥ 3` settlement conventions with positive matching payoffs `d : Fin N → ℝ`
(`∀ i, 0 < d i`), and a public signal singles out convention `i₀` (`publicSpecieLabel i₀`).
Let `huniq` be the uniqueness witness from `publicSpecieLabel_focal i₀ hN`. Then:
1. `FocalPoints.rule (publicSpecieLabel i₀) huniq = i₀`;
2. Following the focal rule (`FocalPoints.delta i₀`) is code-invariant, coordinates with
   probability `1`, and `(i₀, i₀)` is a strict pure Nash equilibrium of `Coordination.u d`;
3. Without a shared public code (constant labelling), every invariant strategy coordinates
   with any strategy of the other person with probability only `1 / N < 1`;
4. Even if some unlabelled credit convention `j ≠ i₀` strictly Pareto-dominates `i₀`
   (`d i₀ < d j`), the focal rule still selects the dominated equilibrium `(i₀, i₀)`. -/
theorem publicSignal_selects_focal_convention {N : ℕ} (i₀ : Fin N) (hN : 3 ≤ N)
    {d : Fin N → ℝ} (hdpos : ∀ i, 0 < d i) :
    let ℓ := publicSpecieLabel i₀
    let huniq := (publicSpecieLabel_focal i₀ hN).2
    FocalPoints.rule ℓ huniq = i₀ ∧
      FocalPoints.Invariant ℓ (FocalPoints.delta i₀) ∧
      FocalPoints.coord (FocalPoints.delta i₀) (FocalPoints.delta i₀) = 1 ∧
      Coordination.IsPureNE d i₀ i₀ ∧
      (∀ k, k ≠ i₀ → Coordination.u d k i₀ < Coordination.u d i₀ i₀) ∧
      (∀ p q : Fin N → ℝ, FocalPoints.Invariant (fun _ : Fin N => ()) p →
        FocalPoints.IsDist p → FocalPoints.IsDist q →
        FocalPoints.coord p q = 1 / N ∧ FocalPoints.coord p q < 1) ∧
      (∀ j : Fin N, d i₀ < d j →
        Coordination.u d i₀ i₀ < Coordination.u d j j) := by
  intro ℓ huniq
  have hrule : FocalPoints.rule ℓ huniq = i₀ :=
    huniq.unique (Classical.choose_spec huniq.exists) (publicSpecieLabel_focal i₀ hN).1
  have hrc := FocalPoints.rule_coordinates ℓ huniq hdpos
  have hcv := FocalPoints.code_value ℓ huniq
  rw [hrule] at hrc
  refine ⟨hrule, hrc.1, hrc.2.1, hrc.2.2.1, hrc.2.2.2.1, ?_, ?_⟩
  · intro p q hp hpd hqd
    have hcoord := hcv.2 p q hp hpd hqd
    have hNgt1 : (1 : ℝ) < N := by
      have : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
      linarith
    exact ⟨hcoord, by rw [hcoord, div_lt_one (by linarith)]; exact hNgt1⟩
  · intro j hlt
    simp [Coordination.u, hlt]

end

end FortyTwo.Economics.Hardening.PublicSignal

#print axioms FortyTwo.Economics.Hardening.PublicSignal.tippingFraction_shift
#print axioms FortyTwo.Economics.Hardening.PublicSignal.tippingFraction_strictAnti_cost
#print axioms FortyTwo.Economics.Hardening.PublicSignal.tippingFraction_multiShock
#print axioms FortyTwo.Economics.Hardening.PublicSignal.basin_flip_band
#print axioms FortyTwo.Economics.Hardening.PublicSignal.exists_moderate_tipping_signal
#print axioms FortyTwo.Economics.Hardening.PublicSignal.profile_basin_flip
#print axioms FortyTwo.Economics.Hardening.PublicSignal.specie_strictly_dominant_of_large_shock
#print axioms FortyTwo.Economics.Hardening.PublicSignal.marginal_shock_tips_with_background
#print axioms FortyTwo.Economics.Hardening.PublicSignal.publicSpecieLabel_focal
#print axioms FortyTwo.Economics.Hardening.PublicSignal.publicSignal_selects_focal_convention
