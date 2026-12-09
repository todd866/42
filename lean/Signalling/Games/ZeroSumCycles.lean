/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Games.RockPaperScissors
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option linter.unusedSectionVars false

/-!
# Replicator dynamics in symmetric zero-sum games: a conserved quantity and no convergence

A symmetric game is zero-sum when its payoff matrix is antisymmetric, `Aᵢⱼ = -Aⱼᵢ`: what one
individual wins in an encounter the other loses. Rock–paper–scissors with win `+1`, loss `-1`
and tie `0` (upstream `zeroSumRPS`) is the standard case.

* `expectedPayoff_antisymm`, `expectedPayoff_self_zero`: in a zero-sum symmetric game
  `u(p, q) = -u(q, p)`, so `u(x, x) = 0`.
* `klDiv_conserved`: if `x*` is an interior symmetric Nash equilibrium of a zero-sum symmetric
  game, the relative entropy `D(x* ‖ x(t))` is constant along every interior replicator
  trajectory. (For RPS upstream already has `zeroSumRPS_klDiv_conserved` and the product law
  `zeroSumRPS_product_conserved`; this is the general statement.)
* `no_convergence`: under the same hypotheses, an interior trajectory that does not start at
  `x*` does not converge to `x*` (coordinatewise, as `t → ∞`); `D(x* ‖ x(t))` stays at its
  positive initial value for all time (`klDiv_stays_positive`).
* `rps_no_convergence`: the corollary for zero-sum rock–paper–scissors.

Scope. Upstream `ReplicatorTrajectory` is a solution given as data; existence of global
interior solutions for these games is not formalised, so the theorems are properties of every
solution that exists.

Author's reading (THESIS, not proved here): when every gain is another individual's loss,
population-level play does not settle on the equilibrium it orbits; the equilibrium is a centre
of the record, not a destination.

## Reference
* J. Hofbauer & K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge
  University Press (1998). [verify: section on zero-sum games and RPS, §7.7 per upstream]
-/

open Finset Filter Topology Games.Core Games.Replicator Games.RockPaperScissors
open Unification.FeedbackBound Unification.Landauer
open scoped BigOperators

namespace Unification.Signalling.GameTheory.ZeroSumCycles

noncomputable section

variable {A : Type*} [Fintype A]

/-- DEFINITION. A symmetric game is zero-sum when its payoff matrix is antisymmetric. -/
def IsZeroSum (G : SymmetricGame A) : Prop := ∀ i j, G.payoff i j = -G.payoff j i

theorem expectedPayoff_antisymm {G : SymmetricGame A} (hG : IsZeroSum G)
    (p q : MixedStrategy A) : G.expectedPayoff p q = -G.expectedPayoff q p := by
  unfold SymmetricGame.expectedPayoff bilinearPayoff
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hG i j]
  ring

theorem expectedPayoff_self_zero {G : SymmetricGame A} (hG : IsZeroSum G)
    (x : MixedStrategy A) : G.expectedPayoff x x = 0 := by
  have := expectedPayoff_antisymm hG x x
  linarith

/-- At an interior symmetric Nash equilibrium of a zero-sum game, every strategy earns `0`
against it. -/
theorem payoff_against_interior_nash [DecidableEq A] {G : SymmetricGame A} (hG : IsZeroSum G)
    {xStar : MixedStrategy A} (hint : xStar.IsInterior) (hN : G.IsSymmetricNash xStar)
    (x : MixedStrategy A) : G.expectedPayoff x xStar = 0 := by
  have hs := (G.isSymmetricNash_iff_support xStar).mp hN
  have hrow : ∀ i, rowPayoff G.payoff i xStar = 0 := fun i => by
    rw [hs.2 i (hint i), expectedPayoff_self_zero hG]
  unfold SymmetricGame.expectedPayoff
  rw [bilinearPayoff_eq_sum_rowPayoff]
  simp [hrow]

/-- BRIDGE. In a zero-sum symmetric game with an interior symmetric Nash equilibrium `x*`,
`D(x* ‖ x(t))` is constant along every interior replicator trajectory. -/
theorem klDiv_conserved [DecidableEq A] {G : SymmetricGame A} (hG : IsZeroSum G)
    {xStar : MixedStrategy A} (hint : xStar.IsInterior) (hN : G.IsSymmetricNash xStar)
    (traj : ReplicatorTrajectory G) (t : ℝ) :
    klDiv xStar (traj.x t) = klDiv xStar (traj.x 0) := by
  have hzero : ∀ s, HasDerivAt (fun r => klDiv xStar (traj.x r)) 0 s := by
    intro s
    have h := klDiv_hasDerivAt_replicator traj xStar s
    rwa [expectedPayoff_antisymm hG xStar (traj.x s),
      payoff_against_interior_nash hG hint hN, expectedPayoff_self_zero hG, neg_zero,
      sub_zero, neg_zero] at h
  exact is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
    (fun s => (hzero s).deriv) t 0

/-- PROVED. In a zero-sum symmetric game with an interior symmetric Nash equilibrium `x*`, if
an interior replicator trajectory does not start at `x*`, then `D(x* ‖ x(t)) > 0` at every
time `t`. (By `klDiv_conserved` the value is in fact constant, equal to `D(x* ‖ x(0))`.) -/
theorem klDiv_stays_positive [DecidableEq A] {G : SymmetricGame A} (hG : IsZeroSum G)
    {xStar : MixedStrategy A} (hint : xStar.IsInterior) (hN : G.IsSymmetricNash xStar)
    (traj : ReplicatorTrajectory G) (hne : traj.x 0 ≠ xStar) (t : ℝ) :
    0 < klDiv xStar (traj.x t) := by
  rw [klDiv_conserved hG hint hN traj t]
  have habs : ∀ i, (traj.x 0).prob i = 0 → xStar.prob i = 0 :=
    fun i h => absurd h (traj.interior 0 i).ne'
  rcases (klDiv_nonneg habs).lt_or_eq with hpos | h0
  · exact hpos
  · exact absurd ((klDiv_eq_zero_iff habs).mp h0.symm).symm hne

/-- BRIDGE. In a zero-sum symmetric game with an interior symmetric Nash equilibrium `x*`,
an interior replicator trajectory that does not start at `x*` does not converge to `x*`. -/
theorem no_convergence [DecidableEq A] {G : SymmetricGame A} (hG : IsZeroSum G)
    {xStar : MixedStrategy A} (hint : xStar.IsInterior) (hN : G.IsSymmetricNash xStar)
    (traj : ReplicatorTrajectory G) (hne : traj.x 0 ≠ xStar) :
    ¬ ∀ i, Tendsto (fun t => (traj.x t).prob i) atTop (𝓝 (xStar.prob i)) := by
  intro hconv
  have hlim : Tendsto (fun t => klDiv xStar (traj.x t)) atTop (𝓝 0) := by
    have hterm : ∀ i, Tendsto (fun t => xStar.prob i * Real.log (xStar.prob i / (traj.x t).prob i))
        atTop (𝓝 (xStar.prob i * Real.log (xStar.prob i / xStar.prob i))) := by
      intro i
      have hne0 : xStar.prob i ≠ 0 := (hint i).ne'
      have hdiv := (tendsto_const_nhds (x := xStar.prob i)).div (hconv i) hne0
      have hlog := hdiv.log (by rw [div_self hne0]; norm_num)
      exact hlog.const_mul _
    have hsum := tendsto_finsetSum (Finset.univ : Finset A) fun i _ => hterm i
    have hval : ∑ i, xStar.prob i * Real.log (xStar.prob i / xStar.prob i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [div_self (hint i).ne', Real.log_one, mul_zero]
    rw [hval] at hsum
    exact hsum
  have hconst : (fun t => klDiv xStar (traj.x t)) = fun _ => klDiv xStar (traj.x 0) :=
    funext fun t => klDiv_conserved hG hint hN traj t
  rw [hconst] at hlim
  have h0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hpos := klDiv_stays_positive hG hint hN traj hne 0
  linarith

/-! ### Rock–paper–scissors -/

theorem zeroSumRPS_isZeroSum : IsZeroSum zeroSumRPS := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [zeroSumRPS, tieRPS, cyclicRPS]

theorem rpsCenter_isSymmetricNash : zeroSumRPS.IsSymmetricNash rpsCenter :=
  cyclicRPS_center_isSymmetricNash 0 1 1

/-- PROVED. In zero-sum rock–paper–scissors, every interior replicator trajectory that does
not start at `(1/3, 1/3, 1/3)` has positive relative entropy `D(center ‖ x(t))` at every time
and does not converge to it coordinatewise. (Constancy of that value is `klDiv_conserved`.) -/
theorem rps_no_convergence (traj : ReplicatorTrajectory zeroSumRPS) (hne : traj.x 0 ≠ rpsCenter) :
    (∀ t, 0 < klDiv rpsCenter (traj.x t)) ∧
      ¬ ∀ i, Tendsto (fun t => (traj.x t).prob i) atTop (𝓝 (rpsCenter.prob i)) :=
  ⟨klDiv_stays_positive zeroSumRPS_isZeroSum rpsCenter_isInterior rpsCenter_isSymmetricNash
      traj hne,
    no_convergence zeroSumRPS_isZeroSum rpsCenter_isInterior rpsCenter_isSymmetricNash traj hne⟩

end

end Unification.Signalling.GameTheory.ZeroSumCycles

#print axioms Unification.Signalling.GameTheory.ZeroSumCycles.expectedPayoff_antisymm
#print axioms Unification.Signalling.GameTheory.ZeroSumCycles.payoff_against_interior_nash
#print axioms Unification.Signalling.GameTheory.ZeroSumCycles.klDiv_conserved
#print axioms Unification.Signalling.GameTheory.ZeroSumCycles.klDiv_stays_positive
#print axioms Unification.Signalling.GameTheory.ZeroSumCycles.no_convergence
#print axioms Unification.Signalling.GameTheory.ZeroSumCycles.zeroSumRPS_isZeroSum
#print axioms Unification.Signalling.GameTheory.ZeroSumCycles.rps_no_convergence
