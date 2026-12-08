/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.ESS
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.unusedSectionVars false

/-!
# Replicator dynamics: rest points and the stability of a strict Nash equilibrium

Upstream `Games.Replicator` defines the replicator field
`ẋᵢ = xᵢ((A x)ᵢ - xᵀ A x)` (`replicatorRHS`) and interior trajectories
(`ReplicatorTrajectory`). This file proves:

* `isSymmetricNash_restPoint`: every symmetric Nash equilibrium is a rest point.
* `pure_restPoint`, `hawk_restPoint_not_nash`: the converse fails; every pure strategy is a
  rest point, and in Hawk–Dove with `0 < V < C` pure Hawk is a rest point that is not Nash.
* `interior_restPoint_isSymmetricNash`: an interior rest point is a symmetric Nash
  equilibrium.
* `strictNash_asymptoticallyStable`: in a two-strategy game in which strategy `0` is a strict
  Nash equilibrium, `0` is asymptotically stable for interior trajectories: for every `ε > 0`
  there is `η > 0` such that every interior trajectory starting with weight below `η` on
  strategy `1` keeps that weight below `ε` for all later times and the weight tends to `0`.
* `logisticTrajectory`: a concrete interior trajectory (closed-form logistic solution) for a
  game in which strategy `0` earns `1` and strategy `1` earns `0`, so the class of
  trajectories quantified over is not empty.

Scope. Upstream does not prove that the replicator equation has a solution from every
interior initial point; the stability theorem quantifies over the trajectories that exist.
The general `n`-strategy statement (strict Nash ⇒ asymptotically stable, e.g. Hofbauer &
Sigmund 1998, Weibull 1995) is not formalised.

## References
* P. D. Taylor & L. B. Jonker, *Evolutionary stable strategies and game dynamics*,
  Math. Biosci. 40 (1978), 145–156.
* J. Hofbauer & K. Sigmund, *Evolutionary Games and Population Dynamics*, Cambridge
  University Press (1998). [verify: the folk theorem of evolutionary game theory, Ch. 7]
-/

open Finset Filter Topology Set Games.Core Games.Replicator Unification.Landauer
open Unification.Signalling.GameTheory.ESS
open scoped BigOperators

namespace Unification.Signalling.GameTheory.ReplicatorStability

noncomputable section

variable {A : Type*} [Fintype A]

/-- DEFINITION. `x` is a rest point of the replicator field. -/
def IsRestPoint (G : SymmetricGame A) (x : MixedStrategy A) : Prop :=
  ∀ i, replicatorRHS G x i = 0

/-- BRIDGE. Every symmetric Nash equilibrium is a rest point of the replicator dynamics. -/
theorem isSymmetricNash_restPoint [DecidableEq A] {G : SymmetricGame A} {x : MixedStrategy A}
    (h : G.IsSymmetricNash x) : IsRestPoint G x := by
  have hs := (G.isSymmetricNash_iff_support x).mp h
  intro i
  unfold replicatorRHS
  rcases (x.nonneg i).lt_or_eq with hpos | hzero
  · rw [hs.2 i hpos, sub_self, mul_zero]
  · rw [← hzero, zero_mul]

/-- BRIDGE. Every pure strategy is a rest point. -/
theorem pure_restPoint [DecidableEq A] (G : SymmetricGame A) (a : A) :
    IsRestPoint G (MixedStrategy.pure a) := by
  intro i
  unfold replicatorRHS
  by_cases hi : i = a
  · subst hi
    have : G.expectedPayoff (MixedStrategy.pure i) (MixedStrategy.pure i) =
        rowPayoff G.payoff i (MixedStrategy.pure i) := by
      unfold SymmetricGame.expectedPayoff
      rw [bilinearPayoff_pure_left]
    rw [this, sub_self, mul_zero]
  · simp [MixedStrategy.pure, ProbDist.pointMass, hi]

/-- PROVED. The converse of `isSymmetricNash_restPoint` fails: in Hawk–Dove with
`0 < V < C`, pure Hawk is a rest point and not a symmetric Nash equilibrium. -/
theorem hawk_restPoint_not_nash {V C : ℝ} (hV : 0 < V) (hVC : V < C) :
    IsRestPoint (hawkDove V C) (MixedStrategy.pure 0) ∧
      ¬ (hawkDove V C).IsSymmetricNash (MixedStrategy.pure 0) := by
  refine ⟨pure_restPoint _ 0, fun h => ?_⟩
  have := (hawkDove_isSymmetricNash_iff hV hVC _).mp h
  have h0 := congrArg (fun p : MixedStrategy (Fin 2) => p.prob 0) this
  simp only [mixedHawk_prob] at h0
  have h1 : (MixedStrategy.pure (0 : Fin 2)).prob 0 = 1 := by
    simp [MixedStrategy.pure, ProbDist.pointMass]
  rw [h1] at h0
  have : V / C < 1 := (div_lt_one (hV.trans hVC)).mpr hVC
  linarith

/-- BRIDGE. An interior rest point is a symmetric Nash equilibrium. -/
theorem interior_restPoint_isSymmetricNash [DecidableEq A] {G : SymmetricGame A}
    {x : MixedStrategy A} (hint : x.IsInterior) (hr : IsRestPoint G x) :
    G.IsSymmetricNash x := by
  have heq : ∀ i, rowPayoff G.payoff i x = G.expectedPayoff x x := by
    intro i
    have := hr i
    unfold replicatorRHS at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hint i).ne'
    · linarith
  rw [G.isSymmetricNash_iff_support]
  exact ⟨fun i => (heq i).le, fun i _ => heq i⟩

/-! ### Two strategies -/

/-- In a two-strategy game, the replicator field on strategy `1`, in `y = x₁`:
`ẏ = y (1 - y) (-(1 - y) a + y d)` with `a = A₀₀ - A₁₀` and `d = A₁₁ - A₀₁`. -/
theorem replicatorRHS_one_fin2 (G : SymmetricGame (Fin 2)) (x : MixedStrategy (Fin 2)) :
    replicatorRHS G x 1 =
      x.prob 1 * (1 - x.prob 1) *
        (-(1 - x.prob 1) * (G.payoff 0 0 - G.payoff 1 0) +
          x.prob 1 * (G.payoff 1 1 - G.payoff 0 1)) := by
  have hx0 : x.prob 0 = 1 - x.prob 1 := by
    have := x.sum_eq_one; rw [Fin.sum_univ_two] at this; linarith
  unfold replicatorRHS rowPayoff
  rw [expectedPayoff_fin2, Fin.sum_univ_two, hx0]
  ring

/-- BRIDGE. If strategy `0` is a strict Nash equilibrium of a two-strategy symmetric game
(`A₁₀ < A₀₀`), it is asymptotically stable for interior replicator trajectories: for every
`ε > 0` there is `η > 0` such that every trajectory with `x₁(0) < η` has `x₁(t) < ε` for all
`t ≥ 0` and `x₁(t) → 0`. -/
theorem strictNash_asymptoticallyStable (G : SymmetricGame (Fin 2))
    (hstrict : G.payoff 1 0 < G.payoff 0 0) :
    ∀ ε > 0, ∃ η > 0, ∀ traj : ReplicatorTrajectory G, (traj.x 0).prob 1 < η →
      (∀ t, 0 ≤ t → (traj.x t).prob 1 < ε) ∧
        Tendsto (fun t => (traj.x t).prob 1) atTop (𝓝 0) := by
  set a := G.payoff 0 0 - G.payoff 1 0 with ha_def
  set d := G.payoff 1 1 - G.payoff 0 1 with hd_def
  have ha : 0 < a := by linarith
  set η₀ := min (1 / 2) (a / (4 * (|d| + 1))) with hη₀
  have hη₀pos : 0 < η₀ := lt_min (by norm_num) (div_pos ha (by positivity))
  -- On `0 < y ≤ η₀`, the bracket is at most `-a/4`.
  have hbracket : ∀ y : ℝ, 0 ≤ y → y ≤ η₀ → -(1 - y) * a + y * d ≤ -(a / 4) := by
    intro y hy0 hyη
    have hy12 : y ≤ 1 / 2 := le_trans hyη (min_le_left _ _)
    have hyd : y * (|d| + 1) ≤ a / 4 := by
      have := le_trans hyη (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    have : y * d ≤ y * |d| := mul_le_mul_of_nonneg_left (le_abs_self d) hy0
    nlinarith
  intro ε hε
  refine ⟨min η₀ ε, lt_min hη₀pos hε, fun traj h0 => ?_⟩
  set y : ℝ → ℝ := fun t => (traj.x t).prob 1 with hy_def
  have hy0pos : ∀ t, 0 < y t := fun t => traj.interior t 1
  have hy1 : ∀ t, y t < 1 := by
    intro t
    have := traj.interior t 0
    have hs := (traj.x t).sum_eq_one
    rw [Fin.sum_univ_two] at hs
    simp only [y]
    linarith
  have hderiv : ∀ t, HasDerivAt y
      (y t * (1 - y t) * (-(1 - y t) * a + y t * d)) t := by
    intro t
    have := traj.ode t 1
    rw [replicatorRHS_one_fin2] at this
    exact this
  have hcont : Continuous y := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hstart : y 0 < η₀ := lt_of_lt_of_le h0 (min_le_left _ _)
  -- Step 1: `y t ≤ y 0` for every `t ≥ 0`.
  have hstay : ∀ t, 0 ≤ t → y t ≤ y 0 := by
    intro t ht
    have := image_le_of_deriv_right_lt_deriv_boundary (a := 0) (b := t) (f := y)
      (B := fun _ => y 0) (B' := fun _ => 0) hcont.continuousOn
      (fun s _ => (hderiv s).hasDerivWithinAt) le_rfl (fun _ => hasDerivAt_const _ _)
      (fun s _ hs => by
        rw [hs]
        have hb := hbracket (y 0) (hy0pos 0).le hstart.le
        have hpos : 0 < y 0 * (1 - y 0) := mul_pos (hy0pos 0) (by linarith [hy1 0])
        nlinarith)
    exact this ⟨ht, le_rfl⟩
  refine ⟨fun t ht => lt_of_le_of_lt (hstay t ht) (lt_of_lt_of_le h0 (min_le_right _ _)), ?_⟩
  -- Step 2: exponential decay, `y t ≤ y 0 · exp (-(a/8) t)`.
  set c := a / 8 with hc_def
  have hc : 0 < c := by positivity
  set g : ℝ → ℝ := fun t => y t * Real.exp (c * t) with hg_def
  have hgderiv : ∀ t, HasDerivAt g
      (y t * (1 - y t) * (-(1 - y t) * a + y t * d) * Real.exp (c * t) +
        y t * (Real.exp (c * t) * c)) t := by
    intro t
    have he : HasDerivAt (fun s => Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      have := ((hasDerivAt_id t).const_mul c).exp
      simpa using this
    exact (hderiv t).mul he
  have hgcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hgderiv t).continuousAt
  have hdecay : ∀ t, 0 ≤ t → g t ≤ g 0 := by
    intro t ht
    have := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t) (f := g)
      (B := fun _ => g 0) (B' := fun _ => 0) hgcont.continuousOn
      (fun s _ => (hgderiv s).hasDerivWithinAt) le_rfl continuousOn_const
      (fun _ _ => (hasDerivAt_const _ _).hasDerivWithinAt)
      (fun s hs => by
        have hs0 : 0 ≤ s := hs.1
        have hys := hstay s hs0
        have hb := hbracket (y s) (hy0pos s).le (hys.trans hstart.le)
        have hy12 : y s ≤ 1 / 2 := le_trans (hys.trans hstart.le) (min_le_left _ _)
        have hE : 0 < Real.exp (c * s) := Real.exp_pos _
        have hys0 := hy0pos s
        -- `y(1-y)(bracket) + c y ≤ y ((1/2)(-a/4) + a/8) = 0`.
        have hinner : y s * (1 - y s) * (-(1 - y s) * a + y s * d) + y s * c ≤ 0 := by
          have h1 : (1 - y s) * (-(1 - y s) * a + y s * d) ≤ (1 / 2) * (-(a / 4)) := by
            have h1y : 1 / 2 ≤ 1 - y s := by linarith
            have hbn : -(1 - y s) * a + y s * d ≤ 0 := by linarith
            nlinarith
          have : y s * ((1 - y s) * (-(1 - y s) * a + y s * d) + c) ≤ 0 := by
            apply mul_nonpos_of_nonneg_of_nonpos hys0.le
            simp only [c]
            linarith
          nlinarith
        have : (y s * (1 - y s) * (-(1 - y s) * a + y s * d) + y s * c) * Real.exp (c * s) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hinner hE.le
        nlinarith)
    exact this ⟨ht, le_rfl⟩
  have hupper : ∀ t, 0 ≤ t → y t ≤ y 0 * Real.exp (-(c * t)) := by
    intro t ht
    have := hdecay t ht
    simp only [g, mul_zero, Real.exp_zero, mul_one] at this
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact this
  have hlim : Tendsto (fun t => y 0 * Real.exp (-(c * t))) atTop (𝓝 0) := by
    have : Tendsto (fun t => -(c * t)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul (y 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun t => (hy0pos t).le
  · filter_upwards [eventually_ge_atTop 0] with t ht using hupper t ht

/-! ### A concrete trajectory -/

/-- The game in which strategy `0` always earns `1` and strategy `1` always earns `0`. -/
def constantAdvantage : SymmetricGame (Fin 2) where
  payoff i _ := if i = 0 then 1 else 0

/-- Logistic weight on strategy `1`: `y(t) = 1 / (1 + exp t)`. -/
def logistic (t : ℝ) : ℝ := 1 / (1 + Real.exp t)

theorem logistic_pos (t : ℝ) : 0 < logistic t := by
  unfold logistic; positivity

theorem logistic_lt_one (t : ℝ) : logistic t < 1 := by
  unfold logistic
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos t]

theorem logistic_hasDerivAt (t : ℝ) :
    HasDerivAt logistic (-(logistic t * (1 - logistic t))) t := by
  have h1 : HasDerivAt (fun s => 1 + Real.exp s) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  have h2 := h1.inv (by positivity : (1 + Real.exp t) ≠ 0)
  unfold logistic
  simp only [one_div]
  convert h2 using 1
  have hne : (1 + Real.exp t) ≠ 0 := by positivity
  field_simp
  ring

/-- ILLUSTRATION (existence witness). `x(t) = (1 - y(t), y(t))` with `y` logistic is an
interior replicator trajectory of `constantAdvantage`. -/
def logisticTrajectory : ReplicatorTrajectory constantAdvantage where
  x t := MixedStrategy.bernoulli (1 - logistic t) (by linarith [logistic_lt_one t])
    (by linarith [logistic_pos t])
  interior t i := by
    fin_cases i
    · simp [MixedStrategy.bernoulli]; linarith [logistic_lt_one t]
    · simp [MixedStrategy.bernoulli]; exact logistic_pos t
  ode t i := by
    have hrow : ∀ (x : MixedStrategy (Fin 2)) (j : Fin 2),
        rowPayoff constantAdvantage.payoff j x = if j = 0 then 1 else 0 := by
      intro x j
      unfold rowPayoff constantAdvantage
      split_ifs with hj <;> simp [hj, x.sum_eq_one]
    fin_cases i
    · simp only [MixedStrategy.bernoulli, Fin.zero_eta, Fin.isValue, ↓reduceIte]
      have := (logistic_hasDerivAt t).const_sub 1
      convert this using 1
      unfold replicatorRHS
      rw [hrow, expectedPayoff_fin2]
      simp [constantAdvantage]
      ring
    · simp only [MixedStrategy.bernoulli, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
        sub_sub_cancel]
      convert logistic_hasDerivAt t using 1
      unfold replicatorRHS
      rw [hrow, expectedPayoff_fin2]
      simp [constantAdvantage]
      ring

/-- ILLUSTRATION. `constantAdvantage` satisfies the hypothesis of
`strictNash_asymptoticallyStable`, and along `logisticTrajectory` the weight on strategy `1`
tends to `0`. -/
theorem logistic_converges :
    constantAdvantage.payoff 1 0 < constantAdvantage.payoff 0 0 ∧
      Tendsto (fun t => (logisticTrajectory.x t).prob 1) atTop (𝓝 0) := by
  refine ⟨by simp [constantAdvantage], ?_⟩
  have : (fun t => (logisticTrajectory.x t).prob 1) = logistic := by
    funext t
    simp [logisticTrajectory, MixedStrategy.bernoulli]
  rw [this]
  unfold logistic
  have : Tendsto (fun t => 1 + Real.exp t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ Real.tendsto_exp_atTop
  simp only [one_div]
  exact this.inv_tendsto_atTop

/-- DEFINITION. The time shift of a trajectory, packaged as a trajectory (the replicator
equation is autonomous). -/
def shiftTrajectory {G : SymmetricGame A} (traj : ReplicatorTrajectory G) (τ : ℝ) :
    ReplicatorTrajectory G where
  x t := traj.x (t + τ)
  interior t i := traj.interior (t + τ) i
  ode t i := (traj.ode (t + τ) i).comp_add_const t τ

/-- PROVED (non-vacuity of `strictNash_asymptoticallyStable` for one game). For every
`η > 0` the game `constantAdvantage`, which meets the strict-Nash hypothesis, has an interior
replicator trajectory starting with weight below `η` on strategy `1`. Existence of
trajectories for a general game is not proved. -/
theorem strictNash_hypothesis_met :
    constantAdvantage.payoff 1 0 < constantAdvantage.payoff 0 0 ∧
      ∀ η > 0, ∃ traj : ReplicatorTrajectory constantAdvantage, (traj.x 0).prob 1 < η := by
  refine ⟨by simp [constantAdvantage], fun η hη => ⟨shiftTrajectory logisticTrajectory (1 / η), ?_⟩⟩
  have hval : ((shiftTrajectory logisticTrajectory (1 / η)).x 0).prob 1 = logistic (1 / η) := by
    simp [shiftTrajectory, logisticTrajectory, MixedStrategy.bernoulli]
  rw [hval]
  unfold logistic
  have hexp : 1 / η + 1 ≤ Real.exp (1 / η) := by
    have := Real.add_one_le_exp (1 / η)
    linarith
  have hpos : 0 < 1 + Real.exp (1 / η) := by positivity
  rw [div_lt_iff₀ hpos]
  have : 1 < η * (1 / η + 1) := by
    rw [mul_add, mul_one_div_cancel hη.ne']
    linarith
  nlinarith

end

end Unification.Signalling.GameTheory.ReplicatorStability

#print axioms Unification.Signalling.GameTheory.ReplicatorStability.isSymmetricNash_restPoint
#print axioms Unification.Signalling.GameTheory.ReplicatorStability.pure_restPoint
#print axioms Unification.Signalling.GameTheory.ReplicatorStability.hawk_restPoint_not_nash
#print axioms Unification.Signalling.GameTheory.ReplicatorStability.interior_restPoint_isSymmetricNash
#print axioms Unification.Signalling.GameTheory.ReplicatorStability.replicatorRHS_one_fin2
#print axioms Unification.Signalling.GameTheory.ReplicatorStability.strictNash_asymptoticallyStable
#print axioms Unification.Signalling.GameTheory.ReplicatorStability.logistic_hasDerivAt
#print axioms Unification.Signalling.GameTheory.ReplicatorStability.logisticTrajectory
#print axioms Unification.Signalling.GameTheory.ReplicatorStability.logistic_converges
#print axioms Unification.Signalling.GameTheory.ReplicatorStability.shiftTrajectory
#print axioms Unification.Signalling.GameTheory.ReplicatorStability.strictNash_hypothesis_met
