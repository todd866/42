/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bullshit Jobs: Accounting Wedge and Stipulated Arms-Race Model

Our formalisation of two narrow structural mechanisms from David Graeber, *Bullshit Jobs:
A Theory* (Simon & Schuster, 2018). Much of the book consists of qualitative taxonomy,
first-person testimony, and empirical/sociological critique that does not formalise beyond
definitions and simple payoff illustrations; we state that boundary explicitly here.

## Verified Conceptual Sources (Graeber 2018)

The book states these ideas qualitatively in prose; the payoff accounting structure
`RoleProfile` and the 2×2 Prisoner's Dilemma matrix `GoonArmsRace` below are **our
stipulated models**, not formal game matrices appearing on those pages:

* **Final Working Definition** (Ch. 2, p. 37): *"a bullshit job is a form of paid employment
  that is so completely pointless, unnecessary, or pernicious that even the employee cannot
  justify its existence even though, as part of the conditions of employment, the employee
  feels obliged to pretend that this is not the case."*
* **Five-part typology** (Ch. 2, p. 27): *"flunkies, goons, duct tapers, box tickers, and
  taskmasters."*
* **Managerial feudalism** (Ch. 5, p. 188): *"Managerialism has become the pretext for
  creating a new covert form of feudalism, where wealth and position are allocated not on
  economic but political grounds..."*

## Declarations and Epistemic Roles

* `RoleProfile`, `RoleProfile.IsSignalOnly`, `RoleProfile.employerPrivatePayoff`,
  `RoleProfile.realSocialSurplus` (`DEFINITION`): linear payoff decomposition separating real
  productive output from private positional/status rent.
* `RoleProfile.signal_only_role_privately_rational_socially_wasteful` (`ILLUSTRATION` /
  `CONDITIONAL` on `RoleProfile`): under our linear accounting definitions, whenever
  `prodOutput ≤ 0`, `wage < prodOutput + signalRent`, and `0 < effortDisutility + pretenseCost`,
  employer private payoff is strictly positive while real social surplus is strictly negative.
* `GoonArmsRace` (`NAMED PREMISE` / `DEFINITION`): our stipulated symmetric 2×2 arms-race
  payoff matrix with `0 < cost < gain`, motivated by Graeber's qualitative description of
  *"goons"* (p. 27).
* `GoonArmsRace.goon_arms_race_prisoners_dilemma` (`CONDITIONAL` on `GoonArmsRace`): mutual
  hiring is strictly dominant yet Pareto-inferior to mutual non-hiring, with social surplus
  `-2 * cost < 0`.
* `BoxTickerAction`, `BullshitRoleType` (`DEFINITION` only): structural definitions of
  compliance-readout decoupling and Graeber's five-part taxonomy (p. 27); neither is presented
  as a proved theorem.
-/

namespace FortyTwo.GraeberWengrow.BullshitJobs

noncomputable section

open FortyTwo.Primitives

/-! ## Section 1: Productive Output Versus Private Positional Rent (Accounting Illustration) -/

/-- **DEFINITION:** Linear payoff decomposition of a paid role:
* `prodOutput`: real material/care/social value produced,
* `signalRent`: private positional/status payoff captured by the employer/patron,
* `wage`: compensation paid to the worker,
* `effortDisutility`: real opportunity/effort cost of the worker's time,
* `pretenseCost`: psychological/moral disutility of maintaining pretense. -/
structure RoleProfile where
  prodOutput : ℝ
  signalRent : ℝ
  wage : ℝ
  effortDisutility : ℝ
  pretenseCost : ℝ

namespace RoleProfile

/-- **DEFINITION:** A role with nonpositive productive output (`prodOutput ≤ 0`) and strictly
positive private employer rent (`0 < signalRent`). -/
def IsSignalOnly (r : RoleProfile) : Prop :=
  r.prodOutput ≤ 0 ∧ 0 < r.signalRent

/-- Employer's private net payoff from maintaining the role. -/
def employerPrivatePayoff (r : RoleProfile) : ℝ :=
  r.prodOutput + r.signalRent - r.wage

/-- Real social surplus created by the role (excluding purely positional rent transfers). -/
def realSocialSurplus (r : RoleProfile) : ℝ :=
  r.prodOutput - r.effortDisutility - r.pretenseCost

/-- **ILLUSTRATION / CONDITIONAL (Private-vs-social accounting wedge under `RoleProfile`):**
when `prodOutput ≤ 0`, `wage < prodOutput + signalRent`, and
`0 < effortDisutility + pretenseCost`, employer private payoff is strictly positive while
real social surplus is strictly negative. (Note: the private-profitability condition is
`wage < prodOutput + signalRent`; for `prodOutput = 0` this simplifies to `wage < signalRent`.) -/
theorem signal_only_role_privately_rational_socially_wasteful (r : RoleProfile)
    (hsig : r.IsSignalOnly)
    (hrent : r.wage < r.prodOutput + r.signalRent)
    (hdis : 0 < r.effortDisutility + r.pretenseCost) :
    0 < r.employerPrivatePayoff ∧ r.realSocialSurplus < 0 := by
  unfold employerPrivatePayoff realSocialSurplus
  exact ⟨by linarith, by linarith [hsig.1]⟩

end RoleProfile

/-! ## Section 2: Stipulated Adversarial Arms-Race Model ("Goons") -/

/-- **NAMED PREMISE (`GoonArmsRace`):** Our stipulated symmetric 2×2 game modelling
Graeber's qualitative category of *"goons"* (Ch. 2, p. 27 — roles existing only because
rivals employ counterparts). The Prisoner's Dilemma payoff structure is stipulated via
`0 < cost < gain`, not derived from p. 27:
* `gain`: competitive transfer captured if one organisation hires while the rival does not,
* `cost`: real resource cost of employing the role (`0 < cost < gain`). -/
structure GoonArmsRace where
  gain : ℝ
  cost : ℝ
  cost_pos : 0 < cost
  cost_lt_gain : cost < gain

namespace GoonArmsRace

/-- Symmetric payoff to Player 1 given `(hireSelf, hireRival)`. -/
def payoff (g : GoonArmsRace) (hireSelf hireRival : Bool) : ℝ :=
  match hireSelf, hireRival with
  | false, false => 0
  | true,  false => g.gain - g.cost
  | false, true  => -g.gain
  | true,  true  => -g.cost

/-- Combined social surplus of the two organisations. -/
def totalSurplus (g : GoonArmsRace) (h₁ h₂ : Bool) : ℝ :=
  g.payoff h₁ h₂ + g.payoff h₂ h₁

/-- **CONDITIONAL (Prisoner's Dilemma under `GoonArmsRace`):**
1. Hiring (`true`) strictly dominates not hiring (`false`) regardless of the rival's choice.
2. Yet `(true, true)` yields strictly lower payoff than `(false, false)` for both players,
   and combined surplus is `-(2 * g.cost) < 0`. -/
theorem goon_arms_race_prisoners_dilemma (g : GoonArmsRace) :
    (∀ rival : Bool, g.payoff false rival < g.payoff true rival) ∧
      g.payoff true true < g.payoff false false ∧
      g.totalSurplus true true = -(2 * g.cost) ∧
      g.totalSurplus true true < g.totalSurplus false false := by
  refine ⟨fun rival => ?_, ?_, ?_, ?_⟩
  · cases rival <;> simp [payoff] <;> linarith [g.cost_lt_gain]
  · unfold payoff
    linarith [g.cost_pos]
  · unfold totalSurplus payoff
    ring
  · unfold totalSurplus payoff
    linarith [g.cost_pos]

end GoonArmsRace

/-! ## Section 3: Taxonomy Definitions Only (Not Theorems) -/

/-- **DEFINITION:** A compliance-theatre action (`"box ticker"`) alters a readout `audit`
while leaving the underlying whole evaluation `wholeVal` invariant. Recorded purely as a
definition; restating its fields is not a theorem. -/
structure BoxTickerAction (Ω AuditVal WholeVal : Type*) where
  audit : Ω → AuditVal
  wholeVal : Ω → WholeVal
  tick : Ω → Ω
  preserves_whole : ∀ ω, wholeVal (tick ω) = wholeVal ω
  changes_audit : ∃ ω, audit (tick ω) ≠ audit ω

/-- **DEFINITION:** Graeber's five-category taxonomy of bullshit jobs (Ch. 2, p. 27).
Recorded solely as an inductive definition; counting its constructors is not a theorem. -/
inductive BullshitRoleType : Type
  | flunky
  | goon
  | ductTaper
  | boxTicker
  | taskmaster
  deriving DecidableEq, Repr

/-! ## Epistemic Status Tag -/

/-- Estimating the empirical prevalence of bullshit jobs in contemporary labour markets
(e.g. YouGov survey percentages cited in Graeber 2018) is an empirical claim outside pure
mathematics (`ClaimStatus.conjecture`). -/
def bullshitJobsEmpiricalStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.BullshitJobs
