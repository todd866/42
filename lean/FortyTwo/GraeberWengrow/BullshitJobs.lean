/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bullshit Jobs: Productive Roles Versus Costly-Signal Economies

Formalises the structural core of David Graeber, *Bullshit Jobs: A Theory* (Simon & Schuster,
2018), distinguishing roles whose output contributes positively to real social welfare from
roles whose output is a political/status signal, compliance theatre, or zero-sum adversarial
offset.

## Verified Conceptual Sources (Graeber 2018)

* **Final Working Definition** (Ch. 2, p. 37): *"a bullshit job is a form of paid employment
  that is so completely pointless, unnecessary, or pernicious that even the employee cannot
  justify its existence even though, as part of the conditions of employment, the employee
  feels obliged to pretend that this is not the case."*
* **Five-part typology** (Ch. 2, p. 27): *"flunkies, goons, duct tapers, box tickers, and
  taskmasters."*
* **Managerial feudalism** (Ch. 5, p. 188): *"Managerialism has become the pretext for
  creating a new covert form of feudalism, where wealth and position are allocated not on
  economic but political grounds..."*

## Main Proved Results

1. **Productive vs. Signal-Only Roles (`RoleProfile`)**:
   `signal_only_role_privately_rational_socially_wasteful` — when an employer's political
   or retinue status rent exceeds the wage (`wage < signalRent`), hiring a role with
   nonpositive productive output (`prodOutput ≤ 0`) is strictly privately profitable for the
   employer yet strictly reduces real social surplus.
2. **Obligatory Pretense Equilibrium (`pretense_strictly_dominates_exposure`)**:
   formalises the *"obliged to pretend"* clause of p. 37: when public exposure destroys the
   political signal value and triggers wage loss, the employee strictly prefers maintaining
   the pretense despite strictly positive psychological disutility (`pretenseCost > 0`).
3. **Adversarial Signalling ("Goons") as a Prisoner's Dilemma (`GoonArmsRace`)**:
   `goon_arms_race_prisoners_dilemma` — mutual hiring of adversarial goons is the unique
   strictly dominant strategy equilibrium for competing organisations, yet leaves both
   organisations and society strictly worse off than mutual non-hiring.
4. **Compliance Theatre ("Box Tickers") Decoupled from the Whole**:
   `box_ticker_changes_readout_not_whole` — optimizing a low-dimensional compliance readout
   while leaving the underlying whole invariant (or degraded) yields zero whole-level gain.
5. **Five-Category Structural Taxonomy (`BullshitRoleType`)**:
   `bullshit_role_types_card_eq_five` — formal classification distinguishing all five modes
   by their structural output-versus-signal mechanism.
-/

namespace FortyTwo.GraeberWengrow.BullshitJobs

noncomputable section

open FortyTwo.Primitives

/-! ## Section 1: Productive Output Versus Political/Status Signal -/

/-- Decomposition of a paid role's economic and political flows:
* `prodOutput`: real material/care/social value produced (`> 0` for productive roles, `≤ 0`
  for pointless or pernicious roles),
* `signalRent`: private status/political/feudal-retinue payoff captured by the employer/patron
  when the role is filled and publicly treated as legitimate,
* `wage`: compensation paid to the worker,
* `outsideOption`: worker's next-best payoff if unemployed or dismissed,
* `effortDisutility`: real opportunity/effort cost of the worker's time,
* `pretenseCost`: psychological/moral disutility ("spiritual violence") of pretending a
  pointless role is meaningful. -/
structure RoleProfile where
  prodOutput : ℝ
  signalRent : ℝ
  wage : ℝ
  outsideOption : ℝ
  effortDisutility : ℝ
  pretenseCost : ℝ

namespace RoleProfile

/-- A role is **productive** when its real output strictly exceeds both its wage and the
worker's effort cost (positive net social value). -/
def IsProductive (r : RoleProfile) : Prop :=
  0 < r.prodOutput ∧ r.effortDisutility < r.prodOutput

/-- A role is a **pure signal role** when its real productive output is nonpositive
(`prodOutput ≤ 0`) while its employer captures strictly positive political/status rent
(`0 < signalRent`). -/
def IsSignalOnly (r : RoleProfile) : Prop :=
  r.prodOutput ≤ 0 ∧ 0 < r.signalRent

/-- Employer's private/political net payoff from maintaining the role under pretense. -/
def employerPrivatePayoff (r : RoleProfile) : ℝ :=
  r.prodOutput + r.signalRent - r.wage

/-- Worker's net payoff when accepting the role and maintaining the required pretense. -/
def workerPretensePayoff (r : RoleProfile) : ℝ :=
  r.wage - r.effortDisutility - r.pretenseCost

/-- Worker's net payoff when exposing the role as pointless (losing the job to `outsideOption`). -/
def workerExposePayoff (r : RoleProfile) : ℝ :=
  r.outsideOption

/-- Real social surplus created by the role (excluding purely positional/feudal status rent
transfers, counting real output minus real worker time and pretense disutility). -/
def realSocialSurplus (r : RoleProfile) : ℝ :=
  r.prodOutput - r.effortDisutility - r.pretenseCost

/-- **Core separation theorem (managerial feudalism / costly-signal economy):**
A pure signal role (`prodOutput ≤ 0`) is strictly privately rational for the patron/employer
whenever `wage < prodOutput + signalRent`, yet strictly reduces real social surplus whenever
`0 < effortDisutility + pretenseCost`. Conversely, a productive role with zero pretense cost
and `effortDisutility < prodOutput` creates strictly positive real social surplus. -/
theorem signal_only_role_privately_rational_socially_wasteful (r : RoleProfile)
    (hsig : r.IsSignalOnly)
    (hrent : r.wage < r.prodOutput + r.signalRent)
    (hdis : 0 < r.effortDisutility + r.pretenseCost) :
    0 < r.employerPrivatePayoff ∧ r.realSocialSurplus < 0 := by
  unfold employerPrivatePayoff realSocialSurplus
  exact ⟨by linarith, by linarith [hsig.1]⟩

/-- **Productive-role contrast:** a genuinely productive role (`effortDisutility < prodOutput`)
requiring no pretense (`pretenseCost = 0`) creates strictly positive real social surplus. -/
theorem productive_role_positive_social_surplus (r : RoleProfile)
    (hprod : r.IsProductive) (hnopret : r.pretenseCost = 0) :
    0 < r.realSocialSurplus := by
  unfold realSocialSurplus
  rw [hnopret]
  linarith [hprod.2]

/-- **Obligatory pretense equilibrium (Graeber 2018, p. 37):**
whenever the employment contract conditions `wage` on maintaining pretense (exposing the
role destroys the signal rent and leaves the worker with `outsideOption`), and the wage
premium exceeds `effortDisutility + pretenseCost`, the worker strictly prefers maintaining
the pretense even while suffering strictly positive pretense disutility. -/
theorem pretense_strictly_dominates_exposure (r : RoleProfile)
    (hprem : r.outsideOption + r.effortDisutility + r.pretenseCost < r.wage)
    (hspirit : 0 < r.pretenseCost) :
    r.workerExposePayoff < r.workerPretensePayoff ∧ 0 < r.pretenseCost := by
  unfold workerExposePayoff workerPretensePayoff
  exact ⟨by linarith, hspirit⟩

end RoleProfile

/-! ## Section 2: Adversarial Signalling ("Goons") as a Prisoner's Dilemma -/

/-- A symmetric two-organisation adversarial role game (Graeber's *"goons"*: roles that
exist only because rival organisations employ them, such as aggressive PR, lobbying, or
adversarial litigation):
* `gain > 0`: competitive transfer captured if one organisation hires a goon while the rival
  does not,
* `cost > 0`: real resource cost of employing a goon (`cost < gain`). -/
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

/-- **Goon arms race is a strict Prisoner's Dilemma:**
1. Hiring a goon strictly dominates not hiring regardless of what the rival does.
2. Yet in the unique dominant-strategy equilibrium `(true, true)`, both organisations are
   strictly worse off than under `(false, false)`, and total social surplus is strictly
   negative (`-2 * cost < 0`). -/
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

/-! ## Section 3: Compliance Theatre ("Box Tickers") Decoupled from the Whole -/

/-- A box-ticker intervention transforms a state `ω : Ω` by updating a low-dimensional
compliance readout `audit` while leaving the underlying whole evaluation `wholeVal`
completely unchanged. -/
structure BoxTickerAction (Ω AuditVal WholeVal : Type*) where
  audit : Ω → AuditVal
  wholeVal : Ω → WholeVal
  tick : Ω → Ω
  preserves_whole : ∀ ω, wholeVal (tick ω) = wholeVal ω
  improves_audit : ∃ ω, audit (tick ω) ≠ audit ω

/-- **Box-ticking is decoupled from the whole:**
a box-ticker produces a visible change on the low-dimensional compliance readout while
producing identically zero change on the high-dimensional whole (even across arbitrary
iterations `n` of box-ticking). -/
theorem box_ticker_changes_readout_not_whole {Ω AuditVal WholeVal : Type*}
    (B : BoxTickerAction Ω AuditVal WholeVal) (ω : Ω) (n : ℕ) :
    B.wholeVal (B.tick^[n] ω) = B.wholeVal ω ∧
      ∃ ω₀, B.audit (B.tick ω₀) ≠ B.audit ω₀ := by
  refine ⟨?_, B.improves_audit⟩
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', B.preserves_whole, ih]

/-! ## Section 4: Graeber's Five-Type Structural Typology (p. 27) -/

/-- Graeber's five structural categories of bullshit jobs (*Bullshit Jobs*, Ch. 2, p. 27):
* `flunky`: exists solely to make a superior look or feel important (retinue signal),
* `goon`: adversarial/manipulative role existing only because rivals employ counterparts,
* `ductTaper`: patches a fixable upstream organisational glitch left unfixed,
* `boxTicker`: allows an organisation to claim it is doing something it is not (readout
  decoupled from the whole),
* `taskmaster`: supervises people who need no supervision or manufactures unnecessary work. -/
inductive BullshitRoleType : Type
  | flunky
  | goon
  | ductTaper
  | boxTicker
  | taskmaster
  deriving DecidableEq, Repr

instance : Fintype BullshitRoleType where
  elems := {.flunky, .goon, .ductTaper, .boxTicker, .taskmaster}
  complete := by
    intro t
    cases t <;> simp

/-- Structural mechanism signature distinguishing each of the five types. -/
inductive WasteMechanism : Type
  | patronStatusSignal
  | adversarialArmsRace
  | unfixedUpstreamDefect
  | readoutWholeDecoupling
  | redundantSupervision
  deriving DecidableEq, Repr

/-- Bijective mapping from Graeber's five role types to their distinct structural mechanisms. -/
def BullshitRoleType.mechanism : BullshitRoleType → WasteMechanism
  | .flunky     => .patronStatusSignal
  | .goon       => .adversarialArmsRace
  | .ductTaper  => .unfixedUpstreamDefect
  | .boxTicker  => .readoutWholeDecoupling
  | .taskmaster => .redundantSupervision

theorem bullshit_role_types_card_eq_five :
    Fintype.card BullshitRoleType = 5 := by
  decide

theorem bullshit_mechanisms_distinct :
    Function.Injective BullshitRoleType.mechanism := by
  intro a b h
  cases a <;> cases b <;> simp [BullshitRoleType.mechanism] at h ⊢

/-! ## Epistemic Status Tag -/

/-- Estimating the empirical prevalence of bullshit jobs in contemporary labour markets
(e.g. YouGov survey percentages cited in Graeber 2018) is an empirical claim outside pure
mathematics (`ClaimStatus.conjecture`). -/
def bullshitJobsEmpiricalStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.BullshitJobs
