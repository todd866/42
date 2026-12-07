/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.PoliticalEconomy.Tiers

/-!
# Module 4: Scapegoat Under Debt Stress

A state-level debt or extraction burden `σ ≥ 0` weighs on individuals in a multilevel
polity. Candidate targets enter the model strictly through structural parameters —
badge visibility `vis`, state/coalitional protection `prot`, believers' attribution
belief `bAttr`, and actual share of the state debt ledger `actualLedgerShare` — never
through primitive identity labels.

## Main results

1. **Thomas theorem decoupling (`thomas_theorem_decoupling`,
   `zero_ledger_relief_under_misattribution`):**
   Believer action and realized target harm depend on the believers' attribution
   `bAttr` and badge visibility `vis`, not on the target's `actualLedgerShare`.
   When `actualLedgerShare = 0` and debt stress exceeds the threshold, violence
   occurs (`realizedHarm > 0` — real in its consequences, true of the believers'
   decision rule, not of the target) while actual ledger debt relief is `0`.
2. **Monotonicity in debt stress (`scapegoatPayoff_strictMono_debtStress`,
   `scapegoat_triggered_iff`):**
   Whenever `α > 0`, `vis > 0`, and `bAttr > 0`, the individual attacker's payoff to
   scapegoating strictly rises with state-level debt stress `σ`, crossing zero at the
   exact threshold `(κ * prot + cAct) / (α * vis * bAttr)`.
3. **Badge visibility selects the target (`badge_selects_target`,
   `badge_lowers_stress_threshold`, `violence_follows_embodiment_not_ledger`):**
   Holding protection and attribution equal, higher badge visibility strictly raises
   scapegoating payoff and strictly lowers the debt-stress trigger. Comparing an
   opaque, well-protected actual ledger creditor (`actualLedgerShare = 1`, low `vis`,
   high `prot`) against a visible, poorly protected local cell (`actualLedgerShare = 0`),
   violence selects the visible embodiment rather than the ledger.

## Verified references and CONJECTURE-labelled historical parameterisations

* D. Graeber (2011), *Debt: The First 5,000 Years* (Melville House).
* R. Girard (1986), *The Scapegoat* (trans. Y. Freccero, Johns Hopkins University Press;
  French original *Le Bouc émissaire*, 1982).
* W. I. Thomas & D. S. Thomas (1928), *The Child in America: Behavior Problems and
  Programs* (Alfred A. Knopf, p. 572: "If men define situations as real, they are real
  in their consequences").

**CONJECTURE (`england1290Conjecture`, `weimarConjecture`):** The parameterisations for
medieval English crown extraction and the 1290 expulsion of Jewish lenders, and for
Weimar Germany (1923 hyperinflation, 1929 Depression; actual creditors Allied governments
and US banks under the Dawes 1924 and Young 1929 plans), are explicitly tagged
`ClaimStatus.conjecture`.
-/

namespace Unification.Anthro.PoliticalEconomy.Scapegoat

noncomputable section

open Finset BigOperators

/-- Structural parameters of a candidate target cell as seen by an individual attacker.
No identity-group label exists as a primitive. -/
structure TargetProfile where
  /-- Badge visibility / local targeting accessibility (`vis ∈ [0, 1]`). -/
  visibility : ℝ
  /-- Protection / retaliation cost shielding the target (`prot ∈ [0, 1]`). -/
  protection : ℝ
  /-- Believers' attribution belief that this target embodies the debt (`bAttr ∈ [0, 1]`). -/
  believedAttribution : ℝ
  /-- Target's true share of the state debt ledger (`actualLedgerShare ∈ [0, 1]`). -/
  actualLedgerShare : ℝ

/-- Environment parameters governing individual scapegoating decisions. -/
structure DebtEnv where
  /-- State-level debt / extraction stress (`σ ≥ 0`). -/
  debtStress : ℝ
  /-- Mobilization / perceived relief sensitivity to debt stress (`α > 0`). -/
  mobilization : ℝ
  /-- Cost multiplier on target protection (`κ ≥ 0`). -/
  protectionCost : ℝ
  /-- Direct action cost of participating in scapegoating (`cAct ≥ 0`). -/
  actionCost : ℝ
  /-- Harm inflicted on the target if scapegoating is triggered (`h > 0`). -/
  targetHarm : ℝ

/-- Attacker's belief-driven expected payoff from scapegoating target `t` under debt
environment `env`: `α * σ * vis * bAttr - κ * prot - cAct`. Notice that
`t.actualLedgerShare` does not enter the believers' action payoff. -/
def scapegoatPayoff (env : DebtEnv) (t : TargetProfile) : ℝ :=
  env.mobilization * env.debtStress * t.visibility * t.believedAttribution -
    env.protectionCost * t.protection - env.actionCost

/-- Whether the individual participates in scapegoating `t` (`scapegoatPayoff > 0`). -/
def scapegoats (env : DebtEnv) (t : TargetProfile) : Prop :=
  0 < scapegoatPayoff env t

/-- Debt-stress threshold above which scapegoating `t` yields strictly positive payoff. -/
def debtStressThreshold (env : DebtEnv) (t : TargetProfile) : ℝ :=
  (env.protectionCost * t.protection + env.actionCost) /
    (env.mobilization * t.visibility * t.believedAttribution)

/-- Realized harm suffered by target `t` under the believers' decision rule. -/
def realizedHarm (env : DebtEnv) (t : TargetProfile) : ℝ :=
  if 0 < scapegoatPayoff env t then env.targetHarm else 0

/-- Actual state debt relief achieved by targeting `t`: `actualLedgerShare * σ` if targeted. -/
def actualDebtRelief (env : DebtEnv) (t : TargetProfile) : ℝ :=
  if 0 < scapegoatPayoff env t then t.actualLedgerShare * env.debtStress else 0

/-- **Exact debt-stress threshold characterization:**
When `α * vis * bAttr > 0`, scapegoating is strictly profitable if and only if
debt stress `σ` strictly exceeds `debtStressThreshold`. -/
theorem scapegoat_triggered_iff (env : DebtEnv) (t : TargetProfile)
    (hden : 0 < env.mobilization * t.visibility * t.believedAttribution) :
    scapegoats env t ↔ debtStressThreshold env t < env.debtStress := by
  unfold scapegoats scapegoatPayoff debtStressThreshold
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- **Payoff to scapegoating strictly rises with debt stress:**
Whenever `α > 0`, `vis > 0`, and `bAttr > 0`, higher state debt stress strictly raises
the individual payoff to scapegoating. -/
theorem scapegoatPayoff_strictMono_debtStress {env₁ env₂ : DebtEnv} (t : TargetProfile)
    (hα : env₁.mobilization = env₂.mobilization)
    (hκ : env₁.protectionCost = env₂.protectionCost)
    (hc : env₁.actionCost = env₂.actionCost)
    (hpos : 0 < env₁.mobilization * t.visibility * t.believedAttribution)
    (hσ : env₁.debtStress < env₂.debtStress) :
    scapegoatPayoff env₁ t < scapegoatPayoff env₂ t := by
  unfold scapegoatPayoff
  rw [← hα, ← hκ, ← hc]
  have hdiff : 0 < (env₁.mobilization * t.visibility * t.believedAttribution) *
      (env₂.debtStress - env₁.debtStress) := mul_pos hpos (sub_pos.mpr hσ)
  linarith

/-- **Thomas theorem decoupling:**
Two targets with identical visibility, protection, and believer attribution suffer the
exact same scapegoating payoff and realized harm regardless of their actual ledger
shares. Belief-driven violence is a property of the believers' attribution rule, not
of the target's actual ledger position. -/
theorem thomas_theorem_decoupling (env : DebtEnv) (t₁ t₂ : TargetProfile)
    (hvis : t₁.visibility = t₂.visibility)
    (hprot : t₁.protection = t₂.protection)
    (hattr : t₁.believedAttribution = t₂.believedAttribution) :
    scapegoatPayoff env t₁ = scapegoatPayoff env t₂ ∧
      realizedHarm env t₁ = realizedHarm env t₂ := by
  have hp : scapegoatPayoff env t₁ = scapegoatPayoff env t₂ := by
    unfold scapegoatPayoff
    rw [hvis, hprot, hattr]
  exact ⟨hp, by unfold realizedHarm; rw [hp]⟩

/-- **Zero ledger relief under misattribution (Thomas theorem consequence):**
If a target holds zero share of the state debt ledger (`actualLedgerShare = 0`), yet
`debtStress > debtStressThreshold`, then the target suffers strictly positive harm
`env.targetHarm > 0` while actual debt relief is exactly `0`. -/
theorem zero_ledger_relief_under_misattribution (env : DebtEnv) (t : TargetProfile)
    (hzero : t.actualLedgerShare = 0)
    (hden : 0 < env.mobilization * t.visibility * t.believedAttribution)
    (hthresh : debtStressThreshold env t < env.debtStress)
    (hharm : 0 < env.targetHarm) :
    0 < realizedHarm env t ∧ actualDebtRelief env t = 0 := by
  have htrig : 0 < scapegoatPayoff env t :=
    (scapegoat_triggered_iff env t hden).mpr hthresh
  unfold realizedHarm actualDebtRelief
  simp [htrig, hzero, hharm]

/-- **Badge visibility selects the target:**
Comparing two candidate cells with equal protection and equal believer attribution
under positive debt stress, mobilization, and attribution, the cell with strictly
higher badge visibility has strictly higher scapegoating payoff. -/
theorem badge_selects_target (env : DebtEnv) (t₁ t₂ : TargetProfile)
    (hprot : t₁.protection = t₂.protection)
    (hattr : t₁.believedAttribution = t₂.believedAttribution)
    (hscale : 0 < env.mobilization * env.debtStress * t₁.believedAttribution)
    (hvis : t₂.visibility < t₁.visibility) :
    scapegoatPayoff env t₂ < scapegoatPayoff env t₁ := by
  unfold scapegoatPayoff
  rw [← hprot, ← hattr]
  have hprod : 0 < (env.mobilization * env.debtStress * t₁.believedAttribution) *
      (t₁.visibility - t₂.visibility) := mul_pos hscale (sub_pos.mpr hvis)
  linarith

/-- Higher badge visibility strictly lowers the debt-stress threshold at which
scapegoating triggers (when protection cost plus action cost is positive). -/
theorem badge_lowers_stress_threshold (env : DebtEnv) (t₁ t₂ : TargetProfile)
    (hprot : t₁.protection = t₂.protection)
    (hattr : t₁.believedAttribution = t₂.believedAttribution)
    (hcost : 0 < env.protectionCost * t₁.protection + env.actionCost)
    (hα : 0 < env.mobilization) (hb : 0 < t₁.believedAttribution)
    (hv₂ : 0 < t₂.visibility) (hvis : t₂.visibility < t₁.visibility) :
    debtStressThreshold env t₁ < debtStressThreshold env t₂ := by
  have hv₁ : 0 < t₁.visibility := lt_trans hv₂ hvis
  have hd₁ : 0 < env.mobilization * t₁.visibility * t₁.believedAttribution :=
    mul_pos (mul_pos hα hv₁) hb
  have hd₂ : 0 < env.mobilization * t₂.visibility * t₁.believedAttribution :=
    mul_pos (mul_pos hα hv₂) hb
  unfold debtStressThreshold
  rw [← hprot, ← hattr, div_lt_div_iff₀ hd₁ hd₂]
  have hden_lt : env.mobilization * t₂.visibility * t₁.believedAttribution <
      env.mobilization * t₁.visibility * t₁.believedAttribution := by
    have h1 : 0 < env.mobilization * t₁.believedAttribution := mul_pos hα hb
    nlinarith
  nlinarith

/-- **Violence follows the visible embodiment, not the ledger:**
Given an actual creditor ledger `ledger` (`actualLedgerShare = 1`, low visibility, high
protection) and a visible local minority cell `embodiment` (`actualLedgerShare = 0`,
higher effective visibility-attribution and lower protection), the individual attacker's
payoff strictly prefers targeting `embodiment` over `ledger`. -/
theorem violence_follows_embodiment_not_ledger (env : DebtEnv)
    (ledger embodiment : TargetProfile)
    (hα : 0 < env.mobilization) (hσ : 0 < env.debtStress)
    (hκ : 0 ≤ env.protectionCost)
    (hvis_attr : ledger.visibility * ledger.believedAttribution <
      embodiment.visibility * embodiment.believedAttribution)
    (hprot : embodiment.protection ≤ ledger.protection) :
    scapegoatPayoff env ledger < scapegoatPayoff env embodiment := by
  unfold scapegoatPayoff
  have h1 : 0 < (env.mobilization * env.debtStress) *
      (embodiment.visibility * embodiment.believedAttribution -
        ledger.visibility * ledger.believedAttribution) :=
    mul_pos (mul_pos hα hσ) (sub_pos.mpr hvis_attr)
  have h2 : 0 ≤ env.protectionCost * (ledger.protection - embodiment.protection) :=
    mul_nonneg hκ (sub_nonneg.mpr hprot)
  linarith

section WorkedConjectures

/-- A labelled empirical parameterisation, explicitly marked `ClaimStatus.conjecture`. -/
structure WorkedCase where
  /-- Short identifier for the historical parameterisation. -/
  label : String
  /-- Epistemic status (always `.conjecture` for empirical identifications). -/
  status : ClaimStatus
  /-- Debt environment parameters. -/
  env : DebtEnv
  /-- Actual creditor ledger profile. -/
  actualCreditor : TargetProfile
  /-- Visible scapegoat embodiment profile. -/
  visibleTarget : TargetProfile

/-- **CONJECTURE:** Medieval English crown extraction and Jewish lenders culminating in
the 1290 Edict of Expulsion. High crown war-finance stress (`σ = 4`), opaque crown fiscal
apparatus (`vis = 1/10, prot = 9/10, actualShare = 9/10`), visible local lender cell whose
royal protection collapsed (`vis = 9/10, prot = 1/10, bAttr = 4/5, actualShare = 1/10`). -/
def england1290Conjecture : WorkedCase where
  label := "England 1290 (CONJECTURE)"
  status := .conjecture
  env := ⟨4, 1, 2, 1/2, 10⟩
  actualCreditor := ⟨1/10, 9/10, 1/5, 9/10⟩
  visibleTarget := ⟨9/10, 1/10, 4/5, 1/10⟩

/-- **CONJECTURE:** Weimar Germany (reparations, 1923 inflation, 1929 Depression). Actual
creditors were Allied governments and US banks under the Dawes (1924) and Young (1929)
plans (`vis = 1/20, prot = 1, actualShare = 1`); ideological attribution targeted a
visible domestic minority (`vis = 4/5, prot = 1/5, bAttr = 4/5, actualShare = 0`). -/
def weimarConjecture : WorkedCase where
  label := "Weimar Dawes/Young (CONJECTURE)"
  status := .conjecture
  env := ⟨5, 1, 2, 1/2, 10⟩
  actualCreditor := ⟨1/20, 1, 1/10, 1⟩
  visibleTarget := ⟨4/5, 1/5, 4/5, 0⟩

/-- Verification that both CONJECTURE-labelled parameterisations place the visible
target strictly above zero payoff and strictly above the actual creditor ledger. -/
theorem worked_conjectures_select_visible_target :
    england1290Conjecture.status = .conjecture ∧
      weimarConjecture.status = .conjecture ∧
      scapegoatPayoff england1290Conjecture.env england1290Conjecture.actualCreditor <
        scapegoatPayoff england1290Conjecture.env england1290Conjecture.visibleTarget ∧
      0 < scapegoatPayoff england1290Conjecture.env england1290Conjecture.visibleTarget ∧
      scapegoatPayoff weimarConjecture.env weimarConjecture.actualCreditor <
        scapegoatPayoff weimarConjecture.env weimarConjecture.visibleTarget ∧
      0 < scapegoatPayoff weimarConjecture.env weimarConjecture.visibleTarget ∧
      actualDebtRelief weimarConjecture.env weimarConjecture.visibleTarget = 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold england1290Conjecture scapegoatPayoff; norm_num
  · unfold england1290Conjecture scapegoatPayoff; norm_num
  · unfold weimarConjecture scapegoatPayoff; norm_num
  · unfold weimarConjecture scapegoatPayoff; norm_num
  · unfold weimarConjecture actualDebtRelief scapegoatPayoff; norm_num

end WorkedConjectures

end

end Unification.Anthro.PoliticalEconomy.Scapegoat
