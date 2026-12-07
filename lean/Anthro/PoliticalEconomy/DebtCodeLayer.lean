/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.Tiers
import Anthro.PoliticalEconomy.Scapegoat
import Anthro.PoliticalEconomy.PoliticalReligion
import Anthro.PoliticalEconomy.RulesAndGood

/-!
# Module 9: Debt as a Code Layer

Models social obligations between individuals as many-dimensional and particular
(`Fin d → ℝ`, `d ≥ 2`), whereas quantified debt cuts a many-dimensional obligation to
one transferable, enforceable scalar number (`debtNumber p x = ∑ k, p k * x k`).

## Main results

1. **(a) Quantification enables stranger cooperation at scale
   (`stranger_credit_equilibrium_iff`, `quantification_enables_stranger_cooperation`,
   `strangerSurplus_strictMono_scale`):**
   In a two-individual stranger-credit game (borrower and lender in distinct cells of
   `Polity s`), mutual lending and repayment is a strict Nash equilibrium if and only if
   scalar enforcement reliability `e` exceeds the exact threshold `e_min = principal /
   (principal + defaultPenalty)` and net lender return exceeds the lending cost. Across
   a polity with out-of-cell encounter fraction `q = Badge.overlap`, enforceable debt
   strictly expands realized trade surplus proportionally to `q`.
2. **(b) Scalar enforcement discards non-quantified dimensions and distorts obligations
   (`debt_kernel_nontrivial`, `strict_scalar_enforcement_diverges_arbitrarily`,
   `strict_enforcement_distorts_original_obligation`):**
   For every dimension `d ≥ 2` and nonzero valuation functional `p : Fin d → ℝ`, the
   kernel of `debtNumber p` is nontrivial. Obligations sharing the exact same scalar
   debt number can differ by arbitrarily large full-dimensional distance and relational
   welfare. Under a shock to non-quantified dimensions, strictly enforcing the scalar
   number with no override drives the outcome strictly away from the original obligation.
3. **(c) Unique interior optimum in debt enforcement strength
   (`debt_enforcement_unique_interior_optimum`, `debtOptimum_strictMono_scale`,
   `debtOptimum_strictAnti_fragility`, `debt_override_balance_interior_optimum`):**
   Linked directly to `Badge.badgeBenefit` / `PoliticalReligion.codeWelfare` and to
   `RulesAndGood.multilevelWelfare`, debt enforcement strength `s ≥ 0` attains a unique
   interior optimum `s* = √(M / c) - 1 > 0` (when `0 < c < M`), rising strictly with
   stranger-trade value `M` and falling strictly with relational distortion cost `c`.
4. **(d) Periodic clean-slate resets (jubilees) as a high-dimensional override
   (`unreset_debt_turns_negative_forever`, `jubilee_cycle_avg_welfare_eq`,
   `jubilee_strictly_beats_never_resetting`, `jubilee_cadence_unique_optimum`,
   `jubilee_cadence_comparative_statics`, `overfrequent_reset_harms_welfare`):**
   Under unreset arrearage/distortion drift `δ > 0`, per-period welfare turns strictly
   negative forever after a finite horizon. Periodic clean-slate resets every `T` periods
   at disruption cost `cReset > 0` strictly dominate never resetting over long horizons
   and admit a unique interior optimal reset cadence `T* = √(2 * cReset / (κ * δ))`,
   while excessively frequent resets harm welfare.
5. **The necessary-evil caste linked to `Scapegoat`
   (`necessary_evil_caste_equilibrium`, `necessary_evil_caste_selected_as_scapegoat`,
   `necessary_evil_caste_lower_threshold`):**
   A socially necessary but stigmatised function (`V_F > 0, stigma > 0`) is held in
   equilibrium by a visible, marked specialist caste compensated by office/monopoly rent
   (`rent > stigma`) while mainstream individuals avoid the stigma. Under debt stress,
   `Scapegoat` strictly selects this visible, stigma-exposed caste over opaque sovereign
   beneficiaries.

## Verified references and CONJECTURE-labelled historical identifications

* D. Graeber (2011), *Debt: The First 5,000 Years* (Melville House) — human economies,
  baseline communism, quantified debt, and historical debt cancellations.
* M. Hudson (1993), *The Lost Tradition of Biblical Debt Cancellations* (Henry George
  School of Social Science); M. Hudson & M. Van De Mieroop, eds. (2002), *Debt and
  Economic Renewal in the Ancient Near East* (CDL Press); M. Hudson (2018), *...and
  Forgive Them Their Debts: Lending, Foreclosure and Redemption from Bronze Age Finance
  to the Jubilee Year* (ISLET-Verlag) — Near Eastern *misharum* / *andurarum* clean-slate
  decrees.
* J. F. Harrington (2013), *The Faithful Executioner: Life and Death, Honor and Shame in
  the Turbulent Sixteenth Century* (Farrar, Straus and Giroux) — Frantz Schmidt of
  Nuremberg (1573–1617) as a hereditary dishonourable executioner caste.
* Sanson dynasty of hereditary executioners of Paris (1688–1847; Charles Sanson through
  Henri-Clément Sanson, *Sept générations d'exécuteurs*).

**CONJECTURE (`nearEastJubileeConjecture`, `executionerCasteConjecture`,
`creditorCasteConjecture`):** Mapping historical Near Eastern clean-slate decrees,
hereditary European executioners (Frantz Schmidt; the Sanson family), and stigmatised
moneylending castes onto these parameterisations is explicitly tagged
`ClaimStatus.conjecture`.
-/

namespace Unification.Anthro.PoliticalEconomy.DebtCodeLayer

noncomputable section

open Finset BigOperators
open Unification.Anthro.Badge
open Unification.Anthro.PoliticalEconomy.Scapegoat
open Unification.Anthro.PoliticalEconomy.PoliticalReligion
open Unification.Anthro.PoliticalEconomy.RulesAndGood

/-! ## Part (a): Many-dimensional obligations and stranger credit at scale -/

section StrangerCooperation

/-- A particular `d`-dimensional obligation between two individuals in a human economy
(e.g., subsistence reciprocity, labour exchange, care, seasonal timing, crisis insurance). -/
abbrev Obligation (d : ℕ) := Fin d → ℝ

/-- Debt cuts a many-dimensional obligation `x` to one transferable scalar number
via a valuation functional `p : Fin d → ℝ`: `∑ k, p k * x k`. -/
def debtNumber {d : ℕ} (p : Fin d → ℝ) (x : Obligation d) : ℝ :=
  ∑ k : Fin d, p k * x k

/-- Full relational value of an obligation under particular contextual weights `w`. -/
def relationalValue {d : ℕ} (w : Fin d → ℝ) (x : Obligation d) : ℝ :=
  ∑ k : Fin d, w k * x k

/-- Squared Euclidean distance between two `d`-dimensional obligations. -/
def obligationDistSq {d : ℕ} (x y : Obligation d) : ℝ :=
  ∑ k : Fin d, (x k - y k) ^ 2

/-- Parameters of a two-individual stranger-credit game:
a lender may extend principal `P > 0` yielding gross borrower project value `V > P`,
repayment claim `R > P`, enforcement reliability `e ∈ [0, 1]`, default penalty `F ≥ 0`
imposed when enforcement catches default, and enforcement/contract overhead `cE ≥ 0`. -/
structure StrangerCreditGame where
  /-- Principal extended by the lender (`P > 0`). -/
  principal : ℝ
  /-- Contractual repayment claim (`R > P`). -/
  repayment : ℝ
  /-- Gross project value realized by the borrower (`V > R`). -/
  projectValue : ℝ
  /-- Scalar enforcement reliability (`e ∈ [0, 1]`). -/
  enforceRel : ℝ
  /-- Penalty suffered by a defaulting borrower when caught (`F ≥ 0`). -/
  defaultPenalty : ℝ
  /-- Verification / contract overhead borne by the lender (`cE ≥ 0`). -/
  contractCost : ℝ

/-- Borrower's expected payoff if the loan is made and the borrower repays. -/
def borrowerRepayPayoff (g : StrangerCreditGame) : ℝ :=
  g.projectValue - g.repayment

/-- Borrower's expected payoff if the loan is made and the borrower defaults:
with probability `e` the scalar claim is enforced (paying `R + F`), otherwise keeping `V`. -/
def borrowerDefaultPayoff (g : StrangerCreditGame) : ℝ :=
  g.projectValue - g.enforceRel * (g.repayment + g.defaultPenalty)

/-- Lender's net payoff when extending credit to a repaying borrower. -/
def lenderLendRepayPayoff (g : StrangerCreditGame) : ℝ :=
  g.repayment - g.principal - g.contractCost

/-- Minimum enforcement reliability needed to make stranger repayment strictly
incentive-compatible: `R / (R + F)`. -/
def repaymentThreshold (g : StrangerCreditGame) : ℝ :=
  g.repayment / (g.repayment + g.defaultPenalty)

/-- **Equilibrium characterization of stranger credit:**
Given `R + F > 0`, mutual stranger cooperation (lender strictly prefers lending over `0`,
and borrower strictly prefers repaying over defaulting) holds **if and only if**
`e > R / (R + F)` and `R > P + cE`. -/
theorem stranger_credit_equilibrium_iff (g : StrangerCreditGame)
    (hRF : 0 < g.repayment + g.defaultPenalty) :
    (0 < lenderLendRepayPayoff g ∧ borrowerDefaultPayoff g < borrowerRepayPayoff g) ↔
      (g.principal + g.contractCost < g.repayment ∧ repaymentThreshold g < g.enforceRel) := by
  unfold lenderLendRepayPayoff borrowerDefaultPayoff borrowerRepayPayoff repaymentThreshold
  rw [div_lt_iff₀ hRF]
  constructor
  · rintro ⟨hL, hB⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hL, hB⟩
    exact ⟨by linarith, by linarith⟩

/-- Without scalar enforcement (`e = 0`) and with positive repayment `R > 0`, a stranger
borrower strictly prefers defaulting, so stranger lending breaks down. -/
theorem no_enforcement_breaks_stranger_credit (g : StrangerCreditGame)
    (he : g.enforceRel = 0) (hR : 0 < g.repayment) :
    borrowerRepayPayoff g < borrowerDefaultPayoff g := by
  unfold borrowerRepayPayoff borrowerDefaultPayoff
  rw [he]
  linarith

/-- Aggregate trade surplus per encounter in a polity with out-of-cell (stranger) encounter
share `q ∈ [0, 1]`, within-cell relational trade surplus `uLocal`, and enforceable stranger
debt surplus `uStranger` (less overhead `cE`). Without debt quantification, only local
relational encounters produce surplus `(1 - q) * uLocal`. -/
def relationalOnlySurplus (q uLocal : ℝ) : ℝ :=
  (1 - q) * uLocal

/-- Total surplus when quantified debt unlocks stranger encounters at net surplus
`uStranger - cE` while keeping local relational surplus. -/
def quantifiedDebtSurplus (q uLocal uStranger cE : ℝ) : ℝ :=
  (1 - q) * uLocal + q * (uStranger - cE)

/-- **(a) Quantification strictly enables cooperation among strangers at scale:**
Whenever out-of-cell encounter share `q > 0` and net stranger trade surplus `uStranger > cE`,
quantified debt strictly raises total surplus by exactly `q * (uStranger - cE) > 0`. -/
theorem quantification_enables_stranger_cooperation {q uLocal uStranger cE : ℝ}
    (hq : 0 < q) (hnet : cE < uStranger) :
    quantifiedDebtSurplus q uLocal uStranger cE - relationalOnlySurplus q uLocal =
        q * (uStranger - cE) ∧
      relationalOnlySurplus q uLocal < quantifiedDebtSurplus q uLocal uStranger cE := by
  unfold quantifiedDebtSurplus relationalOnlySurplus
  have hgain : 0 < q * (uStranger - cE) := mul_pos hq (sub_pos.mpr hnet)
  exact ⟨by ring, by linarith⟩

/-- **(a) Scaling advantage of debt grows strictly with stranger encounter share `q`:**
When `uStranger > cE`, moving from a small acquaintance community (`q₁`) to a larger
urban/state economy (`q₂ > q₁`) strictly increases the surplus gain from quantified debt. -/
theorem strangerSurplus_strictMono_scale {q₁ q₂ uLocal uStranger cE : ℝ}
    (hnet : cE < uStranger) (hq : q₁ < q₂) :
    (quantifiedDebtSurplus q₁ uLocal uStranger cE - relationalOnlySurplus q₁ uLocal) <
      (quantifiedDebtSurplus q₂ uLocal uStranger cE - relationalOnlySurplus q₂ uLocal) := by
  unfold quantifiedDebtSurplus relationalOnlySurplus
  have hdiff : 0 < (q₂ - q₁) * (uStranger - cE) := mul_pos (sub_pos.mpr hq) (sub_pos.mpr hnet)
  linarith

/-- Polity-level instantiation: out-of-cell encounter share `Badge.overlap` at any tier `t`
of `Polity s` directly measures stranger-encounter radius, so quantified debt weakly
increases polity surplus whenever `cE ≤ uStranger`. -/
theorem polity_stranger_surplus_gain {ι : Type*} [DecidableEq ι] {s : Finset ι}
    (M : Polity s) (t : Tier) (focal : ↥s) (partners : Unification.Landauer.ProbDist (↥s))
    {uLocal uStranger cE : ℝ} (hnet : cE ≤ uStranger) :
    relationalOnlySurplus (overlap (M.tierPartition t) focal partners) uLocal ≤
      quantifiedDebtSurplus (overlap (M.tierPartition t) focal partners) uLocal uStranger cE := by
  unfold relationalOnlySurplus quantifiedDebtSurplus
  have hq : 0 ≤ overlap (M.tierPartition t) focal partners :=
    overlap_nonneg (M.tierPartition t) focal partners
  have hgain : 0 ≤ overlap (M.tierPartition t) focal partners * (uStranger - cE) :=
    mul_nonneg hq (sub_nonneg.mpr hnet)
  linarith

end StrangerCooperation

/-! ## Part (b): Discarded dimensions and strict scalar enforcement distortion -/

section DiscardedDimensions

/-- **(b) Nontrivial kernel of cutting a `d`-dimensional obligation to one number (`d ≥ 2`):**
For any scalar debt valuation `p : Fin d → ℝ` on `d ≥ 2` dimensions, there exists a
nonzero obligation displacement `v : Obligation d` that carries zero scalar debt
(`debtNumber p v = 0`, `v ≠ 0`). -/
theorem debt_kernel_nontrivial {d : ℕ} (hd : 2 ≤ d) (p : Fin d → ℝ) :
    ∃ v : Obligation d, v ≠ 0 ∧ debtNumber p v = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  by_cases hp0 : p i₀ = 0
  · refine ⟨fun k => if k = i₀ then 1 else 0, ?_, ?_⟩
    · intro hzero
      have := congrFun hzero i₀
      simp at this
    · unfold debtNumber
      rw [Finset.sum_eq_single i₀]
      · simp [hp0]
      · intro b _ hb
        simp [hb]
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
  · refine ⟨fun k => if k = i₀ then p i₁ else if k = i₁ then -p i₀ else 0, ?_, ?_⟩
    · intro hzero
      have h1 := congrFun hzero i₁
      have hne' : i₁ ≠ i₀ := hne.symm
      simp [hne'] at h1
      exact hp0 h1
    · unfold debtNumber
      have hsplit :
          (∑ k : Fin d, p k * (if k = i₀ then p i₁ else if k = i₁ then -p i₀ else 0)) =
            p i₀ * p i₁ + p i₁ * (-p i₀) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₁⟩
        rw [← Finset.add_sum_erase _ _ hi₁_mem]
        have hrest :
            ∑ x ∈ (Finset.univ.erase i₀).erase i₁,
              p x * (if x = i₀ then p i₁ else if x = i₁ then -p i₀ else 0) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          have hx1 : x ≠ i₁ := (Finset.mem_erase.mp hx).1
          have hx0 : x ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hx0, hx1]
        rw [hrest]
        simp [hne.symm]
      rw [hsplit]
      ring

/-- **(b) Arbitrary divergence among obligations with the exact same scalar debt number:**
For `d ≥ 2`, any scalar valuation `p`, any baseline obligation `x`, and any distortion
threshold `M : ℝ`, there exists another obligation `y` with the EXACT same debt number
(`debtNumber p y = debtNumber p x`) whose full-dimensional squared distance from `x`
strictly exceeds `M`. -/
theorem strict_scalar_enforcement_diverges_arbitrarily {d : ℕ} (hd : 2 ≤ d)
    (p : Fin d → ℝ) (x : Obligation d) (M : ℝ) :
    ∃ y : Obligation d, debtNumber p y = debtNumber p x ∧ M < obligationDistSq x y := by
  obtain ⟨v, hv_ne, hv_ker⟩ := debt_kernel_nontrivial hd p
  have hv_sq_pos : 0 < ∑ k : Fin d, (v k) ^ 2 := by
    have hex : ∃ k : Fin d, v k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv_ne (funext hall)
    obtain ⟨k₀, hk₀⟩ := hex
    have hk₀_pos : 0 < (v k₀) ^ 2 := sq_pos_of_ne_zero hk₀
    have hle : (v k₀) ^ 2 ≤ ∑ k : Fin d, (v k) ^ 2 :=
      Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ k₀)
    linarith
  set t : ℝ := max 1 (|M| / (∑ k : Fin d, (v k) ^ 2) + 1)
  have ht_ge1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have ht_sq_ge : t ≤ t ^ 2 := by nlinarith
  have ht_bound : |M| / (∑ k : Fin d, (v k) ^ 2) + 1 ≤ t := le_max_right _ _
  refine ⟨fun k => x k + t * v k, ?_, ?_⟩
  · unfold debtNumber
    have hexp :
        (∑ k : Fin d, p k * (x k + t * v k)) =
          (∑ k : Fin d, p k * x k) + t * (∑ k : Fin d, p k * v k) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hexp]
    unfold debtNumber at hv_ker
    rw [hv_ker]
    ring
  · unfold obligationDistSq
    have hdist :
        (∑ k : Fin d, (x k - (x k + t * v k)) ^ 2) = t ^ 2 * (∑ k : Fin d, (v k) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hdist]
    have h1 : |M| + (∑ k : Fin d, (v k) ^ 2) ≤ t * (∑ k : Fin d, (v k) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_right ht_bound hv_sq_pos.le
      rw [add_mul, div_mul_cancel₀ _ hv_sq_pos.ne', one_mul] at hmul
      exact hmul
    have h2 : t * (∑ k : Fin d, (v k) ^ 2) ≤ t ^ 2 * (∑ k : Fin d, (v k) ^ 2) :=
      mul_le_mul_of_nonneg_right ht_sq_ge hv_sq_pos.le
    have hM : M ≤ |M| := le_abs_self M
    linarith

/-- **(b) Strict scalar enforcement without override drives outcomes away from the
original obligation under a non-quantified contextual shock:**
Model an obligation with scalar axis `x` (debt-recorded) and contextual axis `y`
(unrecorded care / subsistence buffer), where the original obligation encodes target
`(x₀, y₀)` with total resource constraint `x + y = x₀ + y₀ - ξ` after an adverse shock
`ξ > 0` (e.g., harvest failure or illness).
- **Flexible relational override** splits the shock across both axes (`x = x₀ - ξ/2`,
  `y = y₀ - ξ/2`), incurring quadratic contextual distortion `ξ^2 / 2`.
- **Strict scalar enforcement with no override** pins `x = x₀`, forcing the entire shock
  onto the unrecorded axis (`y = y₀ - ξ`) and incurring distortion `ξ^2` — strictly double
  the relational distortion, and diverging strictly away from `(x₀, y₀)` along the dropped
  axis (linking directly to `RulesAndGood.coordinate_cut_blind_to_dropped_axis`). -/
def strictDebtDistortion (ξ : ℝ) : ℝ := ξ ^ 2

/-- Quadratic contextual distortion under balanced relational override across both axes. -/
def overrideRelationalDistortion (ξ : ℝ) : ℝ := (ξ / 2) ^ 2 + (ξ / 2) ^ 2

theorem strict_enforcement_distorts_original_obligation {ξ : ℝ} (hξ : ξ ≠ 0) :
    strictDebtDistortion ξ = 2 * overrideRelationalDistortion ξ ∧
      overrideRelationalDistortion ξ < strictDebtDistortion ξ := by
  unfold strictDebtDistortion overrideRelationalDistortion
  have hsq : 0 < ξ ^ 2 := sq_pos_of_ne_zero hξ
  constructor
  · ring
  · linarith

/-- Bridge to Module 6 (`RulesAndGood`): for any non-zero weight `w₂` on the dropped
obligation dimension, holding the scalar debt number fixed at `x₀` leaves the full
relational value `w₁ * x₀ + w₂ * y` completely unconstrained across all real targets. -/
theorem debt_scalar_blind_to_relational_axis {w₁ w₂ x₀ target : ℝ} (hw₂ : w₂ ≠ 0) :
    ∃ y : ℝ, Prod.fst (x₀, y) = x₀ ∧ w₁ * x₀ + w₂ * y = target :=
  RulesAndGood.coordinate_cut_blind_to_dropped_axis hw₂

end DiscardedDimensions

/-! ## Part (c): Interior optimum in debt enforcement strength (tied to Module 6 & Badge) -/

section EnforcementOptimum

/-- Net welfare of debt enforcement strength `s ≥ 0`: stranger-credit verification gain
`M * s / (1 + s)` (from `Badge`-style error reduction `e(s) = e₀ / (1 + s)`) minus linear
relational distortion cost `c * s` from discarding non-quantified obligation dimensions.
Identical algebraically to `PoliticalReligion.codeWelfare M c s`. -/
def debtEnforcementWelfare (M c s : ℝ) : ℝ :=
  codeWelfare M c s

/-- Unique interior optimal debt enforcement strength `s* = √(M / c) - 1`. -/
def optimalDebtEnforcement (M c : ℝ) : ℝ :=
  optimalCodeStrength M c

/-- **(c) Unique interior optimum in debt enforcement strength:**
When stranger-trade surplus ceiling `M` exceeds marginal relational distortion `c > 0`,
`optimalDebtEnforcement M c > 0` uniquely maximizes `debtEnforcementWelfare M c s` over
all `s ≥ 0`, with exact shortfall `c * (s - s*)^2 / (1 + s)`. -/
theorem debt_enforcement_unique_interior_optimum {M c s : ℝ}
    (hc : 0 < c) (hM : c < M) (hs : 0 ≤ s) :
    0 < optimalDebtEnforcement M c ∧
      debtEnforcementWelfare M c s ≤ debtEnforcementWelfare M c (optimalDebtEnforcement M c) ∧
      (s ≠ optimalDebtEnforcement M c →
        debtEnforcementWelfare M c s < debtEnforcementWelfare M c (optimalDebtEnforcement M c)) ∧
      debtEnforcementWelfare M c (optimalDebtEnforcement M c) - debtEnforcementWelfare M c s =
        c * (s - optimalDebtEnforcement M c) ^ 2 / (1 + s) := by
  have hpos := optimalCodeStrength_pos hc hM
  have hopt := codeWelfare_unique_interior_optimum hc hM hs
  have hdiff := codeWelfare_diff_from_optimum hc hM (by linarith : -1 < s)
  exact ⟨hpos, hopt.1, hopt.2, hdiff⟩

/-- Direct link to `Unification.Anthro.Badge`: when stranger verification benefit
`M = Badge.badgeBenefit P label focal partners cFP cFN e₀` exceeds `c > 0`, debt
enforcement strength attains its unique interior optimum at `optimalDebtEnforcement M c`. -/
theorem debt_badge_linked_optimum {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    {s : Finset ι} (P : Finpartition s) {label : Finset ι → σ}
    (focal : ↥s) (partners : Unification.Landauer.ProbDist (↥s))
    {cFP cFN e₀ c enf : ℝ}
    (hc : 0 < c)
    (hM : c < badgeBenefit P label focal partners cFP cFN e₀)
    (henf : 0 ≤ enf) :
    debtEnforcementWelfare (badgeBenefit P label focal partners cFP cFN e₀) c enf ≤
      debtEnforcementWelfare (badgeBenefit P label focal partners cFP cFN e₀) c
        (optimalDebtEnforcement (badgeBenefit P label focal partners cFP cFN e₀) c) :=
  badge_linked_code_optimum P focal partners hc hM henf

/-- **Comparative static 1:** Expanding stranger-trade scale (`M₁ < M₂`) strictly raises
the optimal debt enforcement strength. -/
theorem debtOptimum_strictMono_scale {M₁ M₂ c : ℝ}
    (hc : 0 < c) (hM₁ : 0 ≤ M₁) (hM : M₁ < M₂) :
    optimalDebtEnforcement M₁ c < optimalDebtEnforcement M₂ c := by
  unfold optimalDebtEnforcement optimalCodeStrength
  have hdiv : M₁ / c < M₂ / c := div_lt_div_of_pos_right hM hc
  have hsq : Real.sqrt (M₁ / c) < Real.sqrt (M₂ / c) :=
    Real.sqrt_lt_sqrt (div_nonneg hM₁ hc.le) hdiv
  linarith

/-- **Comparative static 2:** Higher non-quantified relational fragility (`c₁ < c₂`)
strictly lowers the optimal debt enforcement strength. -/
theorem debtOptimum_strictAnti_fragility {M c₁ c₂ : ℝ}
    (hM : 0 < M) (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    optimalDebtEnforcement M c₂ < optimalDebtEnforcement M c₁ := by
  unfold optimalDebtEnforcement optimalCodeStrength
  have hc₂ : 0 < c₂ := lt_trans hc₁ hc
  have hdiv : M / c₂ < M / c₁ := div_lt_div_of_pos_left hM hc₁ hc
  have hsq : Real.sqrt (M / c₂) < Real.sqrt (M / c₁) :=
    Real.sqrt_lt_sqrt (div_nonneg hM.le hc₂.le) hdiv
  linarith

/-- **(c) Link to Module 6 (`RulesAndGood`):** On a coupled `[0, B]` budget splitting
contextual human-economy override `a` against strict scalar debt enforcement `B - a`,
zero override (`a = 0`, pure strict debt enforcement) and zero enforcement (`a = B`) both
collapse welfare below zero while the unique optimum `goodOptimum B k θ` is strictly
interior and shifts monotonically with environmental conditions `θ`. -/
theorem debt_override_balance_interior_optimum {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < goodOptimum B k θ ∧
      goodOptimum B k θ < B ∧
      0 < multilevelWelfare B k θ (goodOptimum B k θ) ∧
      multilevelWelfare B k θ 0 < 0 ∧
      multilevelWelfare B k θ B < 0 := by
  have hint := goodOptimum_interior hB hk.le hθ0 hθ1
  have hpos := goodOptimum_positive_welfare hB hk.le hθ0 hθ1
  have h0 : multilevelWelfare B k θ 0 < 0 := by
    rw [total_rule_collapses_welfare]
    have : 0 < k * (θ * B) ^ 2 := mul_pos hk (sq_pos_of_pos (mul_pos hθ0 hB))
    linarith
  have hBneg : multilevelWelfare B k θ B < 0 := by
    rw [unconstrained_agency_collapses_welfare]
    have : 0 < k * ((1 - θ) * B) ^ 2 :=
      mul_pos hk (sq_pos_of_pos (mul_pos (sub_pos.mpr hθ1) hB))
    linarith
  exact ⟨hint.1, hint.2, hpos, h0, hBneg⟩

end EnforcementOptimum

/-! ## Part (d): Periodic resets (jubilees / clean-slate decrees) as high-D override -/

section PeriodicJubilee

/-- Per-period net welfare at period `t` without reset: baseline stranger-credit gain `g`
minus growing scalar-distortion overhang `κ * δ * t` (where `δ > 0` is per-period
arrearage/mismatch accumulation and `κ > 0` is distortion severity). -/
def unresetPeriodWelfare (g κ δ : ℝ) (t : ℕ) : ℝ :=
  g - κ * δ * (t : ℝ)

/-- **(d) Unreset debt overhang turns welfare strictly negative forever:**
Whenever `κ > 0` and `δ > 0`, there exists a finite horizon `N` after which every
subsequent period without a clean-slate reset has strictly negative welfare. -/
theorem unreset_debt_turns_negative_forever {g κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t → unresetPeriodWelfare g κ δ t < 0 := by
  have hκδ : 0 < κ * δ := mul_pos hκ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (g / (κ * δ))
  refine ⟨N, fun t ht => ?_⟩
  have ht_gt : g / (κ * δ) < (t : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr ht)
  have hmul : g < (t : ℝ) * (κ * δ) := (div_lt_iff₀ hκδ).mp ht_gt
  unfold unresetPeriodWelfare
  linarith

/-- Cumulative welfare over one jubilee cycle of integer length `T ≥ 1` periods:
`∑ t ∈ range T, (g - κ * δ * t) - cReset`, where `cReset ≥ 0` is the one-time
institutional disruption cost of proclaiming the clean-slate decree. -/
def jubileeCycleTotalWelfare (g κ δ cReset : ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range T, unresetPeriodWelfare g κ δ t) - cReset

/-- Continuous per-period average welfare of a periodic clean-slate cycle of cadence `T > 0`:
`g - (κ * δ / 2) * (T - 1) - cReset / T`. -/
def jubileeAvgWelfare (g κ δ cReset T : ℝ) : ℝ :=
  g - (κ * δ / 2) * (T - 1) - cReset / T

/-- Exact algebraic identity linking the discrete `T`-period sum to `jubileeAvgWelfare`:
for every `T ≥ 1`, `jubileeCycleTotalWelfare / T = jubileeAvgWelfare`. -/
theorem jubilee_cycle_avg_welfare_eq (g κ δ cReset : ℝ) {T : ℕ} (hT : 0 < T) :
    jubileeCycleTotalWelfare g κ δ cReset T / (T : ℝ) =
      jubileeAvgWelfare g κ δ cReset (T : ℝ) := by
  have hsum_nat : ∀ n : ℕ, (∑ t ∈ Finset.range n, (t : ℝ)) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hTr : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hT)
  unfold jubileeCycleTotalWelfare jubileeAvgWelfare unresetPeriodWelfare
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, hsum_nat T]
  field_simp [hTr]

/-- Average per-period welfare over the first `H ≥ 1` periods with NO reset:
`g - (κ * δ / 2) * (H - 1)`. -/
def noResetAvgWelfare (g κ δ H : ℝ) : ℝ :=
  g - (κ * δ / 2) * (H - 1)

/-- **(d) Periodic jubilees strictly improve long-run welfare over never resetting:**
For ANY reset disruption cost `cReset ≥ 0`, any `κ > 0`, `δ > 0`, and any chosen finite
reset cadence `T > 0`, once the time horizon `H` exceeds `T + 2 * cReset / (κ * δ * T)`,
periodic clean-slate resets strictly beat never resetting. -/
theorem jubilee_strictly_beats_never_resetting {g κ δ cReset T H : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hT : 0 < T)
    (hH : T + 2 * cReset / (κ * δ * T) < H) :
    noResetAvgWelfare g κ δ H < jubileeAvgWelfare g κ δ cReset T := by
  have hκδ : 0 < κ * δ := mul_pos hκ hδ
  have hden : 0 < κ * δ * T := mul_pos hκδ hT
  have hdiff : 2 * cReset / (κ * δ * T) < H - T := by linarith
  have hmul : 2 * cReset < (H - T) * (κ * δ * T) := (div_lt_iff₀ hden).mp hdiff
  unfold noResetAvgWelfare jubileeAvgWelfare
  have hdiv : cReset / T < (κ * δ / 2) * (H - T) := by
    rw [div_lt_iff₀ hT]
    linarith
  linarith

/-- Optimal continuous jubilee reset cadence `T* = √(2 * cReset / (κ * δ))`. -/
def optimalJubileeCadence (κ δ cReset : ℝ) : ℝ :=
  Real.sqrt (2 * cReset / (κ * δ))

/-- Exact shortfall of any reset cadence `T > 0` below the unique interior optimum `T*`:
`W(T*) - W(T) = (κ * δ / 2) * (T - T*)^2 / T`. -/
theorem jubilee_cadence_diff_from_optimum {g κ δ cReset T : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hc : 0 < cReset) (hT : 0 < T) :
    jubileeAvgWelfare g κ δ cReset (optimalJubileeCadence κ δ cReset) -
        jubileeAvgWelfare g κ δ cReset T =
      (κ * δ / 2) * (T - optimalJubileeCadence κ δ cReset) ^ 2 / T := by
  have hκδ : 0 < κ * δ := mul_pos hκ hδ
  set r := Real.sqrt (2 * cReset / (κ * δ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (by linarith) hκδ)
  have hr_sq : r ^ 2 = 2 * cReset / (κ * δ) :=
    Real.sq_sqrt (le_of_lt (div_pos (by linarith) hκδ))
  have hc_eq : cReset = (κ * δ / 2) * r ^ 2 := by
    rw [hr_sq]
    field_simp [hκδ.ne']
  have hopt : optimalJubileeCadence κ δ cReset = r := rfl
  rw [hopt]
  unfold jubileeAvgWelfare
  rw [hc_eq]
  field_simp [hr_pos.ne', hT.ne']
  ring

/-- **(d) Existence and uniqueness of the interior optimal jubilee cadence `T* > 0`:**
Over all positive cadences `T > 0`, `optimalJubileeCadence κ δ cReset` uniquely maximizes
`jubileeAvgWelfare`. -/
theorem jubilee_cadence_unique_optimum {g κ δ cReset T : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hc : 0 < cReset) (hT : 0 < T) :
    0 < optimalJubileeCadence κ δ cReset ∧
      jubileeAvgWelfare g κ δ cReset T ≤
        jubileeAvgWelfare g κ δ cReset (optimalJubileeCadence κ δ cReset) ∧
      (T ≠ optimalJubileeCadence κ δ cReset →
        jubileeAvgWelfare g κ δ cReset T <
          jubileeAvgWelfare g κ δ cReset (optimalJubileeCadence κ δ cReset)) := by
  have hκδ : 0 < κ * δ := mul_pos hκ hδ
  have hpos : 0 < optimalJubileeCadence κ δ cReset :=
    Real.sqrt_pos.mpr (div_pos (by linarith) hκδ)
  have hdiff := jubilee_cadence_diff_from_optimum (g := g) hκ hδ hc hT
  refine ⟨hpos, ?_, ?_⟩
  · have hnn : 0 ≤ (κ * δ / 2) * (T - optimalJubileeCadence κ δ cReset) ^ 2 / T :=
      div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hT.le
    linarith
  · intro hne
    have hgt : 0 < (κ * δ / 2) * (T - optimalJubileeCadence κ δ cReset) ^ 2 / T :=
      div_pos (mul_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hT
    linarith

/-- **Comparative statics of optimal jubilee cadence:**
Higher reset disruption (`cReset₁ < cReset₂`) strictly lengthens the optimal cycle, while
faster overhang drift (`δ₁ < δ₂`) strictly shortens it. -/
theorem jubilee_cadence_comparative_statics {κ δ₁ δ₂ c₁ c₂ : ℝ}
    (hκ : 0 < κ) (hδ₁ : 0 < δ₁) (hδ : δ₁ < δ₂) (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    optimalJubileeCadence κ δ₁ c₁ < optimalJubileeCadence κ δ₁ c₂ ∧
      optimalJubileeCadence κ δ₂ c₁ < optimalJubileeCadence κ δ₁ c₁ := by
  have hκδ₁ : 0 < κ * δ₁ := mul_pos hκ hδ₁
  have hκδ₂ : 0 < κ * δ₂ := mul_pos hκ (lt_trans hδ₁ hδ)
  unfold optimalJubileeCadence
  constructor
  · exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) hκδ₁.le)
      (div_lt_div_of_pos_right (by linarith) hκδ₁)
  · have hlt : κ * δ₁ < κ * δ₂ := mul_lt_mul_of_pos_left hδ hκ
    exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) hκδ₂.le)
      (div_lt_div_of_pos_left (by linarith) hκδ₁ hlt)

/-- **Failure boundary:** Resetting too frequently (`cReset / T > g + κ * δ / 2`) drives
average per-period welfare strictly negative (credit disruption swamps trade gains). -/
theorem overfrequent_reset_harms_welfare {g κ δ cReset T : ℝ}
    (hκ : 0 < κ) (hδ : 0 < δ) (hT : 0 < T)
    (hover : g + κ * δ / 2 < cReset / T) :
    jubileeAvgWelfare g κ δ cReset T < 0 := by
  unfold jubileeAvgWelfare
  have hterm : 0 < (κ * δ / 2) * T := mul_pos (by nlinarith) hT
  linarith

end PeriodicJubilee

/-! ## The necessary-evil caste and Module 4 (`Scapegoat`) linkage -/

section NecessaryEvilCaste

/-- Structural parameters of a socially necessary but stigmatised function (e.g., executioner
office or specialized moneylender): no identity primitive, only economic/social payoffs. -/
structure NecessaryEvilParams where
  /-- Public-order / credit value of the function to society (`V_F > 0`). -/
  socialValue : ℝ
  /-- Social stigma / dishonour penalty borne by anyone performing the function (`stigma > 0`). -/
  stigma : ℝ
  /-- Monopoly fee / hereditary office rent compensating the designated caste (`rent ≥ 0`). -/
  officeRent : ℝ
  /-- Baseline civic payoff of an unstigmatised mainstream individual (`u₀`). -/
  mainstreamPayoff : ℝ
  /-- Badge visibility of the hereditary/marked caste (`vis_caste ∈ (0, 1]`). -/
  casteVisibility : ℝ
  /-- Civic protection of the stigmatised caste (`prot_caste ∈ [0, 1]`). -/
  casteProtection : ℝ
  /-- Believers' attribution placing crisis blame on the visible specialist caste (`bAttr_caste`). -/
  casteAttribution : ℝ
  /-- Actual share of sovereign fiscal stress held by the specialist caste. -/
  casteActualShare : ℝ

/-- Net payoff of a designated caste holder performing the necessary function. -/
def casteHolderPayoff (p : NecessaryEvilParams) : ℝ :=
  p.mainstreamPayoff + p.officeRent - p.stigma

/-- Net payoff of an uncompensated mainstream individual performing the stigmatised function. -/
def uncompensatedPerformPayoff (p : NecessaryEvilParams) : ℝ :=
  p.mainstreamPayoff - p.stigma

/-- Target profile induced by a necessary-evil caste in Module 4 (`Scapegoat`). -/
def casteTargetProfile (p : NecessaryEvilParams) : TargetProfile where
  visibility := p.casteVisibility
  protection := p.casteProtection
  believedAttribution := p.casteAttribution
  actualLedgerShare := p.casteActualShare

/-- **Necessary-evil caste equilibrium:**
When the function is socially necessary (`V_F > 0`), carries positive stigma (`stigma > 0`),
and designated office/monopoly rent strictly exceeds stigma (`stigma < rent`):
1. An uncompensated mainstream individual strictly refuses to perform the function,
2. A designated caste member strictly prefers retaining the compensated office over exit
   to baseline payoff, so the necessary-but-stigmatised function concentrates in a distinct,
   visible caste. -/
theorem necessary_evil_caste_equilibrium (p : NecessaryEvilParams)
    (hval : 0 < p.socialValue) (hstigma : 0 < p.stigma) (hrent : p.stigma < p.officeRent) :
    0 < p.socialValue ∧
      uncompensatedPerformPayoff p < p.mainstreamPayoff ∧
      p.mainstreamPayoff < casteHolderPayoff p := by
  unfold uncompensatedPerformPayoff casteHolderPayoff
  exact ⟨hval, by linarith, by linarith⟩

/-- **Link to Module 4 (`Scapegoat`):**
Under debt stress `σ > 0`, because holding the stigmatised necessary function gives the
caste higher visible attribution (`vis * bAttr`) and stigma-depressed civic protection
(`prot_caste ≤ prot_sovereign`), `Scapegoat` strictly selects the necessary-evil caste
over an opaque, better-protected sovereign/institutional beneficiary, and triggers violence
against the caste at a strictly lower debt-stress threshold. -/
theorem necessary_evil_caste_selected_as_scapegoat (env : DebtEnv)
    (p : NecessaryEvilParams) (sovereign : TargetProfile)
    (hα : 0 < env.mobilization) (hσ : 0 < env.debtStress) (hκ : 0 ≤ env.protectionCost)
    (hvis_attr : sovereign.visibility * sovereign.believedAttribution <
      p.casteVisibility * p.casteAttribution)
    (hprot : p.casteProtection ≤ sovereign.protection) :
    scapegoatPayoff env sovereign < scapegoatPayoff env (casteTargetProfile p) :=
  violence_follows_embodiment_not_ledger env sovereign (casteTargetProfile p)
    hα hσ hκ hvis_attr hprot

/-- Under equal protection and attribution, higher visibility of the marked necessary-evil
caste strictly lowers its debt-stress scapegoating threshold (`Scapegoat.badge_lowers_stress_threshold`). -/
theorem necessary_evil_caste_lower_threshold (env : DebtEnv)
    (p : NecessaryEvilParams) (unmarked : TargetProfile)
    (hprot : p.casteProtection = unmarked.protection)
    (hattr : p.casteAttribution = unmarked.believedAttribution)
    (hcost : 0 < env.protectionCost * p.casteProtection + env.actionCost)
    (hα : 0 < env.mobilization) (hb : 0 < p.casteAttribution)
    (hvu : 0 < unmarked.visibility) (hvis : unmarked.visibility < p.casteVisibility) :
    debtStressThreshold env (casteTargetProfile p) < debtStressThreshold env unmarked :=
  badge_lowers_stress_threshold env (casteTargetProfile p) unmarked
    hprot hattr hcost hα hb hvu hvis

end NecessaryEvilCaste

/-! ## Historical identifications (CONJECTURE) -/

section HistoricalConjectures

/-- **CONJECTURE:** Ancient Near Eastern royal clean-slate decrees (*misharum* / *andurarum*,
Hudson 1993, 2002, 2018; Graeber 2011) functioning as periodic high-dimensional overrides
of compounding scalar debt overhang. -/
def nearEastJubileeConjecture : ClaimStatus := .conjecture

/-- **CONJECTURE:** Early-modern hereditary executioner castes — Frantz Schmidt of
Nuremberg (1573–1617; Harrington 2013, *The Faithful Executioner*) and the Sanson family
of Paris (1688–1847) — as instances of `NecessaryEvilParams`. -/
def executionerCasteConjecture : ClaimStatus := .conjecture

/-- **CONJECTURE:** Stigmatised specialist moneylending castes under sovereign fiscal
extraction (Graeber 2011) as necessary-evil castes selected by `Scapegoat` under stress. -/
def creditorCasteConjecture : ClaimStatus := .conjecture

/-- Worked numerical witness (CONJECTURE) for a necessary-evil executioner / creditor caste
under fiscal stress (`σ = 4`): office rent (`5`) exceeds stigma (`3`), while `Scapegoat`
strictly selects the visible caste (`payoff = 3/2 > 0`) over the opaque sovereign
(`payoff = -11/5 < 0`). -/
def necessaryEvilWorkedCase : NecessaryEvilParams where
  socialValue := 10
  stigma := 3
  officeRent := 5
  mainstreamPayoff := 4
  casteVisibility := 4 / 5
  casteProtection := 1 / 5
  casteAttribution := 3 / 4
  casteActualShare := 1 / 10

theorem necessary_evil_worked_case_check :
    executionerCasteConjecture = .conjecture ∧
      creditorCasteConjecture = .conjecture ∧
      nearEastJubileeConjecture = .conjecture ∧
      uncompensatedPerformPayoff necessaryEvilWorkedCase < necessaryEvilWorkedCase.mainstreamPayoff ∧
      necessaryEvilWorkedCase.mainstreamPayoff < casteHolderPayoff necessaryEvilWorkedCase ∧
      scapegoatPayoff ⟨4, 1, 2, 1/2, 10⟩ ⟨1/10, 9/10, 1/4, 9/10⟩ <
        scapegoatPayoff ⟨4, 1, 2, 1/2, 10⟩ (casteTargetProfile necessaryEvilWorkedCase) ∧
      0 < scapegoatPayoff ⟨4, 1, 2, 1/2, 10⟩ (casteTargetProfile necessaryEvilWorkedCase) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold necessaryEvilWorkedCase uncompensatedPerformPayoff; norm_num
  · unfold necessaryEvilWorkedCase casteHolderPayoff; norm_num
  · unfold necessaryEvilWorkedCase casteTargetProfile scapegoatPayoff; norm_num
  · unfold necessaryEvilWorkedCase casteTargetProfile scapegoatPayoff; norm_num

end HistoricalConjectures

end

end Unification.Anthro.PoliticalEconomy.DebtCodeLayer
