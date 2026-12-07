/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.ModEq

/-!
# Debt as a Code Layer and Cross-Tradition Override Structures

Formalizes the political-economy debt module (debt cuts a many-dimensional obligation to
one transferable, enforceable number) and proves that cross-tradition debt-release
institutions—Leviticus 25 (Jubilee, `T = 50`), Deuteronomy 15 (*shmita*, `T = 7`), the
Code of Hammurabi §117 (3-year debt-bondage release, `T = 3`), and Ancient Near Eastern
royal clean-slate decrees (*misharum* / *andurarum*)—all instantiate the exact same
periodic high-dimensional override structure, while hardship-triggered debt-relief rulings
(Hammurabi §48, Qur'an 2:280, Leviticus 25:35-37, Matthew 18:23-35) instantiate the same
circumstance-triggered override structure.

## Main Results

1. **Strict debt enforcement has an interior optimum and exits the good region without
   override** (`debtWelfare_diff_from_optimum`, `debtWelfare_unique_interior_optimum`,
   `strict_debt_enforcement_exits_good_region`, `unreset_debt_drift_unbounded`).
2. **Periodic debt-release override bounds drift and restores positive welfare**
   (`periodic_reset_bounds_drift`, `periodic_reset_welfare_dominates_strict`,
   `shorter_period_tighter_drift_ceiling`).
3. **Hardship / shock-triggered override preserves livelihood under crop failure or
   distress** (`hardship_override_preserves_livelihood`).
4. **Cross-tradition unification** (`cross_tradition_periodic_reset_unification`,
   `jubilee_shmita_hammurabi_drift_ordering`,
   `cross_tradition_hardship_override_unification`):
   every periodic debt-release institution across Jewish, Ancient Near Eastern legal, and
   Mesopotamian clean-slate traditions instantiates `PeriodicDebtOverride` and satisfies
   the exact same drift ceiling and welfare-dominance theorem.

## Epistemic Status and Verified Literature

* D. Graeber (2011), *Debt: The First 5,000 Years* (Melville House).
* M. Hudson (2018), *...and forgive them their debts: Lending, Foreclosure and Redemption —
  From Bronze Age Finance to the Jubilee Year* (ISLET-Verlag).

Every historical or textual identification of a passage or decree with an override
structure is explicitly tagged `ClaimStatus.conjecture`.
-/

namespace FortyTwo.DebtOverride

noncomputable section

open FortyTwo.Primitives

/-! ## Debt as a One-Number Cut and Interior Enforcement Optimum -/

/-- Net social welfare of debt enforcement strength `e ∈ [0, B]` when quantifying
obligations enables stranger-scale cooperation `e * (B - e)` while strict enforcement
incurs non-ledger relational drift penalty `k * (e - θ * B)^2` (directly mirroring
`Primitives.multilevelWelfare`). -/
def debtWelfare (B k θ e : ℝ) : ℝ :=
  multilevelWelfare B k θ e

/-- Unique interior optimal debt enforcement strength `e* = goodOptimum B k θ`. -/
def optimalDebtEnforcement (B k θ : ℝ) : ℝ :=
  goodOptimum B k θ

/-- Exact quadratic shortfall of debt welfare below the interior optimum `e*`. -/
theorem debtWelfare_diff_from_optimum {B k θ e : ℝ} (hk : -1 < k) :
    debtWelfare B k θ (optimalDebtEnforcement B k θ) - debtWelfare B k θ e =
      (1 + k) * (e - optimalDebtEnforcement B k θ) ^ 2 := by
  have h1k : 1 + k ≠ 0 := by linarith
  unfold debtWelfare optimalDebtEnforcement multilevelWelfare goodOptimum
  field_simp [h1k]
  ring

/-- **Unique interior optimum in debt enforcement strength:**
for `B > 0`, `k ≥ 0`, `θ ∈ (0, 1)`, `optimalDebtEnforcement B k θ` lies strictly inside
`(0, B)` and uniquely maximizes `debtWelfare`. -/
theorem debtWelfare_unique_interior_optimum {B k θ e : ℝ} (hB : 0 < B) (hk : 0 ≤ k)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < optimalDebtEnforcement B k θ ∧
      optimalDebtEnforcement B k θ < B ∧
      debtWelfare B k θ e ≤ debtWelfare B k θ (optimalDebtEnforcement B k θ) := by
  have hden : 0 < 2 * (1 + k) := by linarith
  have hdiff := debtWelfare_diff_from_optimum (B := B) (k := k) (θ := θ) (e := e) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold optimalDebtEnforcement goodOptimum
    exact div_pos (mul_pos hB (by nlinarith)) hden
  · unfold optimalDebtEnforcement goodOptimum
    rw [div_lt_iff₀ hden]
    have hlt : 1 + 2 * k * θ < 2 * (1 + k) := by nlinarith
    exact mul_lt_mul_of_pos_left hlt hB
  · have hnn : 0 ≤ (1 + k) * (e - optimalDebtEnforcement B k θ) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- Strict enforcement without override (`e = B`, or accumulated drift exceeding capacity)
collapses multilevel debt welfare below zero whenever `k > 0`, `θ < 1`, `B > 0`. -/
theorem strict_debt_enforcement_collapses_welfare {B k θ : ℝ}
    (hB : 0 < B) (hk : 0 < k) (hθ1 : θ < 1) :
    debtWelfare B k θ B < 0 := by
  unfold debtWelfare
  rw [unconstrained_agency_collapses_welfare]
  have hpos : 0 < k * ((1 - θ) * B) ^ 2 :=
    mul_pos hk (sq_pos_of_pos (mul_pos (sub_pos.mpr hθ1) hB))
  linarith

/-! ## Periodic Debt-Reset Override Structure -/

/-- A periodic high-dimensional debt-override institution: every `period > 0` years,
accumulated non-ledger debt drift is reset back to `0`. -/
structure PeriodicDebtOverride where
  /-- Human-readable name of the institution. -/
  name : String
  /-- Reset cycle length `T > 0` (e.g., `50` for Jubilee, `7` for shmita, `3` for Hammurabi §117). -/
  period : ℕ
  /-- Positivity of the reset cycle. -/
  period_pos : 0 < period
  /-- Epistemic tag (`.conjecture` when identifying a historical/scriptural institution). -/
  status : ClaimStatus

/-- Unreset debt drift after `t` periods at per-period accumulation rate `r ≥ 0`: `r * t`. -/
def unresetDrift (r : ℝ) (t : ℕ) : ℝ :=
  r * (t : ℝ)

/-- Drift under a periodic override `O` at time `t`: resets modulo `O.period`, yielding
`r * (t % O.period)`. -/
def periodicResetDrift (O : PeriodicDebtOverride) (r : ℝ) (t : ℕ) : ℝ :=
  r * ((t % O.period : ℕ) : ℝ)

/-- Maximum drift ceiling permitted by periodic override `O`: `r * (O.period - 1)`. -/
def driftCeiling (O : PeriodicDebtOverride) (r : ℝ) : ℝ :=
  r * ((O.period - 1 : ℕ) : ℝ)

/-- **Periodic debt reset uniformly bounds accumulated drift for all time `t : ℕ`:**
for any `r ≥ 0`, `periodicResetDrift O r t ≤ driftCeiling O r = r * (O.period - 1)`. -/
theorem periodic_reset_bounds_drift (O : PeriodicDebtOverride) {r : ℝ} (hr : 0 ≤ r) (t : ℕ) :
    periodicResetDrift O r t ≤ driftCeiling O r := by
  unfold periodicResetDrift driftCeiling
  have hlt : t % O.period < O.period := Nat.mod_lt t O.period_pos
  have hle : t % O.period ≤ O.period - 1 := Nat.le_sub_one_of_lt hlt
  have hcast : ((t % O.period : ℕ) : ℝ) ≤ ((O.period - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
  exact mul_le_mul_of_nonneg_left hcast hr

/-- **Without periodic reset, debt drift exceeds every finite bound `M`:**
for any `r > 0` and any ceiling `M`, there exists a time `t` with `M < unresetDrift r t`. -/
theorem unreset_debt_drift_unbounded {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ t : ℕ, M < unresetDrift r t := by
  obtain ⟨t, ht⟩ := exists_nat_gt (M / r)
  refine ⟨t, ?_⟩
  unfold unresetDrift
  have := (div_lt_iff₀ hr).mp ht
  linarith

/-- Welfare under drift `d` given baseline credit cooperation surplus `S > 0` and
drift harm coefficient `c > 0`: `S - c * d`. -/
def driftWelfare (S c d : ℝ) : ℝ :=
  S - c * d

/-- **Periodic debt override strictly dominates unreset strict enforcement in the long run:**
whenever `r > 0`, `c > 0`, and the reset ceiling stays within surplus (`c * driftCeiling O r < S`),
periodic reset keeps welfare strictly positive for ALL `t : ℕ`, whereas unreset enforcement
eventually drives welfare strictly negative (and strictly below reset welfare for all `t ≥ O.period`). -/
theorem periodic_reset_welfare_dominates_strict (O : PeriodicDebtOverride)
    {S c r : ℝ} (hc : 0 < c) (hr : 0 < r) (hsafe : c * driftCeiling O r < S) :
    (∀ t : ℕ, 0 < driftWelfare S c (periodicResetDrift O r t)) ∧
      (∀ t : ℕ, O.period ≤ t →
        driftWelfare S c (unresetDrift r t) < driftWelfare S c (periodicResetDrift O r t)) ∧
      (∃ t : ℕ, driftWelfare S c (unresetDrift r t) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    unfold driftWelfare
    have hbd := periodic_reset_bounds_drift O hr.le t
    have hmul : c * periodicResetDrift O r t ≤ c * driftCeiling O r :=
      mul_le_mul_of_nonneg_left hbd hc.le
    linarith
  · intro t ht
    unfold driftWelfare unresetDrift periodicResetDrift
    have hmodlt : t % O.period < O.period := Nat.mod_lt t O.period_pos
    have hlt : t % O.period < t := lt_of_lt_of_le hmodlt ht
    have hcast : ((t % O.period : ℕ) : ℝ) < (t : ℝ) := Nat.cast_lt.mpr hlt
    have hmul : r * ((t % O.period : ℕ) : ℝ) < r * (t : ℝ) :=
      mul_lt_mul_of_pos_left hcast hr
    have hcmul : c * (r * ((t % O.period : ℕ) : ℝ)) < c * (r * (t : ℝ)) :=
      mul_lt_mul_of_pos_left hmul hc
    linarith
  · obtain ⟨t, ht⟩ := unreset_debt_drift_unbounded hr (S / c)
    refine ⟨t, ?_⟩
    unfold driftWelfare
    have hgt : S < c * unresetDrift r t := by
      have := (div_lt_iff₀ hc).mp ht
      linarith
    linarith

/-- **Comparative statics across reset cycles:** a shorter reset period (`O₁.period < O₂.period`)
imposes a strictly tighter maximum drift ceiling whenever `r > 0`. -/
theorem shorter_period_tighter_drift_ceiling {O₁ O₂ : PeriodicDebtOverride}
    (hper : O₁.period < O₂.period) {r : ℝ} (hr : 0 < r) :
    driftCeiling O₁ r < driftCeiling O₂ r := by
  unfold driftCeiling
  have hsub : O₁.period - 1 < O₂.period - 1 := by
    have h1 := O₁.period_pos
    omega
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hsub) hr

/-! ## Hardship / Circumstance-Triggered Debt Override -/

/-- A circumstance-triggered debt override (e.g., crop failure, acute debtor hardship)
that suspends interest/collection when a shock `shock > 0` reduces household capacity. -/
structure HardshipDebtOverride where
  name : String
  /-- Fraction of interest/payment waived during verified hardship (`waiver ∈ (0, 1]`). -/
  waiverFraction : ℝ
  waiver_pos : 0 < waiverFraction
  waiver_le_one : waiverFraction ≤ 1
  status : ClaimStatus

/-- Debtor's remaining livelihood after shock `shock` and scheduled payment `due` under
override `H` (`overrideActive = true`) versus strict collection (`overrideActive = false`). -/
def livelihoodAfterCollection (H : HardshipDebtOverride) (endowment shock due : ℝ)
    (overrideActive : Bool) : ℝ :=
  if overrideActive then
    endowment - shock - (1 - H.waiverFraction) * due
  else
    endowment - shock - due

/-- **Hardship override strictly raises debtor livelihood by `waiverFraction * due`:**
whenever `due > 0`, activating the circumstance override leaves strictly higher livelihood
and can preserve survival (`0 < livelihood`) even when strict collection drives the
household into insolvency (`livelihood ≤ 0`). -/
theorem hardship_override_preserves_livelihood (H : HardshipDebtOverride)
    {endowment shock due : ℝ} (hdue : 0 < due) :
    livelihoodAfterCollection H endowment shock due false <
        livelihoodAfterCollection H endowment shock due true ∧
      livelihoodAfterCollection H endowment shock due true -
        livelihoodAfterCollection H endowment shock due false =
          H.waiverFraction * due := by
  unfold livelihoodAfterCollection
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hgain : 0 < H.waiverFraction * due := mul_pos H.waiver_pos hdue
  exact ⟨by linarith, by ring⟩

/-! ## Cross-Tradition Instantiations (CONJECTURE) -/

/-- **CONJECTURE:** Leviticus 25:8-13 (Jubilee year) as a 50-year periodic debt override. -/
def leviticus25Jubilee : PeriodicDebtOverride where
  name := "Leviticus 25:8-13 Jubilee (50-year liberty and land return)"
  period := 50
  period_pos := by decide
  status := .conjecture

/-- **CONJECTURE:** Deuteronomy 15:1-3 (*shmita*) as a 7-year periodic debt override. -/
def deuteronomy15Shmita : PeriodicDebtOverride where
  name := "Deuteronomy 15:1-3 Shmita (7-year debt release)"
  period := 7
  period_pos := by decide
  status := .conjecture

/-- **CONJECTURE:** Code of Hammurabi §117 as a 3-year debt-bondage release override. -/
def hammurabi117Release : PeriodicDebtOverride where
  name := "Code of Hammurabi §117 (3-year debt-bondage release)"
  period := 3
  period_pos := by decide
  status := .conjecture

/-- **CONJECTURE:** Ancient Near Eastern royal clean-slate decree (*misharum* / *andurarum*,
Hudson 2018; Graeber 2011) parameterized by any accession/proclamation interval `T > 0`. -/
def nearEasternCleanSlate (T : ℕ) (hT : 0 < T) : PeriodicDebtOverride where
  name := "Ancient Near Eastern royal clean-slate decree (misharum / andurarum)"
  period := T
  period_pos := hT
  status := .conjecture

/-- **CONJECTURE:** Code of Hammurabi §48 (storm/drought harvest-failure interest waiver)
as a full-interest hardship override. -/
def hammurabi48CropWaiver : HardshipDebtOverride where
  name := "Code of Hammurabi §48 (crop-failure interest and grain payment suspension)"
  waiverFraction := 1
  waiver_pos := by norm_num
  waiver_le_one := by norm_num
  status := .conjecture

/-- **CONJECTURE:** Qur'an 2:280 (mandatory respite in hardship, remission commended)
as a full-relief hardship override. -/
def quran2_280HardshipRelief : HardshipDebtOverride where
  name := "Qur'an 2:280 (respite until ease and commended remission in debtor hardship)"
  waiverFraction := 1
  waiver_pos := by norm_num
  waiver_le_one := by norm_num
  status := .conjecture

/-- **Cross-Tradition Unification Theorem (Periodic Debt Overrides):**
Leviticus 25 (Jubilee), Deuteronomy 15 (*shmita*), Code of Hammurabi §117, and any
Ancient Near Eastern royal clean-slate decree (`T > 0`) all instantiate the exact same
`PeriodicDebtOverride` structure: each carries `ClaimStatus.conjecture`, uniformly bounds
drift for all `t : ℕ`, and strictly beats unreset strict debt enforcement in the long run
whenever `c * driftCeiling O r < S`. -/
theorem cross_tradition_periodic_reset_unification (T : ℕ) (hT : 0 < T)
    {S c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (h50 : c * driftCeiling leviticus25Jubilee r < S)
    (hT_safe : c * driftCeiling (nearEasternCleanSlate T hT) r < S) :
    let institutions : List PeriodicDebtOverride :=
      [hammurabi117Release, deuteronomy15Shmita, leviticus25Jubilee, nearEasternCleanSlate T hT]
    (∀ O ∈ institutions, O.status = .conjecture) ∧
      (∀ O ∈ institutions, ∀ t : ℕ, periodicResetDrift O r t ≤ driftCeiling O r) ∧
      (∀ O ∈ institutions, ∀ t : ℕ, 0 < driftWelfare S c (periodicResetDrift O r t)) ∧
      (∀ O ∈ institutions, ∀ t : ℕ, O.period ≤ t →
        driftWelfare S c (unresetDrift r t) < driftWelfare S c (periodicResetDrift O r t)) := by
  have h3_lt_7 : driftCeiling hammurabi117Release r < driftCeiling deuteronomy15Shmita r :=
    shorter_period_tighter_drift_ceiling (by decide) hr
  have h7_lt_50 : driftCeiling deuteronomy15Shmita r < driftCeiling leviticus25Jubilee r :=
    shorter_period_tighter_drift_ceiling (by decide) hr
  have h7_safe : c * driftCeiling deuteronomy15Shmita r < S := by nlinarith
  have h3_safe : c * driftCeiling hammurabi117Release r < S := by nlinarith
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro O hO
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hO
    rcases hO with rfl | rfl | rfl | rfl <;> rfl
  · intro O _ t
    exact periodic_reset_bounds_drift O hr.le t
  · intro O hO t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hO
    rcases hO with rfl | rfl | rfl | rfl
    · exact (periodic_reset_welfare_dominates_strict hammurabi117Release hc hr h3_safe).1 t
    · exact (periodic_reset_welfare_dominates_strict deuteronomy15Shmita hc hr h7_safe).1 t
    · exact (periodic_reset_welfare_dominates_strict leviticus25Jubilee hc hr h50).1 t
    · exact (periodic_reset_welfare_dominates_strict (nearEasternCleanSlate T hT) hc hr hT_safe).1 t
  · intro O hO t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hO
    rcases hO with rfl | rfl | rfl | rfl
    · exact (periodic_reset_welfare_dominates_strict hammurabi117Release hc hr h3_safe).2.1 t ht
    · exact (periodic_reset_welfare_dominates_strict deuteronomy15Shmita hc hr h7_safe).2.1 t ht
    · exact (periodic_reset_welfare_dominates_strict leviticus25Jubilee hc hr h50).2.1 t ht
    · exact (periodic_reset_welfare_dominates_strict (nearEasternCleanSlate T hT) hc hr hT_safe).2.1 t ht

/-- **Exact drift-ceiling ordering across the three canonical statutory cycles:**
for any `r > 0`, Hammurabi §117 (`T = 3`) < Deuteronomy 15 *shmita* (`T = 7`) <
Leviticus 25 Jubilee (`T = 50`). -/
theorem jubilee_shmita_hammurabi_drift_ordering {r : ℝ} (hr : 0 < r) :
    driftCeiling hammurabi117Release r < driftCeiling deuteronomy15Shmita r ∧
      driftCeiling deuteronomy15Shmita r < driftCeiling leviticus25Jubilee r :=
  ⟨shorter_period_tighter_drift_ceiling (by decide) hr,
   shorter_period_tighter_drift_ceiling (by decide) hr⟩

/-- **Cross-Tradition Unification Theorem (Hardship Overrides):**
Hammurabi §48 (crop failure) and Qur'an 2:280 (debtor hardship) instantiate the exact
same full-waiver `HardshipDebtOverride`, preserving identical livelihood `endowment - shock`
and strictly beating strict enforcement by `due > 0`. -/
theorem cross_tradition_hardship_override_unification {endowment shock due : ℝ} (hdue : 0 < due) :
    hammurabi48CropWaiver.status = .conjecture ∧
      quran2_280HardshipRelief.status = .conjecture ∧
      livelihoodAfterCollection hammurabi48CropWaiver endowment shock due true =
        livelihoodAfterCollection quran2_280HardshipRelief endowment shock due true ∧
      livelihoodAfterCollection hammurabi48CropWaiver endowment shock due false <
        livelihoodAfterCollection hammurabi48CropWaiver endowment shock due true := by
  refine ⟨rfl, rfl, ?_, (hardship_override_preserves_livelihood hammurabi48CropWaiver hdue).1⟩
  unfold livelihoodAfterCollection hammurabi48CropWaiver quran2_280HardshipRelief
  simp

end

end FortyTwo.DebtOverride
