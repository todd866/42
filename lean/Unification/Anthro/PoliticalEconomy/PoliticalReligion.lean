/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.PoliticalEconomy.Tiers
import Unification.Anthro.PoliticalEconomy.WeaponsBadges

/-!
# Module 5: Costly Signalling as Political Religion

Models club strictness, interior optimal code strength linked to `Unification.Anthro.Badge`,
mass-society signal inflation, escalating signalling races, and irreversible complicity.

## Main results

1. **Strictness screens free-riders (`strictness_screens_free_riders`):**
   Given club public-good benefit `B > 0` and marginal strictness costs `0 < cHigh < cLow`
   (committed vs free-rider), committed individuals strictly join while free-riders strictly
   stay out if and only if `B / cLow < s ∧ s < B / cHigh`.
2. **Interior optimum of code strength linked to `Badge`
   (`codeWelfare_diff_from_optimum`, `codeWelfare_unique_interior_optimum`,
   `codeWelfare_strictAnti_above_optimum`, `codeWelfare_neg_when_overstretched`,
   `badge_linked_code_optimum`):**
   With code strength `s ≥ 0` reducing classification error `e(s) = e₀ / (1 + s)` in
   `Badge.reliable_badge_benefit` (`M = badgeBenefit ... e₀`) at linear marginal carrying
   cost `c > 0`, net welfare `codeWelfare M c s = M * s / (1 + s) - c * s` satisfies the
   exact identity `codeWelfare M c s* - codeWelfare M c s = c * (s - s*)^2 / (1 + s)` at
   the unique interior optimum `s* = √(M / c) - 1 > 0` (when `M > c`).
3. **Mass-society uniform signal stops separating (`uniform_signal_stops_separating`):**
   When a uniform signal becomes universal across all individuals (pooling), it carries
   zero separation (`¬ SpenceGrafen.Separating`).
4. **Escalating signalling race overshoots the interior optimum
   (`escalating_race_overshoots_optimum`, `escalating_race_turns_negative`):**
   Any constant-step escalation `s_n = s₀ + n * Δ` (`Δ > 0`) crosses `s*` in finitely many
   steps, after which every further escalation strictly reduces net welfare and eventually
   drives net welfare strictly below zero.
5. **Complicity binds irreversibly (`complicity_binds_by_exit_cost`):**
   An irreversible complicity act (`ρ = 0` in `WeaponsBadges.netSignalCost`) imposes an
   exit penalty `exitPenalty > uDefect - uStay`, reversing the individual's preference from
   exit (`uStay < uDefect`) to lock-in (`uDefect - exitPenalty < uStay`).

## Verified references and epistemic status

* E. Gentile (1990), *Fascism as Political Religion*, Journal of Contemporary History
  **25**(2), 229–251, doi `10.1177/002200949002500204`.
* E. Gentile & R. Mallett (2000), *The Sacralisation of Politics: Definitions,
  Interpretations and Reflections on the Question of Secular Religion and Totalitarianism*,
  Politics, Religion & Ideology **1**(1), 18–55, doi `10.1080/14690760008406923`.
* L. R. Iannaccone (1994), *Why Strict Churches Are Strong*, American Journal of Sociology
  **99**(5), 1180–1211, doi `10.1086/230409`.
* R. Sosis (2003), *Why Aren't We All Hutterites? Costly Signaling Theory and Religious
  Behavior*, Human Nature **14**(2), 91–127, doi `10.1007/s12110-003-1000-6`.
* R. Sosis & B. J. Ruffle (2003), *Religious Ritual and Cooperation: Testing for a
  Relationship on Israeli Religious and Secular Kibbutzim*, Current Anthropology **44**(5),
  713–722, doi `10.1086/379260`.
* C. R. Browning (1992), *Ordinary Men: Reserve Police Battalion 101 and the Final
  Solution in Poland* (HarperCollins).

**CONJECTURE (`politicalReligionConjecture`):** Mapping fascist mass-society sacralization
(Gentile 1990, 2000), strict religious sects (Iannaccone 1994; Sosis 2003), and Reserve
Police Battalion 101 complicity (Browning 1992) onto these signalling equations is an
empirical parameterisation, not a theorem of this module.
-/

namespace Unification.Anthro.PoliticalEconomy.PoliticalReligion

noncomputable section

open Finset BigOperators
open Unification.Signalling.Classical
open Unification.Anthro.Badge

/-- Epistemic status tag for empirical identifications in this module. -/
def politicalReligionConjecture : ClaimStatus := .conjecture

section FreeRiderScreening

/-- Net payoff of joining a strict club of benefit `B` and strictness `s` for an
individual with marginal strictness cost `cType`. -/
def clubJoinPayoff (B cType s : ℝ) : ℝ :=
  B - cType * s

/-- **Iannaccone–Sosis strictness screening theorem:**
When free-riders face strictly higher marginal strictness cost than committed types
(`0 < cHigh < cLow`), strictness `s` strictly screens free-riders out while keeping
committed individuals in if and only if `B / cLow < s ∧ s < B / cHigh`. -/
theorem strictness_screens_free_riders {B cHigh cLow s : ℝ}
    (hcH : 0 < cHigh) (hcL : 0 < cLow) :
    (0 < clubJoinPayoff B cHigh s ∧ clubJoinPayoff B cLow s < 0) ↔
      B / cLow < s ∧ s < B / cHigh := by
  unfold clubJoinPayoff
  rw [div_lt_iff₀ hcL, lt_div_iff₀ hcH]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Existence of a non-empty screening window whenever `0 < B` and `0 < cHigh < cLow`. -/
theorem screening_window_nonempty {B cHigh cLow : ℝ}
    (hB : 0 < B) (hcH : 0 < cHigh) (hdiff : cHigh < cLow) :
    ∃ s : ℝ, 0 < clubJoinPayoff B cHigh s ∧ clubJoinPayoff B cLow s < 0 := by
  have hcL : 0 < cLow := lt_trans hcH hdiff
  have hlt : B / cLow < B / cHigh := div_lt_div_of_pos_left hB hcH hdiff
  refine ⟨(B / cLow + B / cHigh) / 2, ?_⟩
  rw [strictness_screens_free_riders hcH hcL]
  exact ⟨by linarith, by linarith⟩

end FreeRiderScreening

section InteriorOptimumAndRace

/-- Net welfare of code strength `s ≥ 0` with gross badge-saving ceiling `M > 0`
and linear marginal carrying cost `c > 0`:
`M * s / (1 + s) - c * s`. -/
def codeWelfare (M c s : ℝ) : ℝ :=
  M * s / (1 + s) - c * s

/-- Interior optimal code strength `s* = √(M / c) - 1`. -/
def optimalCodeStrength (M c : ℝ) : ℝ :=
  Real.sqrt (M / c) - 1

/-- Under `0 < c < M`, the optimal code strength is strictly positive (`0 < s*`). -/
theorem optimalCodeStrength_pos {M c : ℝ} (hc : 0 < c) (hM : c < M) :
    0 < optimalCodeStrength M c := by
  unfold optimalCodeStrength
  have h1 : 1 < M / c := (one_lt_div hc).mpr hM
  have hsq : 1 < Real.sqrt (M / c) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one h1
  linarith

/-- **Exact quadratic-over-linear optimality identity:**
For `0 < c < M` and any `s > -1`, the shortfall of `codeWelfare M c s` below the interior
optimum `s* = optimalCodeStrength M c` is exactly `c * (s - s*)^2 / (1 + s)`. -/
theorem codeWelfare_diff_from_optimum {M c s : ℝ} (hc : 0 < c) (hM : c < M) (hs : -1 < s) :
    codeWelfare M c (optimalCodeStrength M c) - codeWelfare M c s =
      c * (s - optimalCodeStrength M c) ^ 2 / (1 + s) := by
  set r := Real.sqrt (M / c)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos (lt_trans hc hM) hc)
  have hr_sq : r ^ 2 = M / c := Real.sq_sqrt (le_of_lt (div_pos (lt_trans hc hM) hc))
  have hM_eq : M = c * r ^ 2 := by
    rw [hr_sq]
    exact (mul_div_cancel₀ M hc.ne').symm
  have hs1 : 1 + s ≠ 0 := by linarith
  have hopt : optimalCodeStrength M c = r - 1 := rfl
  rw [hopt]
  unfold codeWelfare
  rw [hM_eq]
  have h1r : 1 + (r - 1) = r := by ring
  rw [h1r]
  field_simp [hr_pos.ne', hs1]
  ring

/-- **Unique global interior optimum of code strength:**
For `0 < c < M`, `optimalCodeStrength M c > 0` uniquely maximizes `codeWelfare M c s`
over all `s ≥ 0`. -/
theorem codeWelfare_unique_interior_optimum {M c s : ℝ} (hc : 0 < c) (hM : c < M) (hs : 0 ≤ s) :
    codeWelfare M c s ≤ codeWelfare M c (optimalCodeStrength M c) ∧
      (s ≠ optimalCodeStrength M c →
        codeWelfare M c s < codeWelfare M c (optimalCodeStrength M c)) := by
  have hs1 : 0 < 1 + s := by linarith
  have hdiff := codeWelfare_diff_from_optimum hc hM (by linarith : -1 < s)
  constructor
  · have hnn : 0 ≤ c * (s - optimalCodeStrength M c) ^ 2 / (1 + s) :=
      div_nonneg (mul_nonneg hc.le (sq_nonneg _)) hs1.le
    linarith
  · intro hne
    have hpos : 0 < c * (s - optimalCodeStrength M c) ^ 2 / (1 + s) :=
      div_pos (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hs1
    linarith

/-- **Link to `Unification.Anthro.Badge`:**
When `M = badgeBenefit P label focal partners cFP cFN e₀` exceeds the marginal carrying
cost `c`, the badge-benefit code welfare attains its unique interior optimum at
`optimalCodeStrength (badgeBenefit ...) c > 0`. -/
theorem badge_linked_code_optimum {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    {s : Finset ι} (P : Finpartition s) {label : Finset ι → σ}
    (focal : ↥s) (partners : Unification.Landauer.ProbDist (↥s))
    {cFP cFN e₀ c codeStr : ℝ}
    (hc : 0 < c)
    (hM : c < badgeBenefit P label focal partners cFP cFN e₀)
    (hcode : 0 ≤ codeStr) :
    codeWelfare (badgeBenefit P label focal partners cFP cFN e₀) c codeStr ≤
      codeWelfare (badgeBenefit P label focal partners cFP cFN e₀) c
        (optimalCodeStrength (badgeBenefit P label focal partners cFP cFN e₀) c) :=
  (codeWelfare_unique_interior_optimum hc hM hcode).1

/-- Past the interior optimum `s*`, further increases in code strength strictly reduce
net welfare (`codeWelfare M c s₂ < codeWelfare M c s₁` for `s* ≤ s₁ < s₂`). -/
theorem codeWelfare_strictAnti_above_optimum {M c s₁ s₂ : ℝ}
    (hc : 0 < c) (hM : c < M)
    (h1 : optimalCodeStrength M c ≤ s₁) (h12 : s₁ < s₂) :
    codeWelfare M c s₂ < codeWelfare M c s₁ := by
  have hsopt_pos : 0 < optimalCodeStrength M c := optimalCodeStrength_pos hc hM
  have h1p : 0 < 1 + s₁ := by linarith
  have h2p : 0 < 1 + s₂ := by linarith
  have hprod : M < c * (1 + s₁) * (1 + s₂) := by
    have hr : Real.sqrt (M / c) ≤ 1 + s₁ := by
      unfold optimalCodeStrength at h1
      linarith
    have hr2 : Real.sqrt (M / c) < 1 + s₂ := lt_of_le_of_lt hr (by linarith)
    have hsq : M / c < (1 + s₁) * (1 + s₂) := by
      have hnonneg : 0 ≤ Real.sqrt (M / c) := Real.sqrt_nonneg _
      have hmul : Real.sqrt (M / c) * Real.sqrt (M / c) < (1 + s₁) * (1 + s₂) := by
        nlinarith
      rwa [Real.mul_self_sqrt (le_of_lt (div_pos (lt_trans hc hM) hc))] at hmul
    have hmulc := (div_lt_iff₀ hc).mp hsq
    linarith
  unfold codeWelfare
  have hsub :
      (M * s₁ / (1 + s₁) - c * s₁) - (M * s₂ / (1 + s₂) - c * s₂) =
        (s₂ - s₁) * (c * (1 + s₁) * (1 + s₂) - M) / ((1 + s₁) * (1 + s₂)) := by
    field_simp [h1p.ne', h2p.ne']
    ring
  have hpos : 0 < (s₂ - s₁) * (c * (1 + s₁) * (1 + s₂) - M) / ((1 + s₁) * (1 + s₂)) :=
    div_pos (mul_pos (sub_pos.mpr h12) (sub_pos.mpr hprod)) (mul_pos h1p h2p)
  linarith

/-- Once code strength exceeds `M / c - 1`, net welfare turns strictly negative. -/
theorem codeWelfare_neg_when_overstretched {M c s : ℝ}
    (hc : 0 < c) (hs : 0 < s) (hover : M / c - 1 < s) :
    codeWelfare M c s < 0 := by
  have h1s : 0 < 1 + s := by linarith
  have hMlt : M < c * (1 + s) := by
    have : M / c < 1 + s := by linarith
    have := (div_lt_iff₀ hc).mp this
    linarith
  unfold codeWelfare
  have hrewrite : M * s / (1 + s) - c * s = s * (M - c * (1 + s)) / (1 + s) := by
    field_simp [h1s.ne']
  rw [hrewrite]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs (sub_neg.mpr hMlt)) h1s

/-- **Mass-society uniform signal stops separating:**
Any uniform signal displayed identically by all individuals (`fun _ => m`) is pooling
and cannot be a separating strategy in `SpenceGrafen`. -/
theorem uniform_signal_stops_separating (m : Msg) :
    SpenceGrafen.Pooling (fun _ : SenderType => m) ∧
      ¬ SpenceGrafen.Separating (fun _ : SenderType => m) :=
  ⟨rfl, fun h => h rfl⟩

/-- Positional signalling race advancing by step `Δ > 0` per round. -/
def raceLevel (s₀ Δ : ℝ) (n : ℕ) : ℝ :=
  s₀ + (n : ℝ) * Δ

/-- **Escalating signalling race overshoots the interior optimum:**
For any starting strictness `s₀`, positive escalation step `Δ > 0`, and `0 < c < M`,
there exists a finite round `N` after which every round lies strictly above `s*`,
strictly below optimal welfare, and strictly declining on each step. -/
theorem escalating_race_overshoots_optimum {M c s₀ Δ : ℝ}
    (hc : 0 < c) (hM : c < M) (hΔ : 0 < Δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      optimalCodeStrength M c < raceLevel s₀ Δ n ∧
        codeWelfare M c (raceLevel s₀ Δ (n + 1)) < codeWelfare M c (raceLevel s₀ Δ n) ∧
        codeWelfare M c (raceLevel s₀ Δ n) < codeWelfare M c (optimalCodeStrength M c) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((optimalCodeStrength M c - s₀) / Δ)
  refine ⟨N, fun n hn => ?_⟩
  have hn_real : (optimalCodeStrength M c - s₀) / Δ < (n : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hgt : optimalCodeStrength M c < raceLevel s₀ Δ n := by
    unfold raceLevel
    have hmul := (div_lt_iff₀ hΔ).mp hn_real
    linarith
  have hstep : raceLevel s₀ Δ n < raceLevel s₀ Δ (n + 1) := by
    unfold raceLevel
    push_cast
    linarith
  have hopt_pos : 0 < optimalCodeStrength M c := optimalCodeStrength_pos hc hM
  refine ⟨hgt, codeWelfare_strictAnti_above_optimum hc hM hgt.le hstep, ?_⟩
  exact (codeWelfare_unique_interior_optimum hc hM (by linarith)).2 (ne_of_gt hgt)

/-- **Escalating race eventually drives net welfare strictly negative.** -/
theorem escalating_race_turns_negative {M c s₀ Δ : ℝ}
    (hc : 0 < c) (hM : c < M) (hΔ : 0 < Δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → codeWelfare M c (raceLevel s₀ Δ n) < 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((M / c - 1 - s₀) / Δ)
  refine ⟨N, fun n hn => ?_⟩
  have hn_real : (M / c - 1 - s₀) / Δ < (n : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
  have hover : M / c - 1 < raceLevel s₀ Δ n := by
    unfold raceLevel
    have hmul := (div_lt_iff₀ hΔ).mp hn_real
    linarith
  have hpos : 0 < raceLevel s₀ Δ n := by
    have h1 : 1 < M / c := (one_lt_div hc).mpr hM
    linarith
  exact codeWelfare_neg_when_overstretched hc hpos hover

end InteriorOptimumAndRace

section Complicity

/-- Post-complicity outside option after an irreversible complicity act with exit
penalty `exitPenalty` and retractability `ρ ∈ [0, 1]`:
retained penalty is `WeaponsBadges.netSignalCost exitPenalty ρ = (1 - ρ) * exitPenalty`. -/
def postComplicityDefectPayoff (uDefect exitPenalty ρ : ℝ) : ℝ :=
  uDefect - WeaponsBadges.netSignalCost exitPenalty ρ

/-- **Complicity binds by irreversible exit cost:**
Even if an individual strictly preferred to defect before complicity (`uStay < uDefect`),
executing an irreversible complicity act (`ρ = 0`) with `exitPenalty > uDefect - uStay`
reverses the ordering so staying strictly dominates defecting (`postComplicityDefectPayoff < uStay`). -/
theorem complicity_binds_by_exit_cost {uStay uDefect exitPenalty : ℝ}
    (hbind : uDefect - uStay < exitPenalty) :
    postComplicityDefectPayoff uDefect exitPenalty 0 < uStay := by
  unfold postComplicityDefectPayoff WeaponsBadges.netSignalCost
  linarith

/-- Irreversibility (`ρ = 0`) maximizes the binding exit penalty over all `ρ ∈ [0, 1]`. -/
theorem irreversible_complicity_strongest_lockin {uDefect exitPenalty ρ : ℝ}
    (hpen : 0 ≤ exitPenalty) (hρ : 0 ≤ ρ) :
    postComplicityDefectPayoff uDefect exitPenalty 0 ≤
      postComplicityDefectPayoff uDefect exitPenalty ρ := by
  unfold postComplicityDefectPayoff WeaponsBadges.netSignalCost
  nlinarith

end Complicity

end

end Unification.Anthro.PoliticalEconomy.PoliticalReligion
