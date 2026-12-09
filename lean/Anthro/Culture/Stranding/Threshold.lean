/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Culture.Tasmania
import Anthro.Culture.Ratchet
import Anthro.Culture.Stranding.Equilibrium

/-!
# High-Skill Technology Thresholds and Hysteresis

Target 3 of the coastal network contraction module (`Anthro.Culture.Stranding`).
A high-skill technology requiring skill level `z_req` (for example, long-distance
open-ocean voyaging) is maintained iff the population's equilibrium skill is at least
`z_req`. Once lost, re-acquiring the technology without living practitioners incurs a
stated relearning shortfall `r > 0`, making loss hysteretic: restoring ecological yield to
its pre-contraction level does not restore the technology until effective connected
population `N_eff` crosses the strictly higher relearning threshold.

## Model (DEFINITION)

* `Maintained L z_req N_eff`: `z_req ≤ equilibriumSkill L N_eff`.
* `maintThreshold L z_req = Tasmania.nstar (shortfallAt L z_req) L.dispersion`: minimum
  effective connected population needed to maintain a present technology of skill `z_req`.
* `relearnThreshold L z_req r = Tasmania.nstar (shortfallAt L z_req + r) L.dispersion`:
  minimum effective connected population needed to re-acquire a lost technology under
  additional relearning shortfall `r > 0`.
* `criticalYield L z_req c = maintThreshold L z_req / c` and
  `relearnYield L z_req r c = relearnThreshold L z_req r / c`: corresponding yield
  thresholds under `effectivePop y c = y * c`.
* `techStep L z_req r N_eff present`: one-step presence update — a present technology
  persists iff `maintThreshold L z_req ≤ N_eff`; an absent technology is re-acquired iff
  `relearnThreshold L z_req r ≤ N_eff`.

## Main results (PROVED unless marked)

* `maintained_iff_maintThreshold_le`: for `N_eff > 0`, a technology is maintained iff
  `maintThreshold L z_req ≤ N_eff`.
* `maintained_iff_criticalYield_le`, `lost_iff_lt_criticalYield`: under `effectivePop`,
  there is an exact critical yield below which the technology is lost.
* `criticalYield_strictAnti_conn`: lower connectivity strictly raises the critical yield.
* `criticalYield_exp_scaling`: raising required skill by `Δz` multiplies critical yield by
  `exp (κ Δz / β)` (via `Anthro.Culture.Tasmania.nstar_add`).
* `relearnThreshold_eq_exp_mul`, `relearnThreshold_gt_maintThreshold`,
  `relearnYield_gt_criticalYield`: for any `r > 0`, the relearning threshold exceeds the
  maintenance threshold by the factor `exp (r / β) > 1`.
* `hysteresis_window_bistable`: for any `N_eff ∈ [maintThreshold, relearnThreshold)`, both
  presence (`true`) and absence (`false`) are fixed points of `techStep`.
* `hysteresis_restoration_fails_below_relearnYield`: dropping yield below `criticalYield`
  and then restoring it to a level `y_hi ∈ [criticalYield, relearnYield)` leaves the
  technology absent; only `y_rec ≥ relearnYield` (`reacquisition_above_relearnYield`)
  restores it.
* `ratchet_zero_reinvention_stays_lost`: parallel in `Anthro.Culture.Ratchet` — with zero
  re-invention (`μ = 0`), a lost component (`p₀ = 0`) stays at `0` for all generations and
  any positive holding probability with `ρ < 1` decays to `0`.
-/

namespace Anthro.Culture.Stranding

open Classical Filter Topology Real Anthro.Culture.Tasmania Anthro.Culture.Ratchet

noncomputable section

/-- DEFINITION. A technology requiring skill `z_req` is maintained at effective connected
population `N_eff` (with learning ability `L`) iff `z_req ≤ equilibriumSkill L N_eff`. -/
def Maintained (L : LearningAbility) (z_req N_eff : ℝ) : Prop :=
  z_req ≤ equilibriumSkill L N_eff

/-- DEFINITION. Critical effective connected population to maintain a present technology
requiring skill `z_req`: `N_maint = Tasmania.nstar (α₀ + κ z_req) β`. -/
def maintThreshold (L : LearningAbility) (z_req : ℝ) : ℝ :=
  nstar (shortfallAt L z_req) L.dispersion

/-- DEFINITION. Critical effective connected population to re-acquire a lost technology
requiring skill `z_req` under relearning shortfall `r`:
`N_relearn = Tasmania.nstar (α₀ + κ z_req + r) β`. -/
def relearnThreshold (L : LearningAbility) (z_req r : ℝ) : ℝ :=
  nstar (shortfallAt L z_req + r) L.dispersion

/-- DEFINITION. Critical ecological yield to maintain a technology at connectivity `c`
under `effectivePop y c = y * c`. -/
def criticalYield (L : LearningAbility) (z_req c : ℝ) : ℝ :=
  maintThreshold L z_req / c

/-- DEFINITION. Ecological yield required to re-acquire a lost technology at connectivity
`c` under relearning shortfall `r` and `effectivePop y c = y * c`. -/
def relearnYield (L : LearningAbility) (z_req r c : ℝ) : ℝ :=
  relearnThreshold L z_req r / c

/-- PROVED (helper). `maintThreshold` is strictly positive. -/
lemma maintThreshold_pos (L : LearningAbility) (z_req : ℝ) :
    0 < maintThreshold L z_req :=
  Real.exp_pos _

/-- PROVED. For `N_eff > 0`, a technology requiring skill `z_req` is maintained iff
`maintThreshold L z_req ≤ N_eff`. -/
theorem maintained_iff_maintThreshold_le (L : LearningAbility) (z_req : ℝ) {N_eff : ℝ}
    (hN : 0 < N_eff) :
    Maintained L z_req N_eff ↔ maintThreshold L z_req ≤ N_eff := by
  unfold Maintained equilibriumSkill maintThreshold nstar shortfallAt
  rw [le_div_iff₀ L.hκ, ← Real.le_log_iff_exp_le hN, sub_le_iff_le_add,
    div_le_iff₀ L.hβ]
  constructor <;> intro h <;> linarith

/-- PROVED. Under `effectivePop y c = y * c` (`y > 0`, `c > 0`), a technology requiring
skill `z_req` is maintained iff ecological yield is at least `criticalYield L z_req c`. -/
theorem maintained_iff_criticalYield_le (L : LearningAbility) (z_req : ℝ) {y c : ℝ}
    (hy : 0 < y) (hc : 0 < c) :
    Maintained L z_req (effectivePop y c) ↔ criticalYield L z_req c ≤ y := by
  rw [maintained_iff_maintThreshold_le L z_req (effectivePop_pos hy hc)]
  unfold criticalYield effectivePop
  rw [div_le_iff₀ hc]

/-- PROVED. Under `effectivePop y c = y * c` (`y > 0`, `c > 0`), a technology requiring
skill `z_req` is lost iff ecological yield falls strictly below `criticalYield L z_req c`. -/
theorem lost_iff_lt_criticalYield (L : LearningAbility) (z_req : ℝ) {y c : ℝ}
    (hy : 0 < y) (hc : 0 < c) :
    ¬ Maintained L z_req (effectivePop y c) ↔ y < criticalYield L z_req c := by
  rw [maintained_iff_criticalYield_le L z_req hy hc, not_le]

/-- PROVED. Lower network connectivity strictly raises the critical ecological yield
required to sustain a technology of skill `z_req`. -/
theorem criticalYield_strictAnti_conn (L : LearningAbility) (z_req : ℝ) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc : c₁ < c₂) :
    criticalYield L z_req c₂ < criticalYield L z_req c₁ :=
  div_lt_div_of_pos_left (maintThreshold_pos L z_req) hc₁ hc

/-- PROVED. Raising required skill by `Δz` multiplies the critical ecological yield by
`exp (κ Δz / β)` (via `Anthro.Culture.Tasmania.nstar_add`). -/
theorem criticalYield_exp_scaling (L : LearningAbility) (z_req Δz c : ℝ) :
    criticalYield L (z_req + Δz) c =
      Real.exp (L.difficultySlope * Δz / L.dispersion) * criticalYield L z_req c := by
  unfold criticalYield maintThreshold shortfallAt
  have hrew : L.baseShortfall + L.difficultySlope * (z_req + Δz) =
      (L.baseShortfall + L.difficultySlope * z_req) +
        (L.difficultySlope * Δz / L.dispersion) * L.dispersion := by
    have hβ : L.dispersion ≠ 0 := L.hβ.ne'
    field_simp [hβ]
    ring
  rw [hrew, nstar_add L.hβ, mul_div_assoc]

/-- PROVED. Under relearning shortfall `r`, the relearning population threshold equals
`exp (r / β)` times the maintenance threshold (via `Anthro.Culture.Tasmania.nstar_add`). -/
theorem relearnThreshold_eq_exp_mul (L : LearningAbility) (z_req r : ℝ) :
    relearnThreshold L z_req r =
      Real.exp (r / L.dispersion) * maintThreshold L z_req := by
  unfold relearnThreshold maintThreshold
  have hrew : shortfallAt L z_req + r =
      shortfallAt L z_req + (r / L.dispersion) * L.dispersion := by
    have hβ : L.dispersion ≠ 0 := L.hβ.ne'
    field_simp [hβ]
  rw [hrew, nstar_add L.hβ]

/-- PROVED. Whenever relearning without living practitioners carries a positive shortfall
`r > 0`, the relearning population threshold strictly exceeds the maintenance threshold. -/
theorem relearnThreshold_gt_maintThreshold (L : LearningAbility) (z_req : ℝ) {r : ℝ}
    (hr : 0 < r) :
    maintThreshold L z_req < relearnThreshold L z_req r := by
  rw [relearnThreshold_eq_exp_mul]
  have hexp : 1 < Real.exp (r / L.dispersion) := Real.one_lt_exp_iff.mpr (div_pos hr L.hβ)
  have hm : 0 < maintThreshold L z_req := maintThreshold_pos L z_req
  nlinarith

/-- PROVED. At any positive connectivity `c > 0`, a positive relearning shortfall `r > 0`
makes `relearnYield` strictly greater than `criticalYield`. -/
theorem relearnYield_gt_criticalYield (L : LearningAbility) (z_req : ℝ) {r c : ℝ}
    (hr : 0 < r) (hc : 0 < c) :
    criticalYield L z_req c < relearnYield L z_req r c :=
  div_lt_div_of_pos_right (relearnThreshold_gt_maintThreshold L z_req hr) hc

/-- DEFINITION. One-step regime update for technology presence under effective connected
population `N_eff` and relearning shortfall `r`: if present, it persists iff
`maintThreshold L z_req ≤ N_eff`; if absent, it is re-acquired iff
`relearnThreshold L z_req r ≤ N_eff`. -/
def techStep (L : LearningAbility) (z_req r N_eff : ℝ) (present : Bool) : Bool :=
  if present then
    if maintThreshold L z_req ≤ N_eff then true else false
  else
    if relearnThreshold L z_req r ≤ N_eff then true else false

/-- PROVED. Bistability in the hysteresis band: for any `N_eff` with
`maintThreshold L z_req ≤ N_eff < relearnThreshold L z_req r`, a present technology
persists while a lost technology stays absent. -/
theorem hysteresis_window_bistable (L : LearningAbility) (z_req r N_eff : ℝ)
    (hlo : maintThreshold L z_req ≤ N_eff) (hhi : N_eff < relearnThreshold L z_req r) :
    techStep L z_req r N_eff true = true ∧ techStep L z_req r N_eff false = false := by
  unfold techStep
  have hnot : ¬ relearnThreshold L z_req r ≤ N_eff := not_le.mpr hhi
  simp [hlo, hnot]

/-- PROVED. Hysteresis of technological loss under yield restoration:
starting present at `y_hi ∈ [criticalYield, relearnYield)` (where the technology persists),
a drop in ecological yield to `y_lo < criticalYield` causes loss, and restoring yield all
the way back to `y_hi` does NOT restore the technology (at constant `LearningAbility` `L`
and connectivity `c > 0`). -/
theorem hysteresis_restoration_fails_below_relearnYield
    (L : LearningAbility) (z_req : ℝ) {r c y_lo y_hi : ℝ}
    (hc : 0 < c)
    (hlo : y_lo < criticalYield L z_req c)
    (hhi_lo : criticalYield L z_req c ≤ y_hi)
    (hhi_hi : y_hi < relearnYield L z_req r c) :
    techStep L z_req r (effectivePop y_hi c) true = true ∧
      techStep L z_req r (effectivePop y_lo c) true = false ∧
      techStep L z_req r (effectivePop y_hi c)
        (techStep L z_req r (effectivePop y_lo c)
          (techStep L z_req r (effectivePop y_hi c) true)) = false := by
  have h1 : maintThreshold L z_req ≤ effectivePop y_hi c := by
    unfold criticalYield effectivePop at *
    have := (div_le_iff₀ hc).mp hhi_lo
    linarith
  have h2 : effectivePop y_lo c < maintThreshold L z_req := by
    unfold criticalYield effectivePop at *
    have := (lt_div_iff₀ hc).mp hlo
    linarith
  have h3 : effectivePop y_hi c < relearnThreshold L z_req r := by
    unfold relearnYield effectivePop at *
    have := (lt_div_iff₀ hc).mp hhi_hi
    linarith
  have hstep1 : techStep L z_req r (effectivePop y_hi c) true = true :=
    (hysteresis_window_bistable L z_req r (effectivePop y_hi c) h1 h3).1
  have hstep2 : techStep L z_req r (effectivePop y_lo c) true = false := by
    unfold techStep
    have hnot : ¬ maintThreshold L z_req ≤ effectivePop y_lo c := not_le.mpr h2
    simp [hnot]
  have hstep3 : techStep L z_req r (effectivePop y_hi c) false = false :=
    (hysteresis_window_bistable L z_req r (effectivePop y_hi c) h1 h3).2
  refine ⟨hstep1, hstep2, ?_⟩
  rw [hstep1, hstep2, hstep3]

/-- PROVED. Re-acquisition occurs once ecological yield reaches or exceeds the higher
relearning yield `relearnYield L z_req r c` (equivalently `N_eff ≥ relearnThreshold`). -/
theorem reacquisition_above_relearnYield (L : LearningAbility) (z_req : ℝ) {r c y_rec : ℝ}
    (hc : 0 < c) (hrec : relearnYield L z_req r c ≤ y_rec) :
    techStep L z_req r (effectivePop y_rec c) false = true := by
  unfold techStep
  have hge : relearnThreshold L z_req r ≤ effectivePop y_rec c := by
    unfold relearnYield effectivePop at *
    have := (div_le_iff₀ hc).mp hrec
    linarith
  simp [hge]

/-- PROVED. Ratchet parallel (`Anthro.Culture.Ratchet`): without independent re-invention
(`μ = 0`), a component already lost (`p₀ = 0`) remains at `0` for every generation `t`,
and from any initial holding probability `p₀` with `0 ≤ ρ < 1`, the trajectory decays to
`0` (`no_invention_collapse`). -/
theorem ratchet_zero_reinvention_stays_lost {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    (∀ t : ℕ, trajA ρ 0 0 t = 0) ∧
      (∀ p₀ : ℝ, Tendsto (trajA ρ 0 p₀) atTop (𝓝 0)) := by
  refine ⟨?_, fun p₀ => no_invention_collapse hρ0 hρ1 p₀⟩
  intro t
  induction t with
  | zero => rfl
  | succ t ih => simp [trajA, stepA, ih]

end

end Anthro.Culture.Stranding
