/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.StateFormation.Yield
import Mathlib.Tactic

/-!
# Three-level trophic chain: apex predators, herbivores, and vegetation

Coupled Lotka–Volterra equilibrium model of four populations in equations (not agents):
vegetation cover `V`, mid-sized herbivores `H_m`, megaherbivores `H_M` (size-escaped from
predation), and apex predators `P`. Vegetation regeneration uses
`Unification.StateFormation.Yield.LogisticReservoir` from the upstream `whole` library.

## Equations (DEFINITION)

* Vegetation: `dV/dt = veg.netDrift (g_m * H_m + g_M * H_M) V`
  `= r_V * V * (1 - V / K_V) - (g_m * H_m + g_M * H_M) * V`.
* Mid-sized herbivores (with self-limitation `c_m > 0`):
  `dH_m/dt = H_m * (e_m * g_m * V - d_m - c_m * H_m - a * P)`.
* Megaherbivores (escaped from predation):
  `dH_M/dt = r_M * H_M * (1 - H_M / K_M)` (equilibrium `K_M` when present, `0` when absent).
* Apex predators (preying on mid-sized herbivores):
  `dP/dt = P * (e_P * a * H_m - d_P)`.

## Regimes and main results

The four presence/absence regimes of `(P, H_M)` are `intact`, `predRemoved`, `megaRemoved`,
and `bothRemoved`. Under positivity of parameters (`Params`) and interior viability
(`Viable`: intact vegetation, mid-sized herbivores, and apex predators are strictly positive):

* `eq_is_zero_drift` (PROVED): in each of the four regimes, the closed-form state
  `(V*, H_m*, H_M*, P*)` is a zero of all four drift equations; `intact_eq_unique` and
  `predRemoved_eq_unique` (PROVED) establish uniqueness of the intact and predator-removed
  positive equilibria (using `Unification.StateFormation.Yield.netDrift_eq_zero_iff`).
* `remove_pred_trophic_cascade` (PROVED): removing `P` from `intact` strictly raises `H_m`
  and strictly lowers `V` by `g_m * a * P_intact / D`, where `D = (r_V / K_V) * c_m + e_m * g_m^2`.
  The same cascade holds when `H_M` is already absent (`remove_pred_without_mega_cascade`).
* `remove_mega_with_pred_raises_veg`, `remove_mega_without_pred_raises_veg` (PROVED):
  removing `H_M` strictly raises `V` whether `P` is present or already gone (under-grazing).
  Moreover, the gain is strictly smaller when `P` is already gone
  (`remove_mega_gain_smaller_without_pred`) because `H_m` expands into the vacated forage.
* `remove_both_veg_diff`, `remove_both_lowers_veg_iff`, `remove_both_raises_veg_iff` (PROVED):
  the exact net vegetation change from removing both `P` and `H_M` is
  `V_both - V_intact = (c_m * g_M * K_M - g_m * a * P_intact) / D`.
  Removing both lowers `V` iff `c_m * g_M * K_M < g_m * a * P_intact`, and raises `V` iff
  `g_m * a * P_intact < c_m * g_M * K_M`.
* **Timing sequences** (`seq_pred_first`, `seq_mega_first`, PROVED):
  - Predators first, then megaherbivores (`intact → predRemoved → bothRemoved`):
    a strict `V` dip followed by a strict `V` rise (`V 1 < V 0 ∧ V 1 < V 2`).
  - Megaherbivores first, then predators (`intact → megaRemoved → bothRemoved`):
    an immediate strict `V` rise with fuel accumulation (`V 0 < V 1`, `fuel (V 0) < fuel (V 1)`),
    followed by a strict `V` drop (`V 2 < V 1`) when predators are later removed.
-/

namespace Anthro.Ecology.TrophicAnchor.TrophicChain

open Unification.StateFormation.Yield

noncomputable section

/-- DEFINITION. Parameters of the four-compartment trophic chain (`V, H_m, H_M, P`).
Species are populations in differential equations, not agents. -/
structure Params where
  /-- Logistic regeneration of vegetation cover `V`. -/
  veg : LogisticReservoir
  /-- Per-capita grazing rate of mid-sized herbivores `H_m` on `V`. -/
  g_m : ℝ
  /-- Per-capita grazing rate of megaherbivores `H_M` on `V`. -/
  g_M : ℝ
  /-- Conversion efficiency of vegetation into mid-sized herbivores. -/
  e_m : ℝ
  /-- Natural mortality rate of mid-sized herbivores. -/
  d_m : ℝ
  /-- Self-limitation (density-dependent crowding) of mid-sized herbivores. -/
  c_m : ℝ
  /-- Carrying capacity of megaherbivores (size-escaped from predation). -/
  K_M : ℝ
  /-- Intrinsic growth rate of megaherbivores. -/
  r_M : ℝ
  /-- Attack rate of apex predators `P` on mid-sized herbivores `H_m`. -/
  a : ℝ
  /-- Conversion efficiency of mid-sized herbivores into apex predators. -/
  e_P : ℝ
  /-- Natural mortality rate of apex predators. -/
  d_P : ℝ
  hg_m : 0 < g_m
  hg_M : 0 < g_M
  he_m : 0 < e_m
  hd_m : 0 < d_m
  hc_m : 0 < c_m
  hK_M : 0 < K_M
  hr_M : 0 < r_M
  ha : 0 < a
  he_P : 0 < e_P
  hd_P : 0 < d_P

/-- DEFINITION. Community presence/absence regime for apex predators `P` and megaherbivores `H_M`. -/
inductive Regime where
  | intact
  | predRemoved
  | megaRemoved
  | bothRemoved
  deriving DecidableEq, Repr

namespace Params

variable (p : Params)

/-- DEFINITION. Grazing mortality rate `τ = g_m * H_m + g_M * H_M` on vegetation. -/
def grazingRate (H_m H_M : ℝ) : ℝ := p.g_m * H_m + p.g_M * H_M

/-- DEFINITION. Vegetation drift `dV/dt = veg.netDrift (g_m * H_m + g_M * H_M) V`. -/
def dVdt (V H_m H_M : ℝ) : ℝ := p.veg.netDrift (p.grazingRate H_m H_M) V

/-- DEFINITION. Mid-sized herbivore drift `dH_m/dt`. -/
def dHmdt (V H_m P : ℝ) : ℝ := H_m * (p.e_m * p.g_m * V - p.d_m - p.c_m * H_m - p.a * P)

/-- DEFINITION. Megaherbivore drift `dH_M/dt`. -/
def dHMdt (H_M : ℝ) : ℝ := p.r_M * H_M * (1 - H_M / p.K_M)

/-- DEFINITION. Apex predator drift `dP/dt`. -/
def dPdt (H_m P : ℝ) : ℝ := P * (p.e_P * p.a * H_m - p.d_P)

/-- DEFINITION. Coupled vegetation–herbivore Jacobian denominator
`D = (r_V / K_V) * c_m + e_m * g_m^2`. -/
def denom : ℝ := (p.veg.r / p.veg.K) * p.c_m + p.e_m * p.g_m ^ 2

/-- PROVED. `D > 0`. -/
theorem denom_pos : 0 < p.denom := by
  unfold denom
  have h1 : 0 < (p.veg.r / p.veg.K) * p.c_m := mul_pos (div_pos p.veg.hr p.veg.hK) p.hc_m
  have h2 : 0 < p.e_m * p.g_m ^ 2 := mul_pos p.he_m (sq_pos_of_pos p.hg_m)
  linarith

/-- DEFINITION. Top-down pinned mid-sized herbivore equilibrium when `P > 0`: `d_P / (e_P * a)`. -/
def HmWithPred : ℝ := p.d_P / (p.e_P * p.a)

/-- PROVED. `HmWithPred > 0`. -/
theorem HmWithPred_pos : 0 < p.HmWithPred :=
  div_pos p.hd_P (mul_pos p.he_P p.ha)

/-- DEFINITION. Megaherbivore equilibrium density in a regime (`K_M` when present, `0` when absent). -/
def eqHM : Regime → ℝ
  | .intact => p.K_M
  | .predRemoved => p.K_M
  | .megaRemoved => 0
  | .bothRemoved => 0

/-- DEFINITION. Equilibrium vegetation `V*` when predators are present and megaherbivores are at `H_M`. -/
def VWithPred (H_M : ℝ) : ℝ := p.veg.eqReservoir (p.grazingRate p.HmWithPred H_M)

/-- DEFINITION. Equilibrium apex predators `P*` when present and megaherbivores are at `H_M`. -/
def PWithPred (H_M : ℝ) : ℝ := (p.e_m * p.g_m * p.VWithPred H_M - p.d_m - p.c_m * p.HmWithPred) / p.a

/-- DEFINITION. Equilibrium vegetation `V*` when predators are absent (`P = 0`) and megaherbivores are at `H_M`. -/
def VNoPred (H_M : ℝ) : ℝ := (p.c_m * (p.veg.r - p.g_M * H_M) + p.g_m * p.d_m) / p.denom

/-- DEFINITION. Equilibrium mid-sized herbivores `H_m*` when predators are absent (`P = 0`). -/
def HmNoPred (H_M : ℝ) : ℝ :=
  (p.e_m * p.g_m * (p.veg.r - p.g_M * H_M) - (p.veg.r / p.veg.K) * p.d_m) / p.denom

/-- DEFINITION. Regime equilibrium vegetation `V*`. -/
def eqV : Regime → ℝ
  | .intact => p.VWithPred p.K_M
  | .predRemoved => p.VNoPred p.K_M
  | .megaRemoved => p.VWithPred 0
  | .bothRemoved => p.VNoPred 0

/-- DEFINITION. Regime equilibrium mid-sized herbivores `H_m*`. -/
def eqHm : Regime → ℝ
  | .intact => p.HmWithPred
  | .predRemoved => p.HmNoPred p.K_M
  | .megaRemoved => p.HmWithPred
  | .bothRemoved => p.HmNoPred 0

/-- DEFINITION. Regime equilibrium apex predators `P*`. -/
def eqP : Regime → ℝ
  | .intact => p.PWithPred p.K_M
  | .predRemoved => 0
  | .megaRemoved => p.PWithPred 0
  | .bothRemoved => 0

/-- DEFINITION. Interior viability of the intact community: intact vegetation and intact
apex predators are strictly positive, and predator-free vegetation stays positive even with
megaherbivores present (guaranteed automatically once `VWithPred K_M > 0` and `PWithPred K_M > 0`,
except `veg.r - g_M * K_M > 0` which follows from `VWithPred K_M > 0`). -/
structure Viable : Prop where
  intact_V_pos : 0 < p.VWithPred p.K_M
  intact_P_pos : 0 < p.PWithPred p.K_M

/-! ### Exact algebraic identities linking the predator-present and predator-absent equilibria -/

/-- PROVED. Predator-absent equilibrium satisfies the mid-herbivore zero-growth factor:
`e_m * g_m * VNoPred H_M - d_m - c_m * HmNoPred H_M = 0`. -/
lemma HmNoPred_factor_zero (H_M : ℝ) :
    p.e_m * p.g_m * p.VNoPred H_M - p.d_m - p.c_m * p.HmNoPred H_M = 0 := by
  unfold VNoPred HmNoPred
  have hD : p.denom ≠ 0 := p.denom_pos.ne'
  have hK : p.veg.K ≠ 0 := p.veg.hK.ne'
  field_simp [hD]
  unfold denom
  field_simp [hK]
  ring

/-- PROVED. Predator-absent vegetation equilibrium satisfies the logistic vegetation balance
`VNoPred H_M = veg.eqReservoir (g_m * HmNoPred H_M + g_M * H_M)`. -/
theorem VNoPred_eq_eqReservoir (H_M : ℝ) :
    p.VNoPred H_M = p.veg.eqReservoir (p.grazingRate (p.HmNoPred H_M) H_M) := by
  unfold VNoPred HmNoPred LogisticReservoir.eqReservoir grazingRate
  have hD : p.denom ≠ 0 := p.denom_pos.ne'
  have hr : p.veg.r ≠ 0 := p.veg.hr.ne'
  have hK : p.veg.K ≠ 0 := p.veg.hK.ne'
  field_simp [hD, hr]
  unfold denom
  field_simp [hK]
  ring

/-- PROVED. Exact mid-herbivore release identity upon removing apex predators at any fixed `H_M`:
`HmNoPred H_M - HmWithPred = ((r_V / K_V) * a * PWithPred H_M) / D`. -/
theorem Hm_release_identity (H_M : ℝ) :
    p.HmNoPred H_M - p.HmWithPred = ((p.veg.r / p.veg.K) * p.a * p.PWithPred H_M) / p.denom := by
  unfold HmNoPred PWithPred
  unfold VWithPred LogisticReservoir.eqReservoir grazingRate
  have hD : p.denom ≠ 0 := p.denom_pos.ne'
  have hr : p.veg.r ≠ 0 := p.veg.hr.ne'
  have hK : p.veg.K ≠ 0 := p.veg.hK.ne'
  have ha : p.a ≠ 0 := p.ha.ne'
  field_simp [hD, hr, ha]
  unfold denom
  field_simp [hK]
  ring

/-- PROVED. Exact vegetation drop identity upon removing apex predators at any fixed `H_M`:
`VWithPred H_M - VNoPred H_M = (g_m * a * PWithPred H_M) / D`. -/
theorem V_cascade_drop_identity (H_M : ℝ) :
    p.VWithPred H_M - p.VNoPred H_M = (p.g_m * p.a * p.PWithPred H_M) / p.denom := by
  unfold VNoPred PWithPred
  unfold VWithPred LogisticReservoir.eqReservoir grazingRate
  have hD : p.denom ≠ 0 := p.denom_pos.ne'
  have hr : p.veg.r ≠ 0 := p.veg.hr.ne'
  have hK : p.veg.K ≠ 0 := p.veg.hK.ne'
  have ha : p.a ≠ 0 := p.ha.ne'
  field_simp [hD, hr, ha]
  unfold denom
  field_simp [hK]
  ring

/-- PROVED. Exact vegetation rise upon removing megaherbivores with predators present:
`VWithPred 0 - VWithPred K_M = (K_V / r_V) * g_M * K_M`. -/
theorem V_mega_gain_with_pred :
    p.VWithPred 0 - p.VWithPred p.K_M = (p.veg.K / p.veg.r) * p.g_M * p.K_M := by
  unfold VWithPred LogisticReservoir.eqReservoir grazingRate
  have hr : p.veg.r ≠ 0 := p.veg.hr.ne'
  field_simp [hr]
  ring

/-- PROVED. Exact vegetation rise upon removing megaherbivores with predators absent:
`VNoPred 0 - VNoPred K_M = (c_m * g_M * K_M) / D`. -/
theorem V_mega_gain_without_pred :
    p.VNoPred 0 - p.VNoPred p.K_M = (p.c_m * p.g_M * p.K_M) / p.denom := by
  unfold VNoPred
  have hD : p.denom ≠ 0 := p.denom_pos.ne'
  field_simp [hD]
  ring

/-- PROVED. Exact net vegetation change from removing BOTH predators and megaherbivores:
`V_both - V_intact = (c_m * g_M * K_M - g_m * a * P_intact) / D`. -/
theorem remove_both_veg_diff :
    p.eqV .bothRemoved - p.eqV .intact =
      (p.c_m * p.g_M * p.K_M - p.g_m * p.a * p.eqP .intact) / p.denom := by
  show p.VNoPred 0 - p.VWithPred p.K_M = _
  have h1 := p.V_mega_gain_without_pred
  have h2 := p.V_cascade_drop_identity p.K_M
  show p.VNoPred 0 - p.VWithPred p.K_M =
    (p.c_m * p.g_M * p.K_M - p.g_m * p.a * p.PWithPred p.K_M) / p.denom
  rw [sub_div]
  linarith

/-! ### Positivity and zero-drift equilibrium verification -/

/-- PROVED. Under intact viability, `r_V > g_M * K_M` and all active equilibrium populations
across all four regimes are strictly positive. -/
theorem active_pos (hv : p.Viable) :
    0 < p.eqV .intact ∧ 0 < p.eqV .predRemoved ∧ 0 < p.eqV .megaRemoved ∧ 0 < p.eqV .bothRemoved ∧
    0 < p.eqHm .intact ∧ 0 < p.eqHm .predRemoved ∧ 0 < p.eqHm .megaRemoved ∧ 0 < p.eqHm .bothRemoved ∧
    0 < p.eqP .intact ∧ 0 < p.eqP .megaRemoved := by
  have hV_int : 0 < p.VWithPred p.K_M := hv.intact_V_pos
  have hP_int : 0 < p.PWithPred p.K_M := hv.intact_P_pos
  have hHm_pos : 0 < p.HmWithPred := p.HmWithPred_pos
  have hgraz : p.grazingRate p.HmWithPred p.K_M < p.veg.r :=
    (eqReservoir_pos_iff p.veg _).mp hV_int
  have hrM : p.g_M * p.K_M < p.veg.r := by
    unfold grazingRate at hgraz
    have : 0 < p.g_m * p.HmWithPred := mul_pos p.hg_m hHm_pos
    linarith
  have hV_noP : 0 < p.VNoPred p.K_M := by
    unfold VNoPred
    apply div_pos _ p.denom_pos
    have h1 : 0 < p.c_m * (p.veg.r - p.g_M * p.K_M) := mul_pos p.hc_m (by linarith)
    have h2 : 0 < p.g_m * p.d_m := mul_pos p.hg_m p.hd_m
    linarith
  have hV_noM : 0 < p.VWithPred 0 := by
    have hgain := p.V_mega_gain_with_pred
    have hpos : 0 < (p.veg.K / p.veg.r) * p.g_M * p.K_M :=
      mul_pos (mul_pos (div_pos p.veg.hK p.veg.hr) p.hg_M) p.hK_M
    linarith
  have hV_both : 0 < p.VNoPred 0 := by
    have hgain := p.V_mega_gain_without_pred
    have hpos : 0 < (p.c_m * p.g_M * p.K_M) / p.denom :=
      div_pos (mul_pos (mul_pos p.hc_m p.hg_M) p.hK_M) p.denom_pos
    linarith
  have hHm_noP : 0 < p.HmNoPred p.K_M := by
    have hrel := p.Hm_release_identity p.K_M
    have hpos : 0 < ((p.veg.r / p.veg.K) * p.a * p.PWithPred p.K_M) / p.denom :=
      div_pos (mul_pos (mul_pos (div_pos p.veg.hr p.veg.hK) p.ha) hP_int) p.denom_pos
    linarith
  have hP_noM : 0 < p.PWithPred 0 := by
    unfold PWithPred at hP_int ⊢
    have hgain := p.V_mega_gain_with_pred
    have hpos : 0 < (p.veg.K / p.veg.r) * p.g_M * p.K_M :=
      mul_pos (mul_pos (div_pos p.veg.hK p.veg.hr) p.hg_M) p.hK_M
    have hlt : p.VWithPred p.K_M < p.VWithPred 0 := by linarith
    have hmul : p.e_m * p.g_m * p.VWithPred p.K_M < p.e_m * p.g_m * p.VWithPred 0 :=
      mul_lt_mul_of_pos_left hlt (mul_pos p.he_m p.hg_m)
    have hnum : 0 < p.e_m * p.g_m * p.VWithPred p.K_M - p.d_m - p.c_m * p.HmWithPred :=
      (div_pos_iff_of_pos_right p.ha).mp hP_int
    exact div_pos (by linarith) p.ha
  have hHm_both : 0 < p.HmNoPred 0 := by
    have hrel := p.Hm_release_identity 0
    have hpos : 0 < ((p.veg.r / p.veg.K) * p.a * p.PWithPred 0) / p.denom :=
      div_pos (mul_pos (mul_pos (div_pos p.veg.hr p.veg.hK) p.ha) hP_noM) p.denom_pos
    linarith
  exact ⟨hV_int, hV_noP, hV_noM, hV_both, hHm_pos, hHm_noP, hHm_pos, hHm_both, hP_int, hP_noM⟩

/-- PROVED. Every regime's closed-form state `(eqV, eqHm, eqHM, eqP)` is a zero of all four
coupled Lotka–Volterra drift equations (`dVdt = dHmdt = dHMdt = dPdt = 0`). -/
theorem eq_is_zero_drift (R : Regime) :
    p.dVdt (p.eqV R) (p.eqHm R) (p.eqHM R) = 0 ∧
    p.dHmdt (p.eqV R) (p.eqHm R) (p.eqP R) = 0 ∧
    p.dHMdt (p.eqHM R) = 0 ∧
    p.dPdt (p.eqHm R) (p.eqP R) = 0 := by
  have hD : p.denom ≠ 0 := p.denom_pos.ne'
  have ha : p.a ≠ 0 := p.ha.ne'
  have heP : p.e_P ≠ 0 := p.he_P.ne'
  have hKM : p.K_M ≠ 0 := p.hK_M.ne'
  have hV_eq : ∀ H_m H_M, p.dVdt (p.veg.eqReservoir (p.grazingRate H_m H_M)) H_m H_M = 0 := by
    intro H_m H_M
    unfold dVdt
    rw [netDrift_eq_factored, sub_self, mul_zero]
  cases R with
  | intact =>
    refine ⟨hV_eq p.HmWithPred p.K_M, ?_, ?_, ?_⟩
    · unfold eqV eqHm eqP dHmdt PWithPred
      field_simp [ha]; ring
    · unfold eqHM dHMdt
      field_simp [hKM]; ring
    · unfold eqHm eqP dPdt HmWithPred
      field_simp [heP, ha]; ring
  | predRemoved =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show p.dVdt (p.VNoPred p.K_M) (p.HmNoPred p.K_M) p.K_M = 0
      rw [p.VNoPred_eq_eqReservoir p.K_M]
      exact hV_eq _ _
    · unfold eqV eqHm eqP dHmdt
      rw [mul_zero, sub_zero, p.HmNoPred_factor_zero p.K_M, mul_zero]
    · unfold eqHM dHMdt
      field_simp [hKM]; ring
    · unfold eqP dPdt; ring
  | megaRemoved =>
    refine ⟨hV_eq p.HmWithPred 0, ?_, ?_, ?_⟩
    · unfold eqV eqHm eqP dHmdt PWithPred
      field_simp [ha]; ring
    · unfold eqHM dHMdt; ring
    · unfold eqHm eqP dPdt HmWithPred
      field_simp [heP, ha]; ring
  | bothRemoved =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · show p.dVdt (p.VNoPred 0) (p.HmNoPred 0) 0 = 0
      rw [p.VNoPred_eq_eqReservoir 0]
      exact hV_eq _ _
    · unfold eqV eqHm eqP dHmdt
      rw [mul_zero, sub_zero, p.HmNoPred_factor_zero 0, mul_zero]
    · unfold eqHM dHMdt; ring
    · unfold eqP dPdt; ring

/-- PROVED. Uniqueness of the intact interior equilibrium: any strictly positive state
`(V, H_m, H_M, P)` with zero drift equals `(eqV .intact, eqHm .intact, eqHM .intact, eqP .intact)`. -/
theorem intact_eq_unique {V H_m H_M P : ℝ}
    (hV : 0 < V) (hHm : 0 < H_m) (hHM : 0 < H_M) (hP : 0 < P)
    (zdV : p.dVdt V H_m H_M = 0) (zdHm : p.dHmdt V H_m P = 0)
    (zdHM : p.dHMdt H_M = 0) (zdP : p.dPdt H_m P = 0) :
    V = p.eqV .intact ∧ H_m = p.eqHm .intact ∧ H_M = p.eqHM .intact ∧ P = p.eqP .intact := by
  have hHm_eq : H_m = p.HmWithPred := by
    unfold dPdt at zdP
    rcases mul_eq_zero.mp zdP with h0 | h1
    · exact absurd h0 hP.ne'
    · unfold HmWithPred
      have hden : p.e_P * p.a ≠ 0 := (mul_pos p.he_P p.ha).ne'
      rw [eq_div_iff hden]
      linarith
  have hHM_eq : H_M = p.K_M := by
    unfold dHMdt at zdHM
    rcases mul_eq_zero.mp zdHM with h0 | h1
    · exact absurd h0 (mul_pos p.hr_M hHM).ne'
    · have hK : p.K_M ≠ 0 := p.hK_M.ne'
      field_simp [hK] at h1
      linarith
  have hV_eq : V = p.VWithPred p.K_M := by
    unfold dVdt at zdV
    have := (netDrift_eq_zero_iff p.veg (p.grazingRate H_m H_M) hV).mp zdV
    rw [hHm_eq, hHM_eq] at this
    exact this
  have hP_eq : P = p.PWithPred p.K_M := by
    unfold dHmdt at zdHm
    rcases mul_eq_zero.mp zdHm with h0 | h1
    · exact absurd h0 hHm.ne'
    · rw [hV_eq, hHm_eq] at h1
      unfold PWithPred
      have ha : p.a ≠ 0 := p.ha.ne'
      field_simp [ha]
      linarith
  exact ⟨hV_eq, hHm_eq, hHM_eq, hP_eq⟩

/-- PROVED. Uniqueness of the predator-removed interior equilibrium (`P = 0`, `V, H_m, H_M > 0`). -/
theorem predRemoved_eq_unique {V H_m H_M : ℝ}
    (hV : 0 < V) (hHm : 0 < H_m) (hHM : 0 < H_M)
    (zdV : p.dVdt V H_m H_M = 0) (zdHm : p.dHmdt V H_m 0 = 0) (zdHM : p.dHMdt H_M = 0) :
    V = p.eqV .predRemoved ∧ H_m = p.eqHm .predRemoved ∧ H_M = p.eqHM .predRemoved := by
  have hHM_eq : H_M = p.K_M := by
    unfold dHMdt at zdHM
    rcases mul_eq_zero.mp zdHM with h0 | h1
    · exact absurd h0 (mul_pos p.hr_M hHM).ne'
    · have hK : p.K_M ≠ 0 := p.hK_M.ne'
      field_simp [hK] at h1
      linarith
  have hV_lin : V = p.veg.eqReservoir (p.grazingRate H_m p.K_M) := by
    unfold dVdt at zdV
    have := (netDrift_eq_zero_iff p.veg (p.grazingRate H_m H_M) hV).mp zdV
    rwa [hHM_eq] at this
  have hHm_lin : p.e_m * p.g_m * V - p.d_m - p.c_m * H_m = 0 := by
    unfold dHmdt at zdHm
    rcases mul_eq_zero.mp zdHm with h0 | h1
    · exact absurd h0 hHm.ne'
    · linarith
  have hV_lin' : (p.veg.r / p.veg.K) * V + p.g_m * H_m = p.veg.r - p.g_M * p.K_M := by
    unfold LogisticReservoir.eqReservoir grazingRate at hV_lin
    have hr : p.veg.r ≠ 0 := p.veg.hr.ne'
    have hK : p.veg.K ≠ 0 := p.veg.hK.ne'
    field_simp [hr, hK] at hV_lin ⊢
    nlinarith
  have hD : p.denom ≠ 0 := p.denom_pos.ne'
  have hV_eq : V = p.VNoPred p.K_M := by
    unfold VNoPred denom
    have hD' : (p.veg.r / p.veg.K) * p.c_m + p.e_m * p.g_m ^ 2 ≠ 0 := p.denom_pos.ne'
    rw [eq_div_iff hD']
    linear_combination p.c_m * hV_lin' + p.g_m * hHm_lin
  have hHm_eq : H_m = p.HmNoPred p.K_M := by
    unfold HmNoPred denom
    have hD' : (p.veg.r / p.veg.K) * p.c_m + p.e_m * p.g_m ^ 2 ≠ 0 := p.denom_pos.ne'
    rw [eq_div_iff hD']
    linear_combination p.e_m * p.g_m * hV_lin' - (p.veg.r / p.veg.K) * hHm_lin
  exact ⟨hV_eq, hHm_eq, hHM_eq⟩

/-! ### Target 1a: Trophic cascade on predator removal -/

/-- PROVED (cf. Hairston–Smith–Slobodkin 1960; Estes et al. 2011).
**Three-level trophic cascade.** Under intact viability, removing apex predators `P` strictly
raises equilibrium mid-sized herbivores `H_m`, strictly raises total grazing pressure, and
strictly lowers equilibrium vegetation `V` (via `Unification.StateFormation.Yield.eqReservoir_strictAnti`). -/
theorem remove_pred_trophic_cascade (hv : p.Viable) :
    p.eqHm .intact < p.eqHm .predRemoved ∧
    p.grazingRate (p.eqHm .intact) (p.eqHM .intact) <
      p.grazingRate (p.eqHm .predRemoved) (p.eqHM .predRemoved) ∧
    p.eqV .predRemoved < p.eqV .intact := by
  have hHm : p.eqHm .intact < p.eqHm .predRemoved := by
    show p.HmWithPred < p.HmNoPred p.K_M
    have hrel := p.Hm_release_identity p.K_M
    have hpos : 0 < ((p.veg.r / p.veg.K) * p.a * p.PWithPred p.K_M) / p.denom :=
      div_pos (mul_pos (mul_pos (div_pos p.veg.hr p.veg.hK) p.ha) hv.intact_P_pos) p.denom_pos
    linarith
  have hgraz : p.grazingRate (p.eqHm .intact) (p.eqHM .intact) <
      p.grazingRate (p.eqHm .predRemoved) (p.eqHM .predRemoved) := by
    show p.g_m * p.eqHm .intact + p.g_M * p.K_M < p.g_m * p.eqHm .predRemoved + p.g_M * p.K_M
    have := mul_lt_mul_of_pos_left hHm p.hg_m
    linarith
  have hV : p.eqV .predRemoved < p.eqV .intact := by
    show p.VNoPred p.K_M < p.VWithPred p.K_M
    rw [p.VNoPred_eq_eqReservoir p.K_M]
    exact eqReservoir_strictAnti p.veg hgraz
  exact ⟨hHm, hgraz, hV⟩

/-- PROVED. Removing apex predators when megaherbivores are already absent (`megaRemoved → bothRemoved`)
produces the same three-level trophic cascade (`H_m` strictly rises and `V` strictly falls). -/
theorem remove_pred_without_mega_cascade (hv : p.Viable) :
    p.eqHm .megaRemoved < p.eqHm .bothRemoved ∧
    p.eqV .bothRemoved < p.eqV .megaRemoved := by
  have hP_noM : 0 < p.eqP .megaRemoved := (p.active_pos hv).2.2.2.2.2.2.2.2.2
  have hHm : p.eqHm .megaRemoved < p.eqHm .bothRemoved := by
    show p.HmWithPred < p.HmNoPred 0
    have hrel := p.Hm_release_identity 0
    have hpos : 0 < ((p.veg.r / p.veg.K) * p.a * p.PWithPred 0) / p.denom :=
      div_pos (mul_pos (mul_pos (div_pos p.veg.hr p.veg.hK) p.ha) hP_noM) p.denom_pos
    linarith
  have hV : p.eqV .bothRemoved < p.eqV .megaRemoved := by
    show p.VNoPred 0 < p.VWithPred 0
    rw [p.VNoPred_eq_eqReservoir 0]
    apply eqReservoir_strictAnti p.veg
    show p.g_m * p.HmWithPred + p.g_M * 0 < p.g_m * p.HmNoPred 0 + p.g_M * 0
    have hHm' : p.HmWithPred < p.HmNoPred 0 := hHm
    have := mul_lt_mul_of_pos_left hHm' p.hg_m
    linarith
  exact ⟨hHm, hV⟩

/-! ### Target 1b: Under-grazing on megaherbivore removal & exact sign condition -/

/-- PROVED. **Under-grazing (predators present):** removing megaherbivores `H_M` from `intact`
strictly raises equilibrium vegetation `V` (while mid-sized herbivores remain pinned by `P`). -/
theorem remove_mega_with_pred_raises_veg :
    p.eqV .intact < p.eqV .megaRemoved ∧ p.eqHm .megaRemoved = p.eqHm .intact := by
  constructor
  · show p.VWithPred p.K_M < p.VWithPred 0
    apply eqReservoir_strictAnti p.veg
    unfold grazingRate
    have : 0 < p.g_M * p.K_M := mul_pos p.hg_M p.hK_M
    linarith
  · rfl

/-- PROVED. **Under-grazing (predators already gone):** removing megaherbivores `H_M` from
`predRemoved` strictly raises equilibrium vegetation `V` AND raises `H_m` into the vacated forage. -/
theorem remove_mega_without_pred_raises_veg :
    p.eqV .predRemoved < p.eqV .bothRemoved ∧ p.eqHm .predRemoved < p.eqHm .bothRemoved := by
  constructor
  · show p.VNoPred p.K_M < p.VNoPred 0
    have hgain := p.V_mega_gain_without_pred
    have hpos : 0 < (p.c_m * p.g_M * p.K_M) / p.denom :=
      div_pos (mul_pos (mul_pos p.hc_m p.hg_M) p.hK_M) p.denom_pos
    linarith
  · show p.HmNoPred p.K_M < p.HmNoPred 0
    unfold HmNoPred
    apply div_lt_div_of_pos_right _ p.denom_pos
    have h1 : 0 < p.e_m * p.g_m * (p.g_M * p.K_M) :=
      mul_pos (mul_pos p.he_m p.hg_m) (mul_pos p.hg_M p.hK_M)
    linarith

/-- PROVED. Removing megaherbivores raises vegetation by strictly LESS when predators are already
absent than when predators are present, because released mid-sized herbivores absorb part of the
forage surplus. -/
theorem remove_mega_gain_smaller_without_pred :
    p.eqV .bothRemoved - p.eqV .predRemoved < p.eqV .megaRemoved - p.eqV .intact := by
  show p.VNoPred 0 - p.VNoPred p.K_M < p.VWithPred 0 - p.VWithPred p.K_M
  rw [p.V_mega_gain_without_pred, p.V_mega_gain_with_pred]
  have hD : 0 < p.denom := p.denom_pos
  have hr : 0 < p.veg.r := p.veg.hr
  have hK : 0 < p.veg.K := p.veg.hK
  rw [div_lt_iff₀ hD]
  unfold denom
  have hrem : 0 < p.veg.K / p.veg.r * p.g_M * p.K_M * (p.e_m * p.g_m ^ 2) :=
    mul_pos (mul_pos (mul_pos (div_pos hK hr) p.hg_M) p.hK_M) (mul_pos p.he_m (sq_pos_of_pos p.hg_m))
  have hid : p.veg.K / p.veg.r * p.g_M * p.K_M * ((p.veg.r / p.veg.K) * p.c_m) =
      p.c_m * p.g_M * p.K_M := by
    field_simp [hr.ne', hK.ne']
  linarith

/-- PROVED. **Exact sign condition (net vegetation loss):** removing both `P` and `H_M` yields
strictly lower final vegetation than `intact` iff `c_m * g_M * K_M < g_m * a * P_intact`. -/
theorem remove_both_lowers_veg_iff :
    p.eqV .bothRemoved < p.eqV .intact ↔ p.c_m * p.g_M * p.K_M < p.g_m * p.a * p.eqP .intact := by
  have h := p.remove_both_veg_diff
  rw [← sub_neg, h, div_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · linarith [p.denom_pos]
    · linarith
  · intro hlt
    exact Or.inr ⟨by linarith, p.denom_pos⟩

/-- PROVED. **Exact sign condition (net vegetation rise):** removing both `P` and `H_M` yields
strictly higher final vegetation than `intact` iff `g_m * a * P_intact < c_m * g_M * K_M`. -/
theorem remove_both_raises_veg_iff :
    p.eqV .intact < p.eqV .bothRemoved ↔ p.g_m * p.a * p.eqP .intact < p.c_m * p.g_M * p.K_M := by
  have h := p.remove_both_veg_diff
  rw [← sub_pos, h, div_pos_iff]
  constructor
  · rintro (⟨hpos, _⟩ | ⟨_, hneg⟩)
    · linarith
    · linarith [p.denom_pos]
  · intro hlt
    exact Or.inl ⟨by linarith, p.denom_pos⟩

/-- PROVED. **Exact knife-edge condition:** removing both `P` and `H_M` leaves final vegetation
unchanged iff `c_m * g_M * K_M = g_m * a * P_intact`. -/
theorem remove_both_equal_veg_iff :
    p.eqV .bothRemoved = p.eqV .intact ↔ p.c_m * p.g_M * p.K_M = p.g_m * p.a * p.eqP .intact := by
  have h := p.remove_both_veg_diff
  rw [← sub_eq_zero, h, div_eq_zero_iff]
  constructor
  · rintro (h0 | hD)
    · linarith
    · exact absurd hD p.denom_pos.ne'
  · intro heq
    exact Or.inl (by linarith)

/-! ### Target 1c: Timing predictions as theorems about sequences -/

/-- DEFINITION. Three-step removal sequence: predators removed first, then megaherbivores. -/
def predFirstSeq : Fin 3 → Regime
  | ⟨0, _⟩ => .intact
  | ⟨1, _⟩ => .predRemoved
  | ⟨2, _⟩ => .bothRemoved

/-- DEFINITION. Three-step removal sequence: megaherbivores removed first, then predators. -/
def megaFirstSeq : Fin 3 → Regime
  | ⟨0, _⟩ => .intact
  | ⟨1, _⟩ => .megaRemoved
  | ⟨2, _⟩ => .bothRemoved

/-- DEFINITION. Vegetation trajectory along a three-step removal sequence. -/
def vegTrajectory (seq : Fin 3 → Regime) : Fin 3 → ℝ := fun i => p.eqV (seq i)

/-- PROVED. **Timing prediction (predators first):** removing predators then megaherbivores
yields a strict vegetation dip followed by a strict vegetation rise (`V 1 < V 0` and `V 1 < V 2`),
and the final equilibrium ends below intact iff `c_m * g_M * K_M < g_m * a * P_intact`. -/
theorem seq_pred_first (hv : p.Viable) :
    let V := p.vegTrajectory predFirstSeq
    V 1 < V 0 ∧ V 1 < V 2 ∧
      (V 2 < V 0 ↔ p.c_m * p.g_M * p.K_M < p.g_m * p.a * p.eqP .intact) := by
  dsimp only [vegTrajectory, predFirstSeq]
  exact ⟨(p.remove_pred_trophic_cascade hv).2.2,
    p.remove_mega_without_pred_raises_veg.1,
    p.remove_both_lowers_veg_iff⟩

/-- PROVED. **Timing prediction (megaherbivores first):** removing megaherbivores then predators
yields an immediate strict vegetation rise (`V 0 < V 1`, raising any strictly increasing fuel
load `fuel`) followed by a strict drop when predators are later removed (`V 2 < V 1`), with the
final equilibrium remaining above intact iff `g_m * a * P_intact < c_m * g_M * K_M`. -/
theorem seq_mega_first (hv : p.Viable) {fuel : ℝ → ℝ} (hfuel : StrictMono fuel) :
    let V := p.vegTrajectory megaFirstSeq
    V 0 < V 1 ∧ fuel (V 0) < fuel (V 1) ∧ V 2 < V 1 ∧
      (V 0 < V 2 ↔ p.g_m * p.a * p.eqP .intact < p.c_m * p.g_M * p.K_M) := by
  dsimp only [vegTrajectory, megaFirstSeq]
  have hrise := p.remove_mega_with_pred_raises_veg.1
  exact ⟨hrise, hfuel hrise, (p.remove_pred_without_mega_cascade hv).2,
    p.remove_both_raises_veg_iff⟩

/-- PROVED (midpoint inequalities under `Viable`; shared final `V 2` is DEFINITION / `rfl`).
**Path-independence of final equilibrium in the linear-chain model without drying feedback:**
both removal orders end at `.bothRemoved` (so `V 2` agrees by `rfl`), while under `Viable`
their intermediate states sit strictly on opposite sides of `V_intact`
(`V_predFirst 1 < V_intact < V_megaFirst 1`). -/
theorem linear_chain_same_endpoint_opposite_midpoint (hv : p.Viable) :
    p.vegTrajectory predFirstSeq 2 = p.vegTrajectory megaFirstSeq 2 ∧
    p.vegTrajectory predFirstSeq 1 < p.eqV .intact ∧
    p.eqV .intact < p.vegTrajectory megaFirstSeq 1 :=
  ⟨rfl, (p.remove_pred_trophic_cascade hv).2.2, p.remove_mega_with_pred_raises_veg.1⟩

end Params

end

end Anthro.Ecology.TrophicAnchor.TrophicChain

open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
