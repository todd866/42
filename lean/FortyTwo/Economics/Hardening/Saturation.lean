/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.ChannelSaturation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saturation Shortfall and the Per-Issuer Kink

When note holders and depositors demand settlement of outstanding credit claims `N` through a
simple, one-dimensional specie channel of capacity `C`, no settlement protocol can deliver more
than `min N C`. Every feasible settlement `s` (`s ≤ N`, `s ≤ C`) therefore leaves a forced
default or suspension `N - s ≥ max 0 (N - C)`.

Persons act throughout: bank officers manage each issuer's specie reserve `R`, and note holders
and depositors present claims `N` for redemption. Banks are arrangements among persons, never
agents.

## Spine reuse and upstream `Unification.Saturation`

* Imports and reuses `Anthro.PoliticalEconomy.ChannelSaturation` (`overflowRate`,
  `overflowRate_eq_zero_of_le`, `overflowRate_eq_sub`, `excessRatio`,
  `excessRatio_eq_load_sub_one` — `max` and division algebra; this module does not apply theorems
  from `Unification.Landauer`).
* **UPSTREAM-MOVE (against `nine-fourths`'s `Unification.Saturation`):** `Unification.Saturation`
  is not yet in `42`'s pinned `whole` revision (`v2026.12.07-42`). Upstream defines
  `Unification.Saturation.forcedLoad (C N : ℝ) : ℝ := max 0 (N - C)` with **capacity first**
  `(C, N)`, whereas local `minShortfall N C := max 0 (N - C)` puts **claims first** `(N, C)` to
  match `ChannelSaturation.overflowRate N C`.
  - `minShortfall_zero_of_le`, `minShortfall_eq_sub_of_ge`, and `minShortfall_slope_one_above`
    are local scalar copies of `forcedLoad_eq_zero_of_le`, `forcedLoad_eq_sub_of_ge`, and
    `forcedLoad_slope_above` (with arguments swapped `(N, C)` vs `(C, N)`), marked
    **UPSTREAM-MOVE** for replacement once `whole` is bumped.
  - `saturation_shortfall_ge` and `saturation_shortfall_eq_iff` are **local scalar-settlement
    corollaries** (`s ≤ N`, `s ≤ C` ⇒ `minShortfall N C ≤ N - s`, equality iff `s = min N C`),
    distinct from upstream `ChannelLoad.overflow_ge_forcedLoad`
    (`forcedLoad s.totalCap s.total ≤ s.overflow` on a multi-channel `ChannelLoad`) and
    `ChannelLoad.overflow_eq_sub_totalCap_iff` (overflow equals `N - C` iff every bounded channel
    is full).
  - `minShortfall_kink_at_capacity` proves one-step left/right difference quotients (`0` and `1`
    for every `h > 0`), distinct from upstream `forcedLoad_not_differentiableAt`
    (`¬ DifferentiableAt ℝ (forcedLoad C) C`).

## Main results

* `minShortfall_eq_overflowRate` (**ILLUSTRATION**): `max_comm` identification with
  `ChannelSaturation.overflowRate`.
* `saturation_shortfall_ge`: local scalar-settlement corollary — any feasible settlement `s ≤ N`,
  `s ≤ C` leaves forced default or suspension at least `max 0 (N - C)`.
* `saturation_shortfall_eq_iff`: local scalar-settlement equality characterisation — equality holds
  iff settlement saturates `min N C`.
* `minShortfall_zero_of_le`, `minShortfall_eq_sub_of_ge`, `minShortfall_slope_one_above`
  (**UPSTREAM-MOVE** copies of `forcedLoad_*` with swapped arguments), and
  `minShortfall_kink_at_capacity` (one-step difference quotients `0` and `1` at `N = C`, distinct
  from upstream non-differentiability `forcedLoad_not_differentiableAt`).
* `issuerLoss_zero_of_le_reserve`, `issuerLoss_eq_sub_of_ge_reserve`,
  `issuerLoss_slope_one_above_reserve`, `issuerLoss_ratio_kink`: per issuer, losses are zero
  below that issuer's specie reserve `R` and rise with slope `1` above it (equivalently, loss
  per unit reserve is `max 0 (N / R - 1)` in the notes-to-specie ratio `N / R`).
* `pooling_reduces_shortfall`, `pooling_strictly_reduces_shortfall`: pooling specie reserves
  across issuers (as in clearing arrangements) weakly reduces aggregate forced default, and
  strictly reduces it whenever one issuer holds surplus specie while another faces shortfall.
-/

namespace FortyTwo.Economics.Hardening.Saturation

noncomputable section

open Finset BigOperators
open Unification.Anthro.PoliticalEconomy.ChannelSaturation

/-! ### 1. Scalar settlement shortfall (local corollary; see upstream `Unification.Saturation.forcedLoad`) -/

/-- DEFINITION. Minimum forced shortfall (default or suspension) when claims `N` must settle
through a channel of capacity `C`: `max 0 (N - C)`. Takes `(N, C)` (claims first, matching
`ChannelSaturation.overflowRate N C`); upstream `Unification.Saturation.forcedLoad C N` takes
capacity first `(C, N)`. -/
def minShortfall (N C : ℝ) : ℝ := max 0 (N - C)

/-- ILLUSTRATION. `minShortfall N C` equals `ChannelSaturation.overflowRate N C` directly by
`max_comm 0 (N - C)`. -/
theorem minShortfall_eq_overflowRate (N C : ℝ) :
    minShortfall N C = overflowRate N C :=
  max_comm 0 (N - C)

/-- PROVED (local scalar-settlement corollary).
Any settlement `s` respecting claims (`s ≤ N`) and specie capacity (`s ≤ C`) leaves forced
default or suspension `N - s` at least `max 0 (N - C)`. Unlike upstream
`Unification.Saturation.ChannelLoad.overflow_ge_forcedLoad` (which bounds overflow on a
multi-channel `ChannelLoad` using `forcedLoad C N` with capacity first), this is the scalar
two-bound settlement corollary for `(N, C, s)`. -/
theorem saturation_shortfall_ge {N C s : ℝ} (hsN : s ≤ N) (hsC : s ≤ C) :
    minShortfall N C ≤ N - s := by
  unfold minShortfall
  exact max_le (sub_nonneg.mpr hsN) (by linarith)

/-- PROVED (local scalar-settlement corollary).
Forced shortfall achieves the lower bound `max 0 (N - C)` iff realized settlement equals
`min N C`. Distinct from upstream `Unification.Saturation.ChannelLoad.overflow_eq_sub_totalCap_iff`,
which characterises `s.overflow = s.total - s.totalCap` iff every bounded channel is full. -/
theorem saturation_shortfall_eq_iff {N C s : ℝ} :
    N - s = minShortfall N C ↔ s = min N C := by
  unfold minShortfall
  rcases le_total N C with hle | hge
  · rw [max_eq_left (sub_nonpos.mpr hle), min_eq_left hle]
    constructor <;> intro h <;> linarith
  · rw [max_eq_right (sub_nonneg.mpr hge), min_eq_right hge]
    constructor <;> intro h <;> linarith

/-! ### 2. Threshold-linearity and one-step difference-quotient kink at capacity -/

-- UPSTREAM-MOVE: local scalar copy of `Unification.Saturation.forcedLoad_eq_zero_of_le`
-- with swapped argument order `(N, C)` vs `(C, N)`; replace once `42` bumps `whole` past
-- `v2026.12.07-42`.
/-- PROVED (UPSTREAM-MOVE: local copy of `Unification.Saturation.forcedLoad_eq_zero_of_le` with
argument order `(N, C)` instead of `(C, N)`). Below capacity (`N ≤ C`), minimum forced shortfall
is zero. -/
theorem minShortfall_zero_of_le {N C : ℝ} (h : N ≤ C) :
    minShortfall N C = 0 := by
  rw [minShortfall_eq_overflowRate]
  exact overflowRate_eq_zero_of_le h

-- UPSTREAM-MOVE: local scalar copy of `Unification.Saturation.forcedLoad_eq_sub_of_ge`
-- with swapped argument order `(N, C)` vs `(C, N)`.
/-- PROVED (UPSTREAM-MOVE: local copy of `Unification.Saturation.forcedLoad_eq_sub_of_ge` with
argument order `(N, C)` instead of `(C, N)`). Above or at capacity (`C ≤ N`), minimum forced
shortfall equals `N - C`. -/
theorem minShortfall_eq_sub_of_ge {N C : ℝ} (h : C ≤ N) :
    minShortfall N C = N - C :=
  max_eq_right (sub_nonneg.mpr h)

/-- PROVED. Strictly above capacity (`C < N`), minimum forced shortfall is strictly positive and
equals `N - C` (via `ChannelSaturation.overflowRate_eq_sub`). -/
theorem minShortfall_pos_of_gt {N C : ℝ} (h : C < N) :
    minShortfall N C = N - C ∧ 0 < minShortfall N C := by
  rw [minShortfall_eq_overflowRate]
  exact overflowRate_eq_sub h

-- UPSTREAM-MOVE: local scalar copy of `Unification.Saturation.forcedLoad_slope_above`
-- with swapped argument order `(N, C)` vs `(C, N)`.
/-- PROVED (UPSTREAM-MOVE: local copy of `Unification.Saturation.forcedLoad_slope_above` with
argument order `(N, C)` instead of `(C, N)`). Above capacity (`C ≤ N₁` and `C ≤ N₂`), minimum
forced shortfall changes with exact slope `1` in `N`:
`minShortfall N₂ C - minShortfall N₁ C = N₂ - N₁`. -/
theorem minShortfall_slope_one_above {C N₁ N₂ : ℝ} (h₁ : C ≤ N₁) (h₂ : C ≤ N₂) :
    minShortfall N₂ C - minShortfall N₁ C = N₂ - N₁ := by
  rw [minShortfall_eq_sub_of_ge h₁, minShortfall_eq_sub_of_ge h₂]
  ring

/-- PROVED. One-step difference-quotient kink at `N = C`: for every `h > 0`, the left difference
quotient is `0` and the right difference quotient is `1`. (States one-step difference quotients,
not non-differentiability; upstream `Unification.Saturation.forcedLoad_not_differentiableAt` proves
`¬ DifferentiableAt ℝ (forcedLoad C) C`.) -/
theorem minShortfall_kink_at_capacity {C h : ℝ} (hh : 0 < h) :
    (minShortfall C C - minShortfall (C - h) C) / h = 0 ∧
      (minShortfall (C + h) C - minShortfall C C) / h = 1 := by
  have hC : minShortfall C C = 0 := minShortfall_zero_of_le le_rfl
  have hL : minShortfall (C - h) C = 0 := minShortfall_zero_of_le (by linarith)
  have hR : minShortfall (C + h) C = h := by
    rw [minShortfall_eq_sub_of_ge (by linarith)]
    ring
  rw [hC, hL, hR]
  exact ⟨by simp, by field_simp [hh.ne']; ring⟩

/-! ### 3. Per-issuer kink prediction -/

/-- DEFINITION. Balance-sheet summary of a single note-issuing arrangement managed by bank
officers: outstanding redeemable claims (notes and deposits) `claims` and held specie reserve
`reserve`. -/
structure IssuerLedger where
  claims : ℝ
  reserve : ℝ
  claims_nonneg : 0 ≤ claims
  reserve_nonneg : 0 ≤ reserve

/-- DEFINITION. Minimum forced loss (default or suspension) on an issuer's ledger under maximal
feasible specie settlement: `max 0 (claims - reserve)`. -/
def issuerLoss (L : IssuerLedger) : ℝ := minShortfall L.claims L.reserve

/-- DEFINITION. Issuer loss normalised by specie reserve: `issuerLoss L / L.reserve`. -/
def issuerLossRatio (L : IssuerLedger) : ℝ := issuerLoss L / L.reserve

/-- PROVED. For any issuer, every feasible settlement `s ≤ L.claims`, `s ≤ L.reserve` leaves
forced default or suspension at least `issuerLoss L`. -/
theorem issuer_forced_default_ge (L : IssuerLedger) {s : ℝ}
    (hsN : s ≤ L.claims) (hsR : s ≤ L.reserve) :
    issuerLoss L ≤ L.claims - s :=
  saturation_shortfall_ge hsN hsR

/-- PROVED. Per issuer, losses are zero whenever claims do not exceed that issuer's specie
reserve (`claims ≤ reserve`). -/
theorem issuerLoss_zero_of_le_reserve (L : IssuerLedger) (h : L.claims ≤ L.reserve) :
    issuerLoss L = 0 :=
  minShortfall_zero_of_le h

/-- PROVED. Per issuer, once claims meet or exceed that issuer's specie reserve, losses equal
`claims - reserve`. -/
theorem issuerLoss_eq_sub_of_ge_reserve (L : IssuerLedger) (h : L.reserve ≤ L.claims) :
    issuerLoss L = L.claims - L.reserve :=
  minShortfall_eq_sub_of_ge h

/-- PROVED. Per issuer, losses rise with exact slope `1` in claims above that issuer's reserve. -/
theorem issuerLoss_slope_one_above_reserve (L₁ L₂ : IssuerLedger)
    (hR : L₁.reserve = L₂.reserve)
    (h₁ : L₁.reserve ≤ L₁.claims) (h₂ : L₂.reserve ≤ L₂.claims) :
    issuerLoss L₂ - issuerLoss L₁ = L₂.claims - L₁.claims := by
  unfold issuerLoss
  rw [← hR] at h₂ ⊢
  exact minShortfall_slope_one_above h₁ h₂

/-- PROVED (testable kink in notes-to-specie ratio `N / R`).
For any issuer with positive specie reserve `R > 0`, loss per unit reserve equals
`max 0 (N / R - 1)` — identically `0` when `N / R ≤ 1`, and equal to `N / R - 1` (slope `1` in
notes-to-specie, matching `ChannelSaturation.excessRatio`) when `1 < N / R`. -/
theorem issuerLoss_ratio_kink (L : IssuerLedger) (hR : 0 < L.reserve) :
    issuerLossRatio L = max 0 (L.claims / L.reserve - 1) ∧
      (L.claims / L.reserve ≤ 1 → issuerLossRatio L = 0) ∧
      (1 < L.claims / L.reserve →
        issuerLossRatio L = L.claims / L.reserve - 1 ∧
        issuerLossRatio L = excessRatio L.claims L.reserve) := by
  have h1 : issuerLossRatio L = max 0 (L.claims / L.reserve - 1) := by
    unfold issuerLossRatio issuerLoss minShortfall
    rcases le_total L.claims L.reserve with hle | hge
    · have hdiv : L.claims / L.reserve ≤ 1 := (div_le_one hR).mpr hle
      rw [max_eq_left (sub_nonpos.mpr hle), zero_div, max_eq_left (sub_nonpos.mpr hdiv)]
    · have hdiv : 1 ≤ L.claims / L.reserve := (one_le_div hR).mpr hge
      rw [max_eq_right (sub_nonneg.mpr hge), max_eq_right (sub_nonneg.mpr hdiv)]
      field_simp [hR.ne']
  refine ⟨h1, fun hle => ?_, fun hgt => ?_⟩
  · rw [h1, max_eq_left (sub_nonpos.mpr hle)]
  · have hover : L.reserve < L.claims := (one_lt_div hR).mp hgt
    have heq : issuerLossRatio L = L.claims / L.reserve - 1 := by
      rw [h1, max_eq_right (sub_nonneg.mpr hgt.le)]
    exact ⟨heq, by rw [heq, excessRatio_eq_load_sub_one hR hover]⟩

/-! ### 4. Reserve pooling across issuers (clearinghouse / central reserve) -/

/-- PROVED. Subadditivity of `minShortfall`: pooling specie reserves across a finite set of
issuing arrangements never increases aggregate forced shortfall. -/
theorem pooling_reduces_shortfall {ι : Type*} (s : Finset ι) (L : ι → IssuerLedger) :
    minShortfall (∑ i ∈ s, (L i).claims) (∑ i ∈ s, (L i).reserve) ≤
      ∑ i ∈ s, issuerLoss (L i) := by
  unfold minShortfall
  apply max_le
  · exact Finset.sum_nonneg fun i _ => le_max_left 0 _
  · calc (∑ i ∈ s, (L i).claims) - (∑ i ∈ s, (L i).reserve)
        = ∑ i ∈ s, ((L i).claims - (L i).reserve) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ ∑ i ∈ s, max 0 ((L i).claims - (L i).reserve) :=
          Finset.sum_le_sum fun i _ => le_max_right 0 _

/-- PROVED. Pooling strictly reduces aggregate forced shortfall whenever some issuer `i` holds
strict surplus specie (`claims < reserve`) while another issuer `j` faces strict shortfall
(`reserve < claims`). -/
theorem pooling_strictly_reduces_shortfall {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (L : ι → IssuerLedger) {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hsurplus : (L i).claims < (L i).reserve) (hshort : (L j).reserve < (L j).claims) :
    minShortfall (∑ k ∈ s, (L k).claims) (∑ k ∈ s, (L k).reserve) <
      ∑ k ∈ s, issuerLoss (L k) := by
  unfold minShortfall
  apply max_lt
  · have hjpos : 0 < issuerLoss (L j) := (minShortfall_pos_of_gt hshort).2
    have hrest : 0 ≤ ∑ k ∈ s.erase j, issuerLoss (L k) :=
      Finset.sum_nonneg fun k _ => le_max_left 0 _
    have hsplit := Finset.add_sum_erase s (fun k => issuerLoss (L k)) hj
    linarith
  · rw [← Finset.sum_sub_distrib]
    apply Finset.sum_lt_sum
    · intro k _
      exact le_max_right 0 _
    · refine ⟨i, hi, ?_⟩
      unfold issuerLoss minShortfall
      rw [max_eq_left (sub_nonpos.mpr hsurplus.le)]
      linarith

end

end FortyTwo.Economics.Hardening.Saturation

#print axioms FortyTwo.Economics.Hardening.Saturation.minShortfall_eq_overflowRate
#print axioms FortyTwo.Economics.Hardening.Saturation.saturation_shortfall_ge
#print axioms FortyTwo.Economics.Hardening.Saturation.saturation_shortfall_eq_iff
#print axioms FortyTwo.Economics.Hardening.Saturation.minShortfall_slope_one_above
#print axioms FortyTwo.Economics.Hardening.Saturation.minShortfall_kink_at_capacity
#print axioms FortyTwo.Economics.Hardening.Saturation.issuerLoss_zero_of_le_reserve
#print axioms FortyTwo.Economics.Hardening.Saturation.issuerLoss_slope_one_above_reserve
#print axioms FortyTwo.Economics.Hardening.Saturation.issuerLoss_ratio_kink
#print axioms FortyTwo.Economics.Hardening.Saturation.pooling_reduces_shortfall
#print axioms FortyTwo.Economics.Hardening.Saturation.pooling_strictly_reduces_shortfall
