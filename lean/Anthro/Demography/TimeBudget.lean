/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Social time budgets and group size

Dunbar (1993, *Coevolution of neocortical size, group size and language in humans*,
Behavioral and Brain Sciences 16, 681–735 [verify]); Dunbar (1996, *Grooming, Gossip, and the
Evolution of Language*, Faber [verify]).

## Model (DEFINITION)

A person has social time `T ≥ 0` per period. Keeping a social tie requires a servicing
session of length `τ > 0` per period.

* One-to-one servicing (grooming, a private visit): each session services one tie, so `N`
  ties need `N` sessions. Feasible iff `N τ ≤ T`.
* Broadcast servicing (conversation reaching `k ≥ 1` people at once): each session services
  up to `k` ties, so `N` ties need `⌈N / k⌉` sessions. Feasible iff `⌈N / k⌉ τ ≤ T`.

## Main results

* `groom_feasible_iff` / `groom_capacity` (PROVED): `N` ties are feasible one-to-one iff
  `N ≤ ⌊T / τ⌋`; the maximum is exactly `⌊T / τ⌋`.
* `capacity_linear` (ILLUSTRATION): the real capacity `T / τ` is linear in social time.
* `broadcast_feasible_iff` / `broadcast_capacity` (PROVED): with broadcast to `k`, `N` ties are
  feasible iff `N ≤ k ⌊T / τ⌋`; the maximum is exactly `k` times the one-to-one maximum.

THESIS (not proved): that language let human groups outgrow the size one-to-one social time
allows, by servicing several ties at once ("language as cheap grooming"). The theorem says
only that a `k`-fold channel gives exactly `k`-fold capacity under a fixed time per tie.
-/

namespace Anthro.Demography.TimeBudget

noncomputable section

/-- DEFINITION. One-to-one feasibility of `N` ties. -/
def GroomFeasible (T τ : ℝ) (N : ℕ) : Prop := (N : ℝ) * τ ≤ T

/-- DEFINITION. Sessions needed to service `N` ties when each session reaches `k`:
`⌈N / k⌉`. -/
def sessions (k N : ℕ) : ℕ := (N + k - 1) / k

/-- DEFINITION. Broadcast feasibility of `N` ties. -/
def BroadcastFeasible (T τ : ℝ) (k N : ℕ) : Prop := (sessions k N : ℝ) * τ ≤ T

/-- DEFINITION. Real-valued capacity `T / τ`. -/
def capacity (T τ : ℝ) : ℝ := T / τ

/-- PROVED. `N` ties are feasible one-to-one iff `N ≤ ⌊T / τ⌋`. -/
theorem groom_feasible_iff {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (N : ℕ) :
    GroomFeasible T τ N ↔ N ≤ ⌊T / τ⌋₊ := by
  unfold GroomFeasible
  rw [Nat.le_floor_iff (div_nonneg hT hτ.le), le_div_iff₀ hτ]

/-- PROVED. The one-to-one maximum group size is exactly `⌊T / τ⌋`. -/
theorem groom_capacity {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) :
    IsGreatest {N : ℕ | GroomFeasible T τ N} ⌊T / τ⌋₊ :=
  ⟨(groom_feasible_iff hT hτ _).mpr le_rfl, fun _ hN => (groom_feasible_iff hT hτ _).mp hN⟩

/-- ILLUSTRATION (definitional). Real capacity is linear in social time. -/
theorem capacity_linear (a b T₁ T₂ τ : ℝ) :
    capacity (a * T₁ + b * T₂) τ = a * capacity T₁ τ + b * capacity T₂ τ := by
  unfold capacity; ring

/-- `⌈N / k⌉ ≤ s ↔ N ≤ k s` for `k ≥ 1`. -/
lemma sessions_le_iff {k : ℕ} (hk : 0 < k) (N s : ℕ) : sessions k N ≤ s ↔ N ≤ k * s := by
  unfold sessions
  rw [Nat.div_le_iff_le_mul_add_pred hk]
  omega

/-- PROVED. With broadcast to `k ≥ 1`, `N` ties are feasible iff `N ≤ k ⌊T / τ⌋`. -/
theorem broadcast_feasible_iff {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) {k : ℕ} (hk : 0 < k)
    (N : ℕ) : BroadcastFeasible T τ k N ↔ N ≤ k * ⌊T / τ⌋₊ := by
  unfold BroadcastFeasible
  rw [← sessions_le_iff hk, Nat.le_floor_iff (div_nonneg hT hτ.le), le_div_iff₀ hτ]

/-- PROVED. The broadcast maximum is exactly `k` times the one-to-one maximum. -/
theorem broadcast_capacity {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) {k : ℕ} (hk : 0 < k) :
    IsGreatest {N : ℕ | BroadcastFeasible T τ k N} (k * ⌊T / τ⌋₊) :=
  ⟨(broadcast_feasible_iff hT hτ hk _).mpr le_rfl,
    fun _ hN => (broadcast_feasible_iff hT hτ hk _).mp hN⟩

/-- ILLUSTRATION (definitional). One-to-one servicing is the case `k = 1`. -/
theorem broadcast_one (T τ : ℝ) (N : ℕ) : BroadcastFeasible T τ 1 N ↔ GroomFeasible T τ N := by
  unfold BroadcastFeasible GroomFeasible sessions
  simp

end

end Anthro.Demography.TimeBudget
