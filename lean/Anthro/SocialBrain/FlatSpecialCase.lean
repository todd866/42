/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Scaling.FlatBound
import Anthro.Scaling.Codes
import Anthro.Scaling.MeasuredFlat
import Anthro.SocialStructure.FissionFusion

/-!
# The flat special case: time-budget group-size limits apply to flat all-pairs networks only

This module composes `Anthro.Scaling.{FlatBound, Codes, MeasuredFlat}` with
`Anthro.SocialStructure.FissionFusion` to state precisely what a social-time budget bounds
and what it does not bound.

A social-time budget `T ≥ 0` with per-tie maintenance cost `τ > 0` caps a flat, all-pairs,
code-free group at `⌊T / τ⌋₊ + 1` (`FlatBound.flat_max`). That cap does **not** bound human
societies organised through hierarchy or shared codes:

* `flat_cap_exceeded_by_hierarchy` (PROVED): whenever `⌊T / τ⌋₊ ≥ 3`, every depth `d ≥ 2`
  yields a feasible `b`-ary hierarchy (at widest span `b = ⌊T / τ⌋₊ - 1`) whose size strictly
  exceeds the flat maximum `⌊T / τ⌋₊ + 1`.
* `flat_cap_unbounded_by_hierarchy` (PROVED): whenever `⌊T / τ⌋₊ ≥ 3`, for **every** target
  population `M`, there is a feasible hierarchy under the exact same per-person budget `(T, τ)`
  of size at least `max M (⌊T / τ⌋₊ + 2)`.
* `flat_cap_exceeded_by_code` (PROVED): whenever a shared code costs `κ ≤ T`, for every target
  `M` larger than the flat maximum there is a feasible group of size `M` under the same `(T, τ)`
  — and by `Codes.beyond_flat_iff`, above the flat cap a universal code is both necessary and
  sufficient.
* `flat_cap_is_flat_only` (PROVED): unified theorem combining the exact flat cap, hierarchy
  bypass, universal-code bypass, and the `MeasuredFlat` observational caveat (a hierarchy on
  `n + 1` persons differs from a flat group yet produces an identical tie census on a sample
  of `n` pairs).
* `sustainable_flat_cap_eq_flat_max` (DEFINITION): reconciles `FissionFusion.maxGroupSize`
  (`⌊T / τ⌋₊ + 1`) with `FlatBound.flat_max` so both time-budget layers share one cap.

Reading (THESIS): the time-budget group-size ceiling derived in the social brain literature
(Dunbar 1993, *Behavioral and Brain Sciences* 16:681–694) limits a flat, all-pairs, code-free
tie network, not human society.
-/

namespace Unification.Anthro.SocialBrain.FlatSpecialCase

open Unification.Anthro.Scaling.FlatBound
open Unification.Anthro.Scaling.Codes
open Unification.Anthro.Scaling.MeasuredFlat
open Unification.Anthro.SocialStructure

/-- DEFINITION (definitional equality, `rfl`). Reconciles the two time-budget caps in the
repository: `FissionFusion.maxGroupSize T τ = ⌊T / τ⌋₊ + 1`, the exact flat all-pairs maximum. -/
theorem sustainable_flat_cap_eq_flat_max (T τ : ℝ) :
    maxGroupSize T τ = ⌊T / τ⌋₊ + 1 := rfl

/-- PROVED. Under any social-time budget `(T, τ)` with `⌊T / τ⌋₊ ≥ 3`, a flat all-pairs group
is capped at `⌊T / τ⌋₊ + 1`, while a `b`-ary hierarchy of depth `d ≥ 2` at the widest feasible
span `b = ⌊T / τ⌋₊ - 1` stays within everyone's budget and strictly exceeds the flat cap. -/
theorem flat_cap_exceeded_by_hierarchy {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ)
    (hm : 3 ≤ ⌊T / τ⌋₊) {d : ℕ} (hd : 2 ≤ d) :
    (∀ N, 1 ≤ N → FlatFeasible T τ N → N ≤ ⌊T / τ⌋₊ + 1) ∧
      TreeFeasible T τ (⌊T / τ⌋₊ - 1) d ∧
      ⌊T / τ⌋₊ + 1 < treeSize (⌊T / τ⌋₊ - 1) d := by
  have hflat := (flat_max hT hτ).2
  have htree := tree_beats_flat hT hτ hm hd
  exact ⟨hflat, htree.1, htree.2⟩

/-- PROVED. Under any social-time budget `(T, τ)` with `⌊T / τ⌋₊ ≥ 3`, hierarchies under the
exact same per-person budget reach arbitrarily large populations: for every target `M`, some
depth `d` gives a feasible hierarchy strictly exceeding both `M` and the flat maximum. -/
theorem flat_cap_unbounded_by_hierarchy {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ)
    (hm : 3 ≤ ⌊T / τ⌋₊) (M : ℕ) :
    ∃ d : ℕ, TreeFeasible T τ (⌊T / τ⌋₊ - 1) d ∧
      max M (⌊T / τ⌋₊ + 1) < treeSize (⌊T / τ⌋₊ - 1) d := by
  set b := ⌊T / τ⌋₊ - 1
  have hb : 2 ≤ b := by omega
  have hspan : ((b : ℝ) + 1) * τ ≤ T := by
    have hcast : ((b : ℝ) + 1) = (⌊T / τ⌋₊ : ℝ) := by
      simp only [b]
      rw [Nat.cast_sub (by omega : 1 ≤ ⌊T / τ⌋₊), Nat.cast_one]
      ring
    rw [hcast, ← le_div_iff₀ hτ]
    exact Nat.floor_le (div_nonneg hT hτ.le)
  have hreach := tree_reaches hτ hb hspan (max M (⌊T / τ⌋₊ + 1) + 1)
  refine ⟨Nat.clog b (max M (⌊T / τ⌋₊ + 1) + 1), hreach.1, ?_⟩
  omega

/-- PROVED. Under any social-time budget `(T, τ)` and shared-code cost `κ ≤ T`, every group size
`N` above the flat maximum `⌊T / τ⌋₊ + 1` is feasible via a universal code — and above the flat
maximum, a group is feasible iff everyone holds the code and `κ ≤ T`. -/
theorem flat_cap_exceeded_by_code {T τ κ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hκ : κ ≤ T)
    {N : ℕ} (hN : ⌊T / τ⌋₊ + 1 < N) :
    ¬ FlatFeasible T τ N ∧
      Unification.Anthro.Scaling.Codes.Feasible T τ κ (Finset.univ : Finset (Fin N)) ∧
      (∀ H : Finset (Fin N), Unification.Anthro.Scaling.Codes.Feasible T τ κ H ↔
        H = Finset.univ ∧ κ ≤ T) := by
  have hnotflat : ¬ FlatFeasible T τ N := by
    intro hf
    have hle := (flat_max hT hτ).2 N (by omega) hf
    omega
  have hall : Unification.Anthro.Scaling.Codes.Feasible T τ κ (Finset.univ : Finset (Fin N)) :=
    (all_code_feasible_iff (N := N) (by omega)).2 hκ
  have hiff : ∀ H : Finset (Fin N), Unification.Anthro.Scaling.Codes.Feasible T τ κ H ↔
      H = Finset.univ ∧ κ ≤ T :=
    fun H => beyond_flat_iff hT hτ hN H
  exact ⟨hnotflat, hall, hiff⟩

/-- PROVED. **The flat special case (composite statement).**
Under a social-time budget `(T, τ)` with `⌊T / τ⌋₊ ≥ 3` and affordable shared code `κ ≤ T`:
1. Every flat all-pairs group is capped at `N_flat = ⌊T / τ⌋₊ + 1`.
2. For every target `M`, both a feasible hierarchy and a feasible universal-code group under the
   same per-person budget `(T, τ)` strictly exceed `max M N_flat`.
3. Any hierarchy on `n + 1` persons (`n ≥ 2`) is distinct from the flat group yet yields the
   exact same tie census on a nonempty sample of `n` pairs — so a sampled tie census reading as
   flat does not rule out underlying hierarchy. -/
theorem flat_cap_is_flat_only {T τ κ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ)
    (hm : 3 ≤ ⌊T / τ⌋₊) (hκ : κ ≤ T) (M : ℕ) {n : ℕ} (hn : 2 ≤ n)
    {p : Fin n → Fin (n + 1)} (hp : IsSuperior p) :
    (∀ N, 1 ≤ N → FlatFeasible T τ N → N ≤ ⌊T / τ⌋₊ + 1) ∧
      (∃ d : ℕ, TreeFeasible T τ (⌊T / τ⌋₊ - 1) d ∧
        max M (⌊T / τ⌋₊ + 1) < treeSize (⌊T / τ⌋₊ - 1) d) ∧
      (let N := max M (⌊T / τ⌋₊ + 1) + 1
       ¬ FlatFeasible T τ N ∧
         Unification.Anthro.Scaling.Codes.Feasible T τ κ (Finset.univ : Finset (Fin N))) ∧
      (hier p ≠ flat n ∧ ∃ S, S.Nonempty ∧ S ⊆ flat n ∧ S.card = n ∧
        census (hier p) S = census (flat n) S) := by
  have hflat := (flat_max hT hτ).2
  have hhier := flat_cap_unbounded_by_hierarchy hT hτ hm M
  have hcode := flat_cap_exceeded_by_code hT hτ hκ
    (N := max M (⌊T / τ⌋₊ + 1) + 1) (by omega)
  have hmeas := measured_flat hp hn
  exact ⟨hflat, hhier, ⟨hcode.1, hcode.2.1⟩, hmeas⟩

end Unification.Anthro.SocialBrain.FlatSpecialCase
