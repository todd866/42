/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Multilevel.Socioecology
import Anthro.Badge

/-!
# Fission–fusion: parties as a response to patch size

The hypothesis (sources in `docs/MULTILEVEL.md`): a band splits into foraging parties when food
patches are too small to feed the whole band, and re-forms when patches are large or when the
benefits of cohesion dominate; the tiers of a multilevel society are a response to the
distribution of food. Every actor is an individual person; parties and bands are cells of partitions
distribution of food. Every actor is an individual; parties and bands are cells of partitions
of individuals.

## Model (DEFINITION, a stated model)

A band of `N > 0` individuals forages either together, at a patch of `S ≥ 0` feeding sites of
quality `q > 0`, or split into parties of at most `S` each at separate patches. Together, the
expected intake is the scramble share `q min(S, N)/N` plus a cohesion benefit `β` (predation
dilution and the like); apart, it is `q`.

* `fission_optimal_iff` (PROVED, reusing `Socioecology.scramble_share_eq` and
  `Socioecology.wgc_strong_iff`): for `β ≥ 0`, fission is strictly better iff
  `S < N (1 - β/q)`: parties form exactly when patch size falls below a threshold
  proportional to band size.
* `fission_threshold_mono_band` (PROVED): for `0 < q` and `β ≤ q`, the threshold patch size
  rises with band size, so larger bands split at larger patches. If `β > q` the threshold
  `N (1 - β/q)` is negative and falls with `N`.
* `fission_threshold_mono_band` (PROVED): the threshold patch size rises with band size, so
  larger bands split at larger patches.

## Link to nested partitions and the badge threshold

* `fissionSociety` (DEFINITION): individuals, parties, band as a three-level
  `Unification.Anthro.Nested.MultilevelSociety` (levels `⊥ ≤ P ≤ ⊤`).
* `fission_raises_overlap` (PROVED, from `Unification.Anthro.Badge.overlap_antitone_refinement`):
  splitting a partition `Q` into a finer `P` weakly raises every individual's probability of
  meeting a non-member of its own cell.
* `fission_keeps_badge_favoured` (PROVED, from `Unification.Anthro.Badge.reliable_badge_favoured_iff`):
  if a reliable badge for the cells of `Q` beats its carrying cost, a reliable badge for the
  finer cells of `P` beats the same cost. Fission therefore never removes a tier from the set
  at which badges pay.
-/

namespace Anthro.Multilevel.PatchFission

noncomputable section

open Anthro.Multilevel.Socioecology
open Unification.Anthro.Badge
open Unification.Landauer (ProbDist)

/-! ## Fission threshold -/

/-- DEFINITION. Per-capita payoff of foraging together: scramble share plus cohesion benefit. -/
def togetherPayoff (q S N β : ℝ) : ℝ := q * min S N / N + β

/-- PROVED. **Fission threshold.** Splitting into parties is strictly better iff
`S < N (1 - β/q)`. -/
theorem fission_optimal_iff {q S N β : ℝ} (hq : 0 < q) (hN : 0 < N) (hβ : 0 ≤ β) :
    togetherPayoff q S N β < q ↔ S < N * (1 - β / q) := by
  unfold togetherPayoff
  rw [scramble_share_eq hN, ← wgc_strong_iff hq hN hβ]
  constructor <;> intro h <;> linarith

/-- PROVED. Larger bands split at larger patches: the threshold `N (1 - β/q)` is monotone in
`N` when `β ≤ q`. -/
theorem fission_threshold_mono_band {q β : ℝ} (hq : 0 < q) (hβq : β ≤ q) :
    Monotone fun N : ℝ => N * (1 - β / q) := by
  intro N N' hNN
  have : 0 ≤ 1 - β / q := by rw [sub_nonneg, div_le_one hq]; exact hβq
  exact mul_le_mul_of_nonneg_right hNN this

/-! ## Parties as a tier -/

variable {ι σ : Type*} [DecidableEq ι] {s : Finset ι}

/-- DEFINITION. Individuals (`⊥`), parties (`P`), band (`⊤`) as a multilevel society. -/
def fissionSociety (P : Finpartition s) : Unification.Anthro.Nested.MultilevelSociety s 2 where
  level l := if l = 0 then ⊥ else if l = 1 then P else ⊤
  bot_eq := by simp
  top_eq := by simp
  mono l hl := by
    interval_cases l <;> simp

/-- PROVED. Overlap is weakly decreasing from individuals through parties to the band. -/
theorem fissionSociety_overlap_antitone (P : Finpartition s) (focal : ↥s)
    (partners : ProbDist (↥s)) :
    Antitone fun tier : Fin 3 => overlap ((fissionSociety P).level tier) focal partners :=
  tier_overlap_antitone (fissionSociety P) focal partners

/-- PROVED. Splitting `Q` into finer parties `P` weakly raises out-of-cell encounters. -/
theorem fission_raises_overlap {P Q : Finpartition s} (hPQ : P ≤ Q) (focal : ↥s)
    (partners : ProbDist (↥s)) : overlap Q focal partners ≤ overlap P focal partners :=
  overlap_antitone_refinement hPQ focal partners

/-- PROVED. If a reliable badge for `Q`'s cells beats carrying cost `b`, a reliable badge for the
finer cells of `P` also does. -/
theorem fission_keeps_badge_favoured [DecidableEq σ] {P Q : Finpartition s} (hPQ : P ≤ Q)
    {labelP labelQ : Finset ι → σ}
    (relP : Set.InjOn labelP (↑P.parts : Set (Finset ι)))
    (relQ : Set.InjOn labelQ (↑Q.parts : Set (Finset ι)))
    (focal : ↥s) (partners : ProbDist (↥s)) {cFP cFN e b : ℝ} (hcost : cFP < cFN) (he : 0 < e)
    (hQ : b < badgeBenefit Q labelQ focal partners cFP cFN e) :
    b < badgeBenefit P labelP focal partners cFP cFN e := by
  rw [reliable_badge_favoured_iff Q relQ focal partners hcost he] at hQ
  rw [reliable_badge_favoured_iff P relP focal partners hcost he]
  exact hQ.trans_le (fission_raises_overlap hPQ focal partners)

end

end Anthro.Multilevel.PatchFission
