/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.SocialStructure.FissionFusion
import Anthro.Legibility.Segmentary
import Anthro.Codes.MeasuredFlatness
import Anthro.Codes.CodeSubstitution

/-!
# Flat versus tiered societies: results reused from the codes and structure layers

Three results already proved in this repository for persons are applied here to bands.
Nothing is re-proved: each statement below composes existing theorems, and the labels say so.
Every actor is an individual person.
# Flat versus tiered primate societies: results reused from the codes and structure layers

Three results already proved in this repository for persons are applied here to primate bands.
Nothing is re-proved: each statement below composes existing theorems, and the labels say so.
Every actor is an individual animal.

* `tiered_exceeds_flat_cap` (PROVED, composing
  `Unification.Anthro.SocialStructure.sustainable_iff_card_le` and
  `Unification.Anthro.Legibility.Segmentary.card_uniform_group`): **hierarchy versus flat
  group size.** If each individual can keep relationships with at most `b - 1` others
  (`maxGroupSize T τ = b ≥ 2`), a cohesive flat group is capped at `b`. A nested society in
  which every smallest unit has `b` members (sustainable) and units nest `D ≥ 2` deep has
  `b^D` members at the top, which no flat group of that budget can hold. The general scaling
  law for hierarchical versus flat group size is developed on the `scaling` branch and is not
  on `main`; this file uses only `main`.
* `measured_flat_band` (BRIDGE to `Anthro.Codes.MeasuredFlatness.flat_vs_chain`): **measured
  flat is not flat.** If a dominance measure reads only some dimensions of status (for
  instance displacement at feeding sites, ignoring coalitionary support), a fully tied band and
  a band with a strict hierarchy on the ignored dimension give identical readings.
* `badge_reach_vs_ties` (BRIDGE to `Anthro.Codes.CodeSubstitution.ties_only_bounded` and
  `reach_unbounded`): **codes substitute for ties.** An individual who deals with others only
  through individual relationships reaches at most `⌊T/τ⌋` of them; with one category code (a
  unit or band badge) the reach is unbounded in the category's size.
-/

namespace Anthro.Multilevel.FlatVsTiered

noncomputable section

open Finset

/-- PROVED. **Hierarchy beats the flat cap.** With `maxGroupSize T τ = b ≥ 2` and depth
`D ≥ 2`, in the uniform nested society with branching `b` every smallest unit (level `1`) is a
sustainable group, the top unit (level `D`) has `b^D` members, and it is not sustainable as a
flat group. -/
theorem tiered_exceeds_flat_cap {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) {b D : ℕ}
    (hb : Unification.Anthro.SocialStructure.maxGroupSize T τ = b) (hb2 : 2 ≤ b)
    (hD : 2 ≤ D) (x : Fin D → Fin b) :
    Unification.Anthro.SocialStructure.Sustainable T τ
        (Unification.Anthro.Legibility.Segmentary.group
          (Unification.Anthro.Legibility.Segmentary.uniform D b) 1 x) ∧
      #(Unification.Anthro.Legibility.Segmentary.group
          (Unification.Anthro.Legibility.Segmentary.uniform D b) D x) = b ^ D ∧
      ¬ Unification.Anthro.SocialStructure.Sustainable T τ
        (Unification.Anthro.Legibility.Segmentary.group
          (Unification.Anthro.Legibility.Segmentary.uniform D b) D x) := by
  have h1 := Unification.Anthro.Legibility.Segmentary.card_uniform_group (b := b)
    (show 1 ≤ D by omega) x
  have hDcard := Unification.Anthro.Legibility.Segmentary.card_uniform_group (b := b) le_rfl x
  refine ⟨?_, hDcard, ?_⟩
  · rw [Unification.Anthro.SocialStructure.sustainable_iff_card_le hT hτ, h1, hb, pow_one]
  · rw [Unification.Anthro.SocialStructure.sustainable_iff_card_le hT hτ, hDcard, hb, not_le]
    calc b = b ^ 1 := (pow_one b).symm
      _ < b ^ D := Nat.pow_lt_pow_right (by omega) (by omega)

/-- BRIDGE (`Anthro.Codes.MeasuredFlatness.flat_vs_chain`). A dominance measure `μ` that ignores
status dimension `c` cannot tell a fully tied band from a strict hierarchy of the same size. -/
theorem measured_flat_band {d : ℕ} {β : Type*} {μ : (Fin d → ℝ) → β} {c : Fin d}
    (hμ : Anthro.Codes.MeasuredFlatness.Ignores μ c) (v₀ : Fin d → ℝ) (n : ℕ) :
    ∃ flat chain : Fin n → (Fin d → ℝ),
      (∀ i j, flat i = flat j) ∧ StrictMono chain ∧ ∀ i, μ (flat i) = μ (chain i) :=
  Anthro.Codes.MeasuredFlatness.flat_vs_chain hμ v₀ n

/-- BRIDGE (`Anthro.Codes.CodeSubstitution`). With ties only, reach is at most `⌊T/τ⌋`; with
one category code costing `σ ≤ T`, for every `M` some category size gives reach above `M`. -/
theorem badge_reach_vs_ties {R : ℕ} {T τ σ : ℝ} (hτ : 0 < τ) (hT : 0 ≤ T) (hσT : σ ≤ T)
    (hR : 0 < R) :
    (∀ (n : Fin R → ℕ) (t : ℕ),
        Anthro.Codes.CodeSubstitution.Feasible T τ σ t (∅ : Finset (Fin R)) →
          Anthro.Codes.CodeSubstitution.reach n t ∅ ≤ ⌊T / τ⌋₊) ∧
      ∀ M : ℕ, ∃ n : Fin R → ℕ, ∃ K : Finset (Fin R),
        Anthro.Codes.CodeSubstitution.Feasible T τ σ 0 K ∧
          M < Anthro.Codes.CodeSubstitution.reach n 0 K :=
  ⟨fun n _ hf => Anthro.Codes.CodeSubstitution.ties_only_bounded hτ hT n hf,
    fun M => Anthro.Codes.CodeSubstitution.reach_unbounded hσT hR M⟩

end

end Anthro.Multilevel.FlatVsTiered
