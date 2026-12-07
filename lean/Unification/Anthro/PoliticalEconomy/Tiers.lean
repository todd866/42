/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.Nested
import Unification.Anthro.Badge

/-!
# Multilevel Polity Tiers for Political Economy

Shared five-tier social hierarchy over a finite set of individuals, reusing
`Unification.Anthro.Nested.MultilevelSociety` and `Unification.Anthro.Badge`.

## Modeling commitments

1. **Individuals are the agents.** Every strategy, payoff, enforcement load, and
   classification error belongs to an individual `i ∈ s`.
2. **Tiers are a monotone chain of partitions.** The five social tiers are
   `individual (0) ≤ unit (1) ≤ band (2) ≤ community (3) ≤ state (4)`,
   instantiated as `Nested.MultilevelSociety s 4`.
3. **No identity-group primitives.** Cells enter models strictly through structural
   parameters (legitimacy, enforcement reliability, debt stress, badge visibility,
   protection), never as primitive group identities.
4. **Empirical identifications are tagged `ClaimStatus.conjecture`.** Theorems prove
   structural consequences of stated hypotheses; historical and empirical cases are
   separated as explicit conjectures.
-/

namespace Unification.Anthro.PoliticalEconomy

/-- Five nested social tiers from individual to state. -/
inductive Tier : Type
  | individual
  | unit
  | band
  | community
  | state
  deriving DecidableEq, Repr

namespace Tier

/-- Numeric index of a tier in `0..4`. -/
def toNat : Tier → ℕ
  | .individual => 0
  | .unit => 1
  | .band => 2
  | .community => 3
  | .state => 4

/-- Finite index of a tier in `Fin 5`. -/
def toFin : Tier → Fin 5
  | .individual => ⟨0, by decide⟩
  | .unit => ⟨1, by decide⟩
  | .band => ⟨2, by decide⟩
  | .community => ⟨3, by decide⟩
  | .state => ⟨4, by decide⟩

/-- The four sub-state tiers (all tiers strictly below `.state`). -/
def lowerTiers : List Tier := [.individual, .unit, .band, .community]

/-- All five tiers in order from finest to coarsest. -/
def allTiers : List Tier := [.individual, .unit, .band, .community, .state]

instance : Fintype Tier where
  elems := {.individual, .unit, .band, .community, .state}
  complete t := by cases t <;> simp

theorem toNat_eq_toFin_val (t : Tier) : t.toNat = t.toFin.val := by
  cases t <;> rfl

theorem toNat_le_four (t : Tier) : t.toNat ≤ 4 := by
  cases t <;> decide

theorem card_tier : Fintype.card Tier = 5 := rfl

end Tier

/-- Explicit epistemic status tag separating proved theorems from empirical conjectures. -/
inductive ClaimStatus : Type
  | proved
  | conjecture
  deriving DecidableEq, Repr

/-- A five-tier multilevel polity on a finite set of individuals `s`:
`level 0 = ⊥` (individuals) through `level 4 = ⊤` (state). -/
abbrev Polity {ι : Type*} [DecidableEq ι] (s : Finset ι) :=
  Unification.Anthro.Nested.MultilevelSociety s 4

namespace Polity

variable {ι : Type*} [DecidableEq ι] {s : Finset ι}

/-- The partition of individuals at tier `t`. -/
noncomputable def tierPartition (M : Polity s) (t : Tier) : Finpartition s :=
  M.level t.toNat

/-- Finer tiers refine coarser tiers along the five-tier chain. -/
theorem tier_mono (M : Polity s) {t₁ t₂ : Tier} (h : t₁.toNat ≤ t₂.toNat) :
    M.tierPartition t₁ ≤ M.tierPartition t₂ := by
  unfold tierPartition
  have hlevels : ∀ {a b : ℕ}, a ≤ b → b ≤ 4 → M.level a ≤ M.level b := by
    intro a b hab hb
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih => exact (ih (Nat.le_of_succ_le hb)).trans (M.mono m hb)
  exact hlevels h t₂.toNat_le_four

/-- The individual tier is the discrete singleton partition `⊥`. -/
theorem individual_eq_bot (M : Polity s) : M.tierPartition .individual = ⊥ :=
  M.bot_eq

/-- The state tier is the single-cell universal partition `⊤`. -/
theorem state_eq_top (M : Polity s) : M.tierPartition .state = ⊤ :=
  M.top_eq

/-- Out-of-cell encounter overlap is antitone as one moves from finer to coarser tiers. -/
theorem tier_overlap_antitone (M : Polity s) (focal : ↥s)
    (partners : Unification.Landauer.ProbDist (↥s)) {t₁ t₂ : Tier}
    (h : t₁.toNat ≤ t₂.toNat) :
    Unification.Anthro.Badge.overlap (M.tierPartition t₂) focal partners ≤
      Unification.Anthro.Badge.overlap (M.tierPartition t₁) focal partners :=
  Unification.Anthro.Badge.overlap_antitone_refinement (M.tier_mono h) focal partners

/-- Summing any individual-level quantity over the whole population equals summing
cell subtotals across the parts of any tier `t`. -/
theorem sum_eq_sum_tier_parts (M : Polity s) (t : Tier) (f : ι → ℝ) :
    ∑ i ∈ s, f i = ∑ c ∈ (M.tierPartition t).parts, ∑ i ∈ c, f i := by
  classical
  have hsup := (M.tierPartition t).sup_parts
  conv_lhs => rw [← hsup, Finset.sup_eq_biUnion]
  exact Finset.sum_biUnion fun a ha b hb hab =>
    (M.tierPartition t).disjoint ha hb hab

end Polity

end Unification.Anthro.PoliticalEconomy
