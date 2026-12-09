/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.Nested

/-!
# Nested partitions of a human population: refinement, unit sizes and forced depth

A multilevel human society is formalised upstream (`Unification.Anthro.Nested`) as a chain of
coarsening partitions of a finite set of individuals,
`⊥ = level 0 ≤ level 1 ≤ … ≤ level k = ⊤` (`MultilevelSociety`). Upstream also defines the
number of units per level (`unitCount`), the mean unit size (`meanLayerSize`), the mean
size ratio between adjacent levels (`scalingRatio`), and proves that the ratios multiply to
the population size (`prod_scalingRatio_eq_card`). Those are used here as BRIDGE results.

This module adds:

1. **Refinement across any two levels** (`level_le_of_le`, `unitCount_antitone`,
   `part_subset_of_le`): every unit at a lower level lies inside exactly one unit at any
   higher level, and the number of units never increases going up.
2. **Children and unit sizes** (`childCount`, `card_eq_sum_children`,
   `unitCount_eq_sum_childCount`): a unit is the disjoint union of its child units, so its
   size is the sum of their sizes, and the units of a level are counted by their parents.
3. **Per-unit branching bound forces unit sizes and depth**
   (`card_part_le_pow_of_branching`, `card_le_pow_of_branching`,
   `depth_ge_log_of_branching`): if no unit has more than `b` child units, every level-`l`
   unit has at most `b ^ l` members, the population has at most `b ^ k` members, and the
   number of levels is at least `log N / log b`.
4. **Mean-ratio bounds force depth** (`card_le_pow_of_scalingRatio_le`,
   `pow_le_card_of_le_scalingRatio`, `depth_ge_log_of_scalingRatio_le`,
   `depth_le_log_of_le_scalingRatio`): if every mean ratio is at most `r`, then `N ≤ r ^ k`
   and `k ≥ log N / log r`; if every mean ratio is at least `r > 1`, then `r ^ k ≤ N` and
   `k ≤ log N / log r`.

Individuals are the members of every unit. A unit is a set of individuals, not an agent.
No empirical claim is made in this module.
-/

namespace Unification.Anthro.SocialStructure

noncomputable section

open Finset Unification.Anthro.Nested Unification.Anthro.Price

variable {ι : Type*} [DecidableEq ι]

section Refinement

/-- Refinement across non-adjacent levels: for `l ≤ m ≤ k`, level `l` refines level `m`. -/
theorem level_le_of_le {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) {l m : ℕ}
    (hlm : l ≤ m) (hmk : m ≤ k) : M.level l ≤ M.level m := by
  induction m, hlm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hlm ih =>
    exact (ih (Nat.le_of_succ_le hmk)).trans (M.mono m (Nat.lt_of_succ_le hmk))

/-- The number of units never increases going up the chain. -/
theorem unitCount_antitone {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) {l m : ℕ}
    (hlm : l ≤ m) (hmk : m ≤ k) : unitCount M m ≤ unitCount M l :=
  Finpartition.card_mono (level_le_of_le M hlm hmk)

/-- An individual's unit at a lower level lies inside its unit at any higher level. -/
theorem part_subset_of_le {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) {l m : ℕ}
    (hlm : l ≤ m) (hmk : m ≤ k) {x : ι} (hx : x ∈ s) :
    (M.level l).part x ⊆ (M.level m).part x := by
  have hle := level_le_of_le M hlm hmk
  have ha : (M.level l).part x ∈ (M.level l).parts := (M.level l).part_mem.mpr hx
  have hsub := subset_parentPart hle ha
  rwa [parentPart_eq_part hle ha ((M.level l).mem_part hx)] at hsub

end Refinement

section Children

/-- The child units of a level-`(l+1)` unit `b`: the level-`l` units whose parent is `b`.
DEFINITION. -/
def children {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) {l : ℕ} (hl : l < k)
    (b : Finset ι) : Finset (Finset ι) :=
  groupFiber (M.level l).parts (parentPart (M.mono l hl)) b

/-- Number of child units of a level-`(l+1)` unit. DEFINITION. -/
def childCount {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) {l : ℕ} (hl : l < k)
    (b : Finset ι) : ℕ :=
  (children M hl b).card

/-- A unit's size is the sum of its child units' sizes. -/
theorem card_eq_sum_children {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k) {l : ℕ}
    (hl : l < k) {b : Finset ι} (hb : b ∈ (M.level (l + 1)).parts) :
    b.card = ∑ a ∈ children M hl b, a.card := by
  have hU := biUnion_fiber_parentPart (M.mono l hl) hb
  conv_lhs => rw [← hU]
  rw [card_biUnion]
  · rfl
  · intro a ha a' ha' hne
    have ha0 : a ∈ (M.level l).parts := (mem_filter.mp ha).1
    have ha0' : a' ∈ (M.level l).parts := (mem_filter.mp ha').1
    exact (M.level l).disjoint ha0 ha0' hne

/-- Units at level `l` are counted by their parents at level `l + 1`. -/
theorem unitCount_eq_sum_childCount {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k)
    {l : ℕ} (hl : l < k) :
    unitCount M l = ∑ b ∈ (M.level (l + 1)).parts, childCount M hl b := by
  unfold unitCount childCount children groupFiber
  exact card_eq_sum_card_fiberwise fun a ha => parentPart_mem (M.mono l hl) ha

end Children

section BranchingBound

/-- If no unit has more than `b` child units, every unit at level `l ≤ k` has at most
`b ^ l` members. -/
theorem card_part_le_pow_of_branching {s : Finset ι} {k : ℕ} (M : MultilevelSociety s k)
    {b : ℕ}
    (hbranch : ∀ l (hl : l < k), ∀ a ∈ (M.level (l + 1)).parts, childCount M hl a ≤ b) :
    ∀ l ≤ k, ∀ a ∈ (M.level l).parts, a.card ≤ b ^ l := by
  intro l
  induction l with
  | zero =>
    intro _ a ha
    rw [M.bot_eq] at ha
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp ha
    simp
  | succ l ih =>
    intro hl a ha
    have hlk : l < k := Nat.lt_of_succ_le hl
    rw [card_eq_sum_children M hlk ha, pow_succ, mul_comm]
    calc ∑ c ∈ children M hlk a, c.card
        ≤ ∑ _c ∈ children M hlk a, b ^ l :=
          sum_le_sum fun c hc => ih hlk.le c (mem_filter.mp hc).1
      _ = childCount M hlk a * b ^ l := by rw [sum_const, smul_eq_mul]; rfl
      _ ≤ b * b ^ l := Nat.mul_le_mul_right _ (hbranch l hlk a ha)

/-- Under a branching bound `b`, the population has at most `b ^ k` members. -/
theorem card_le_pow_of_branching {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {b : ℕ}
    (hbranch : ∀ l (hl : l < k), ∀ a ∈ (M.level (l + 1)).parts, childCount M hl a ≤ b) :
    s.card ≤ b ^ k := by
  have hmem : s ∈ (M.level k).parts := by
    rw [M.top_eq, parts_top_of_nonempty hs]; exact mem_singleton_self s
  exact card_part_le_pow_of_branching M hbranch k le_rfl s hmem

/-- Forced depth under a branching bound: with at most `b ≥ 2` child units per unit, a
society of `N` individuals needs at least `log N / log b` levels. -/
theorem depth_ge_log_of_branching {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {b : ℕ} (hb : 2 ≤ b)
    (hbranch : ∀ l (hl : l < k), ∀ a ∈ (M.level (l + 1)).parts, childCount M hl a ≤ b) :
    Real.log (s.card : ℝ) / Real.log (b : ℝ) ≤ (k : ℝ) := by
  have hcard := card_le_pow_of_branching hs M hbranch
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ hlogb, ← Real.log_pow]
  exact Real.log_le_log hN (by exact_mod_cast hcard)

end BranchingBound

section MeanRatioBounds

/-- If every mean ratio between adjacent levels is at most `r`, then `N ≤ r ^ k`. -/
theorem card_le_pow_of_scalingRatio_le {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {r : ℝ} (hr : ∀ l < k, scalingRatio M l ≤ r) :
    (s.card : ℝ) ≤ r ^ k := by
  have hpow : r ^ k = ∏ _l ∈ range k, r := by rw [prod_const, card_range]
  rw [← prod_scalingRatio_eq_card hs M, hpow]
  refine Finset.prod_le_prod₀ (fun l hl => ?_) (fun l hl => hr l (mem_range.mp hl))
  exact le_trans zero_le_one (scalingRatio_ge_one hs M (mem_range.mp hl))

/-- If every mean ratio between adjacent levels is at least `r ≥ 0`, then `r ^ k ≤ N`. -/
theorem pow_le_card_of_le_scalingRatio {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ l < k, r ≤ scalingRatio M l) :
    r ^ k ≤ (s.card : ℝ) := by
  have hpow : r ^ k = ∏ _l ∈ range k, r := by rw [prod_const, card_range]
  rw [← prod_scalingRatio_eq_card hs M, hpow]
  exact Finset.prod_le_prod₀ (fun _ _ => hr0) (fun l hl => hr l (mem_range.mp hl))

/-- Forced depth from a ceiling on mean ratios: if every mean ratio is at most `r > 1`, the
society has at least `log N / log r` levels. -/
theorem depth_ge_log_of_scalingRatio_le {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {r : ℝ} (hr1 : 1 < r) (hr : ∀ l < k, scalingRatio M l ≤ r) :
    Real.log (s.card : ℝ) / Real.log r ≤ (k : ℝ) := by
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ hlogr, ← Real.log_pow]
  exact Real.log_le_log hN (card_le_pow_of_scalingRatio_le hs M hr)

/-- Depth ceiling from a floor on mean ratios: if every mean ratio is at least `r > 1`, the
society has at most `log N / log r` levels. -/
theorem depth_le_log_of_le_scalingRatio {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {r : ℝ} (hr1 : 1 < r) (hr : ∀ l < k, r ≤ scalingRatio M l) :
    (k : ℝ) ≤ Real.log (s.card : ℝ) / Real.log r := by
  have hlogr : 0 < Real.log r := Real.log_pos hr1
  rw [le_div_iff₀ hlogr, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by linarith) k)
    (pow_le_card_of_le_scalingRatio hs M (by linarith) hr)

end MeanRatioBounds

end

end Unification.Anthro.SocialStructure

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
