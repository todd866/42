/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.Price
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Fission under a social-time budget

Each individual has a time budget `T ≥ 0` per period for maintaining relationships, and a
relationship with another member stays alive only if the individual gives it at least
`τ > 0` of that time. A group is **sustainable** when some allocation of time lets every
member keep a relationship with every other member within budget (`Sustainable`,
DEFINITION). The group is not an agent; the budget belongs to each individual.

The time constraint on human relationships is argued in, among others:

* A. Sutcliffe, R. Dunbar, J. Binder, H. Arrow (2012), *Relationships and the social brain:
  integrating psychological and evolutionary perspectives*, British Journal of Psychology
  **103**(2), 149–168, doi `10.1111/j.2044-8295.2011.02061.x`.
* G. Miritello, R. Lara, M. Cebrian, E. Moro (2013), *Limited communication capacity
  unveils strategies for human interaction*, Scientific Reports **3**, 1950,
  doi `10.1038/srep01950`.

Neither source states the formula below; it is our derivation under the stated assumptions
(every member keeps a relationship with every other member; each relationship needs at least
`τ` of each partner's time; the budget is the same for everyone).

## Main results

1. **Threshold formula** (`sustainable_iff`, `maxGroupSize`, `sustainable_iff_card_le`):
   a group is sustainable if and only if `(n - 1) · τ ≤ T`, that is
   `n ≤ ⌊T / τ⌋ + 1`.
2. **Fission into the fewest groups** (`fission_iff`): a population of `N` can be divided
   into at most `m ≥ 1` sustainable groups if and only if `N ≤ m · (⌊T/τ⌋ + 1)`. So a group
   that grows past the threshold must split, and needs at least `⌈N / (⌊T/τ⌋ + 1)⌉` daughter
   groups.
3. **Binary fission** (`binary_fission_of_just_over`): a group that has just passed the
   threshold (size at most twice the threshold) can always split into two sustainable
   groups.
4. **Fusion** (`fusion_iff`): two disjoint groups can merge into one sustainable group if and
   only if their sizes sum to at most the threshold.
5. **Nesting alone does not relax the budget** (`layered_time_uniform`, `layered_time_ge`,
   `layered_time_le`; ILLUSTRATION, elementary telescoping): if relationships at every layer
   cost the same `τ`, the time an individual needs over nested layers of sizes
   `1 = n₀ ≤ n₁ ≤ … ≤ n_k = N` telescopes to `(N - 1) · τ`. If every layer's relationships
   cost at least `τ₀`, the time needed is at least `(N - 1) · τ₀`, so within budget `T` the
   society is no larger than the uniform threshold; only cheaper outer relationships allow a
   larger one, and then the time is at most `(N - 1) · τ₀` for the ceiling `τ₀`.
-/

namespace Unification.Anthro.SocialStructure

noncomputable section

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- A group `g` is sustainable under time budget `T` and minimum time per relationship `τ`
if some allocation `a i j` (time individual `i` gives to the relationship with `j`) keeps
every member within budget while giving every other member at least `τ`. DEFINITION. -/
def Sustainable (T τ : ℝ) (g : Finset ι) : Prop :=
  ∃ a : ι → ι → ℝ,
    (∀ i ∈ g, ∑ j ∈ g.erase i, a i j ≤ T) ∧ (∀ i ∈ g, ∀ j ∈ g, i ≠ j → τ ≤ a i j)

/-- **Threshold formula.** A group of `n` is sustainable iff `(n - 1) · τ ≤ T`. -/
theorem sustainable_iff {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (g : Finset ι) :
    Sustainable T τ g ↔ ((g.card : ℝ) - 1) * τ ≤ T := by
  constructor
  · rintro ⟨a, hbud, htie⟩
    rcases g.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp; linarith
    · have hsum : ∑ _j ∈ g.erase i, τ ≤ ∑ j ∈ g.erase i, a i j :=
        sum_le_sum fun j hj => htie i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
      rw [sum_const, card_erase_of_mem hi, nsmul_eq_mul,
        Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr ⟨i, hi⟩)),
        Nat.cast_one] at hsum
      linarith [hbud i hi]
  · intro h
    refine ⟨fun _ _ => τ, fun i hi => ?_, fun _ _ _ _ _ => le_rfl⟩
    rw [sum_const, card_erase_of_mem hi, nsmul_eq_mul,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (card_ne_zero.mpr ⟨i, hi⟩)), Nat.cast_one]
    exact h

/-- The largest sustainable group size, `⌊T / τ⌋ + 1`. DEFINITION. -/
def maxGroupSize (T τ : ℝ) : ℕ := ⌊T / τ⌋₊ + 1

lemma maxGroupSize_pos (T τ : ℝ) : 0 < maxGroupSize T τ := Nat.succ_pos _

/-- A group is sustainable iff its size is at most `⌊T / τ⌋ + 1`. -/
theorem sustainable_iff_card_le {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (g : Finset ι) :
    Sustainable T τ g ↔ g.card ≤ maxGroupSize T τ := by
  rw [sustainable_iff hT hτ, ← le_div_iff₀ hτ, maxGroupSize]
  rcases Nat.eq_zero_or_pos g.card with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, zero_sub, zero_le, iff_true]
    exact le_trans (by norm_num) (div_nonneg hT hτ.le)
  · have hc : ((g.card : ℝ) - 1) = ((g.card - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
    rw [hc, ← Nat.le_floor_iff (div_nonneg hT hτ.le)]
    omega

/-- **Fission.** For `m ≥ 1`, a population `s` can be assigned to `m` groups each of which is
sustainable iff `|s| ≤ m · (⌊T/τ⌋ + 1)`. -/
theorem fission_iff {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (s : Finset ι) {m : ℕ} (hm : 0 < m) :
    (∃ f : ι → Fin m, ∀ j, Sustainable T τ (s.filter (fun i => f i = j))) ↔
      s.card ≤ m * maxGroupSize T τ := by
  set n := maxGroupSize T τ with hn
  have hnpos : 0 < n := maxGroupSize_pos T τ
  constructor
  · rintro ⟨f, hf⟩
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
    calc ∑ j ∈ (univ : Finset (Fin m)), (s.filter (fun i => f i = j)).card
        ≤ ∑ _j ∈ (univ : Finset (Fin m)), n :=
          sum_le_sum fun j _ => (sustainable_iff_card_le hT hτ _).mp (hf j)
      _ = m * n := by simp
  · intro hcard
    let idx : ι → ℕ := fun i => if h : i ∈ s then (s.equivFin ⟨i, h⟩ : ℕ) else 0
    have hidx_lt : ∀ i ∈ s, idx i < s.card := by
      intro i hi; simp only [idx, dite_eq_left hi]; exact (s.equivFin ⟨i, hi⟩).isLt
    have hidx_inj : Set.InjOn idx s := by
      intro i hi i' hi' h
      simp only [idx, dite_eq_left (mem_coe.mp hi), dite_eq_left (mem_coe.mp hi')] at h
      have := s.equivFin.injective (Fin.ext h)
      exact congrArg Subtype.val this
    let f : ι → Fin m := fun i => ⟨min (idx i / n) (m - 1), by omega⟩
    refine ⟨f, fun j => (sustainable_iff_card_le hT hτ _).mpr ?_⟩
    have hdiv : ∀ i ∈ s, idx i / n < m := by
      intro i hi
      rw [Nat.div_lt_iff_lt_mul hnpos]
      exact lt_of_lt_of_le (hidx_lt i hi) hcard
    have hmaps : ∀ i ∈ s.filter (fun i => f i = j),
        idx i ∈ Finset.Ico ((j : ℕ) * n) ((j : ℕ) * n + n) := by
      intro i hi
      obtain ⟨his, hfi⟩ := mem_filter.mp hi
      have hq : idx i / n = (j : ℕ) := by
        have h1 := congrArg Fin.val hfi
        simp only [f] at h1
        have := hdiv i his
        omega
      rw [Finset.mem_Ico, ← hq]
      exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hnpos⟩
    calc (s.filter (fun i => f i = j)).card
        ≤ (Finset.Ico ((j : ℕ) * n) ((j : ℕ) * n + n)).card :=
          card_le_card_of_injOn idx hmaps (hidx_inj.mono (coe_subset.mpr (filter_subset _ _)))
      _ = n := by simp

/-- **Binary fission.** A group of size at most twice the threshold can split into two
sustainable groups; in particular a group one member past the threshold can. -/
theorem binary_fission_of_just_over {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (s : Finset ι)
    (hs : s.card ≤ 2 * maxGroupSize T τ) :
    ∃ f : ι → Fin 2, ∀ j, Sustainable T τ (s.filter (fun i => f i = j)) :=
  (fission_iff hT hτ s (by norm_num)).mpr hs

/-- **Fusion.** Two disjoint groups can merge into one sustainable group iff their sizes sum
to at most `⌊T/τ⌋ + 1`. -/
theorem fusion_iff {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) {a b : Finset ι} (hab : Disjoint a b) :
    Sustainable T τ (a ∪ b) ↔ a.card + b.card ≤ maxGroupSize T τ := by
  rw [sustainable_iff_card_le hT hτ, card_union_of_disjoint hab]

/-- **Uniform cost across layers.** With every relationship costing `τ`, the time an
individual needs over nested layers of sizes `n 0 ≤ … ≤ n k` telescopes to
`(n k - n 0) · τ`: nesting alone does not reduce it. -/
theorem layered_time_uniform (n : ℕ → ℝ) (τ : ℝ) (k : ℕ) :
    ∑ l ∈ range k, (n (l + 1) - n l) * τ = (n k - n 0) * τ := by
  rw [← sum_mul, sum_range_sub]

/-- **Cheaper outer relationships.** If the relationships first added at layer `l + 1` cost
`τ l ≤ τ₀` each and the layer sizes are non-decreasing, the time needed is at most the
uniform-cost time `(n k - n 0) · τ₀`. -/
theorem layered_time_le (n : ℕ → ℝ) (hmono : ∀ l, n l ≤ n (l + 1)) (τ : ℕ → ℝ) {τ₀ : ℝ}
    (hτ : ∀ l, τ l ≤ τ₀) (k : ℕ) :
    ∑ l ∈ range k, (n (l + 1) - n l) * τ l ≤ (n k - n 0) * τ₀ := by
  rw [← layered_time_uniform n τ₀ k]
  exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (sub_nonneg.mpr (hmono l))

/-- **Layers no cheaper than `τ₀`.** If every layer's relationships cost at least `τ₀` and the
layer sizes are non-decreasing, the time needed is at least `(n k - n 0) · τ₀`. -/
theorem layered_time_ge (n : ℕ → ℝ) (hmono : ∀ l, n l ≤ n (l + 1)) (τ : ℕ → ℝ) {τ₀ : ℝ}
    (hτ : ∀ l, τ₀ ≤ τ l) (k : ℕ) :
    (n k - n 0) * τ₀ ≤ ∑ l ∈ range k, (n (l + 1) - n l) * τ l := by
  rw [← layered_time_uniform n τ₀ k]
  exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hτ l) (sub_nonneg.mpr (hmono l))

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
