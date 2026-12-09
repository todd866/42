/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.ArgmaxUniform
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option linter.unusedSectionVars false

/-!
# Random two-player games from i.i.d. payoffs: independent uniform best replies, one equilibrium

An `m × n` two-player game with every one of its `2 m n` payoff entries drawn i.i.d. from a law
`ν` on `ℝ` that gives every single point probability `0`. The payoffs are stored column-first
for the row player (`ω.1 j i` is the row player's payoff at row `i`, column `j`) and row-first
for the column player (`ω.2 i j` is the column player's payoff at row `i`, column `j`). This
is only a relabelling of the `2 m n` entries; the law (`law ν`) is the product of `ν` over all
of them.

* `draw_prob`: for every assignment `r` of a best reply to each column and `c` of a best reply
  to each row, the probability that the strict best replies are exactly `(r, c)` is
  `m⁻ⁿ · n⁻ᵐ`: the draw of best-reply functions is uniform over all `mⁿ nᵐ` draws.
* `draw_indep`: that probability is the product of the per-profile marginals: best replies at
  different profiles of the opponent, and of different players, are independent.
* `ne_prob`: each profile is a pure Nash equilibrium (weak inequalities, the usual definition)
  with probability exactly `1/(m n)`; ties, which would make the weak and strict notions
  differ, have probability `0`.
* `expected_numPureNE`: the expected number of pure Nash equilibria is exactly `1`.

This derives, from the payoffs, the uniform independent best-reply model that `RandomGames`
and `NoEquilibrium` take as given. Only two players are treated here; the `n`-player version
(`RandomGames.expected_one`) still rests on the model.

## References
* M. Dresher, *Probability of a pure equilibrium point in n-person games*, J. Comb. Theory 8
  (1970), 134–145. [verify]
* K. Goldberg, A. J. Goldman & M. Newman, *The probability of an equilibrium point*, J. Res.
  Nat. Bur. Standards 72B (1968), 93–101. [verify]
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Unification.Signalling.GameTheory.IndependentReplies

open ArgmaxUniform

variable {m n : ℕ}

/-- DEFINITION. Payoffs of an `m × n` game: the row player's, column by column, and the
column player's, row by row. -/
abbrev Payoffs (m n : ℕ) := (Fin n → Fin m → ℝ) × (Fin m → Fin n → ℝ)

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- DEFINITION. All `2 m n` payoff entries i.i.d. with law `ν`. -/
noncomputable def law : Measure (Payoffs m n) :=
  (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin m => ν).prod
    (Measure.pi fun _ : Fin m => Measure.pi fun _ : Fin n => ν)

instance : IsProbabilityMeasure (law (m := m) (n := n) ν) := by
  unfold law; infer_instance

theorem law_fst (j : Fin n) {S : Set (Fin m → ℝ)} (hS : MeasurableSet S) :
    law ν {ω : Payoffs m n | ω.1 j ∈ S} = (Measure.pi fun _ : Fin m => ν) S := by
  have : {ω : Payoffs m n | ω.1 j ∈ S} = (Function.eval j ⁻¹' S) ×ˢ univ := by
    ext ω; simp
  rw [this, law, Measure.prod_prod, measure_univ, mul_one,
    ← Measure.map_apply (measurable_pi_apply j) hS, (measurePreserving_eval _ j).map_eq]

theorem law_snd (i : Fin m) {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    law ν {ω : Payoffs m n | ω.2 i ∈ S} = (Measure.pi fun _ : Fin n => ν) S := by
  have : {ω : Payoffs m n | ω.2 i ∈ S} = univ ×ˢ (Function.eval i ⁻¹' S) := by
    ext ω; simp
  rw [this, law, Measure.prod_prod, measure_univ, one_mul,
    ← Measure.map_apply (measurable_pi_apply i) hS, (measurePreserving_eval _ i).map_eq]

theorem measurableSet_ties {k : ℕ} : MeasurableSet (Ties : Set (Fin k → ℝ)) := by
  have : (Ties : Set (Fin k → ℝ)) = ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {x | x i = x j} := by
    ext x; simp [Ties]
  rw [this]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)

/-! ### The joint law of the best replies -/

/-- DEFINITION. The row player's strict best reply to column `j` is `r j`, for every `j`. -/
def RowBR (r : Fin n → Fin m) : Set (Payoffs m n) := {ω | ∀ j, ω.1 j ∈ Wins (r j)}

/-- DEFINITION. The column player's strict best reply to row `i` is `c i`, for every `i`. -/
def ColBR (c : Fin m → Fin n) : Set (Payoffs m n) := {ω | ∀ i, ω.2 i ∈ Wins (c i)}

variable [NullSingletonClass ν]

/-- BRIDGE. Each strict best reply, at each profile, is uniform. -/
theorem rowBR_marginal (hm : 0 < m) (j : Fin n) (i : Fin m) :
    law ν {ω : Payoffs m n | ω.1 j ∈ Wins i} = (m : ℝ≥0∞)⁻¹ := by
  rw [law_fst ν j (measurableSet_wins i), iid_argmax_uniform ν hm i]

/-- BRIDGE. The same for the column player. -/
theorem colBR_marginal (hn : 0 < n) (i : Fin m) (j : Fin n) :
    law ν {ω : Payoffs m n | ω.2 i ∈ Wins j} = (n : ℝ≥0∞)⁻¹ := by
  rw [law_snd ν i (measurableSet_wins j), iid_argmax_uniform ν hn j]

/-- BRIDGE. The draw of strict best-reply functions is uniform over all `mⁿ nᵐ` draws. -/
theorem draw_prob (hm : 0 < m) (hn : 0 < n) (r : Fin n → Fin m) (c : Fin m → Fin n) :
    law ν (RowBR r ∩ ColBR c) = ((m : ℝ≥0∞)⁻¹) ^ n * ((n : ℝ≥0∞)⁻¹) ^ m := by
  have : RowBR r ∩ ColBR c =
      (univ.pi fun j => Wins (r j)) ×ˢ (univ.pi fun i => Wins (c i)) := by
    ext ω; simp [RowBR, ColBR]
  rw [this, law, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  simp only [iid_argmax_uniform ν hm, iid_argmax_uniform ν hn, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- BRIDGE. Independence: the joint probability of a best-reply draw is the product of the
marginal probabilities, over every profile of the opponent and both players. -/
theorem draw_indep (hm : 0 < m) (hn : 0 < n) (r : Fin n → Fin m) (c : Fin m → Fin n) :
    law ν (RowBR r ∩ ColBR c) =
      (∏ j, law ν {ω : Payoffs m n | ω.1 j ∈ Wins (r j)}) *
        ∏ i, law ν {ω : Payoffs m n | ω.2 i ∈ Wins (c i)} := by
  rw [draw_prob ν hm hn]
  simp only [rowBR_marginal ν hm, colBR_marginal ν hn, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ### Pure equilibria -/

/-- DEFINITION. `(i, j)` is a pure Nash equilibrium (weak inequalities). -/
def IsPureNE (ω : Payoffs m n) (i : Fin m) (j : Fin n) : Prop :=
  (∀ k, ω.1 j k ≤ ω.1 j i) ∧ ∀ l, ω.2 i l ≤ ω.2 i j

/-- DEFINITION. The set of payoffs at which `(i, j)` is a pure Nash equilibrium. -/
def NESet (i : Fin m) (j : Fin n) : Set (Payoffs m n) := {ω | IsPureNE ω i j}

open Classical in
/-- DEFINITION. The number of pure Nash equilibria. -/
noncomputable def numPureNE (ω : Payoffs m n) : ℕ :=
  (Finset.univ.filter fun ij : Fin m × Fin n => IsPureNE ω ij.1 ij.2).card

theorem measurableSet_NESet (i : Fin m) (j : Fin n) : MeasurableSet (NESet (m := m) i j) := by
  have : NESet (m := m) i j =
      (⋂ k, {ω : Payoffs m n | ω.1 j k ≤ ω.1 j i}) ∩ ⋂ l, {ω : Payoffs m n | ω.2 i l ≤ ω.2 i j} := by
    ext ω; simp [NESet, IsPureNE]
  rw [this]
  have h1 : ∀ k, Measurable fun ω : Payoffs m n => ω.1 j k := fun k =>
    (measurable_pi_apply k).comp ((measurable_pi_apply j).comp measurable_fst)
  have h2 : ∀ l, Measurable fun ω : Payoffs m n => ω.2 i l := fun l =>
    (measurable_pi_apply l).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (MeasurableSet.iInter fun k => measurableSet_le (h1 k) (h1 i)).inter
    (MeasurableSet.iInter fun l => measurableSet_le (h2 l) (h2 j))

/-- BRIDGE. Each profile is a pure Nash equilibrium with probability exactly `1/(m n)`. -/
theorem ne_prob (hm : 0 < m) (hn : 0 < n) (i : Fin m) (j : Fin n) :
    law ν (NESet i j) = (m : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ := by
  set S : Set (Payoffs m n) := {ω | ω.1 j ∈ Wins i} ∩ {ω | ω.2 i ∈ Wins j}
  set T : Set (Payoffs m n) := {ω | ω.1 j ∈ Ties} ∪ {ω | ω.2 i ∈ Ties}
  have hS : law ν S = (m : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹ := by
    have : S = (Function.eval j ⁻¹' Wins i) ×ˢ (Function.eval i ⁻¹' Wins j) := by
      ext ω; simp [S]
    rw [this, law, Measure.prod_prod,
      ← Measure.map_apply (measurable_pi_apply j) (measurableSet_wins i),
      (measurePreserving_eval _ j).map_eq,
      ← Measure.map_apply (measurable_pi_apply i) (measurableSet_wins j),
      (measurePreserving_eval _ i).map_eq, iid_argmax_uniform ν hm, iid_argmax_uniform ν hn]
  have hT : law ν T = 0 := by
    refine measure_union_null ?_ ?_
    · rw [law_fst ν j measurableSet_ties, pi_no_ties]
    · rw [law_snd ν i measurableSet_ties, pi_no_ties]
  have hsub : S ⊆ NESet i j := by
    rintro ω ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun l => ?_⟩
    · by_cases hk : k = i
      · rw [hk]
      · exact (h1 k hk).le
    · by_cases hl : l = j
      · rw [hl]
      · exact (h2 l hl).le
  have hsup : NESet i j ⊆ S ∪ T := by
    rintro ω ⟨h1, h2⟩
    by_cases hw1 : ω.1 j ∈ Wins i
    · by_cases hw2 : ω.2 i ∈ Wins j
      · exact Or.inl ⟨hw1, hw2⟩
      · right; right
        simp only [Wins, Set.mem_ofPred_eq, not_forall] at hw2
        obtain ⟨l, hl, hlt⟩ := hw2
        exact ⟨l, j, hl, le_antisymm (h2 l) (not_lt.mp hlt)⟩
    · right; left
      simp only [Wins, Set.mem_ofPred_eq, not_forall] at hw1
      obtain ⟨k, hk, hlt⟩ := hw1
      exact ⟨k, i, hk, le_antisymm (h1 k) (not_lt.mp hlt)⟩
  refine le_antisymm ?_ ?_
  · calc law ν (NESet i j) ≤ law ν (S ∪ T) := measure_mono hsup
      _ ≤ law ν S + law ν T := measure_union_le _ _
      _ = _ := by rw [hT, add_zero, hS]
  · rw [← hS]; exact measure_mono hsub

/-- BRIDGE. With i.i.d. payoffs from a law giving every point probability `0`, the expected
number of pure Nash equilibria of an `m × n` game is exactly `1`. -/
theorem expected_numPureNE (hm : 0 < m) (hn : 0 < n) :
    ∫⁻ ω, (numPureNE ω : ℝ≥0∞) ∂(law (m := m) (n := n) ν) = 1 := by
  classical
  have hcount : ∀ ω : Payoffs m n, (numPureNE ω : ℝ≥0∞) =
      ∑ ij : Fin m × Fin n, (NESet ij.1 ij.2).indicator 1 ω := by
    intro ω
    unfold numPureNE
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun ij _ => ?_
    by_cases h : IsPureNE ω ij.1 ij.2
    · have h' : ω ∈ NESet ij.1 ij.2 := h
      simp [h, Set.indicator_of_mem h']
    · have h' : ω ∉ NESet ij.1 ij.2 := h
      simp [h, Set.indicator_of_notMem h']
  simp_rw [hcount]
  rw [lintegral_finsetSum _ fun ij _ =>
    measurable_one.indicator (measurableSet_NESet ij.1 ij.2)]
  simp only [lintegral_indicator_one (measurableSet_NESet _ _), ne_prob ν hm hn,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast hm.ne'
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  calc (m : ℝ≥0∞) * n * ((m : ℝ≥0∞)⁻¹ * (n : ℝ≥0∞)⁻¹)
      = ((m : ℝ≥0∞) * (m : ℝ≥0∞)⁻¹) * ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) := by ring
    _ = 1 := by
      rw [ENNReal.mul_inv_cancel hm0 (ENNReal.natCast_ne_top m),
        ENNReal.mul_inv_cancel hn0 (ENNReal.natCast_ne_top n), one_mul]

end Unification.Signalling.GameTheory.IndependentReplies

#print axioms Unification.Signalling.GameTheory.IndependentReplies.draw_prob
#print axioms Unification.Signalling.GameTheory.IndependentReplies.draw_indep
#print axioms Unification.Signalling.GameTheory.IndependentReplies.ne_prob
#print axioms Unification.Signalling.GameTheory.IndependentReplies.expected_numPureNE
