/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# The weighted median as the focal outcome of pairwise challenges

B. Bueno de Mesquita (2011), "A new model for predicting policy choices", *Conflict Management and
Peace Science* 28(1):65–87, doi 10.1177/0738894210388127; B. Bueno de Mesquita (1984),
"Forecasting policy decisions: an expected utility approach", *PS* 17(2):226–236,
doi 10.2307/418786. D. Black (1948), "On the rationale of group decision-making", *Journal of
Political Economy* 56(1):23–34, doi 10.1086/256633.

Bueno de Mesquita's forecasting model places actors (persons, or groups of persons acting
together) on a policy line, each with a capability `c ≥ 0` and a salience `s ≥ 0`, and starts from
the median position weighted by `c·s`. The full model then runs rounds of expected-utility
challenges with risk attitudes and perceptions; none of that is modelled here.

## Pairwise-challenge model

Actor `i` sits at `x i` with weight `w i ≥ 0` (here `w i = c i · s i`). In a contest between
positions `y` and `z`, the actors strictly closer to `y` back `y` with their full weight
(`support x w y z`); equidistant actors abstain. `y` **beats** `z` iff `y` has more support.

## Results

* `median_unbeaten`: a weighted median `m` (weight strictly left of `m` at most half, weight
  strictly right at most half) is beaten by no position: a weak Condorcet winner.
* `exists_weightedMedian`: with at least one actor, some actor's position is a weighted median,
  so the theorem above is not vacuous.
* `forecast_focal`: with weights `c·s`, some actor's position is unbeaten in every pairwise
  challenge.

Status: PROVED-WEAKER against Black (1948). Black's theorem covers every single-peaked preference
profile; this file covers only symmetric distance preferences on a line (with weights). It is a
model of the starting point of Bueno de Mesquita's forecasting model, not of the model itself.
-/

namespace Unification.Anthro.Selectorate.Forecast

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι] (x w : ι → ℝ)

/-- Total weight. -/
def total : ℝ := ∑ i, w i

/-- Weight of actors at positions `≤ a`. -/
def weightLE (a : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => x i ≤ a), w i

/-- Weight of actors strictly left of `a`. -/
def weightLT (a : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => x i < a), w i

/-- Weight of actors strictly right of `a`. -/
def weightGT (a : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => a < x i), w i

/-- `m` is a weighted median: at most half the weight lies strictly on either side. -/
def IsWeightedMedian (m : ℝ) : Prop :=
  weightLT x w m ≤ total w / 2 ∧ weightGT x w m ≤ total w / 2

/-- Support for `y` against `z`: total weight of actors strictly closer to `y`. -/
def support (y z : ℝ) : ℝ := ∑ i ∈ univ.filter (fun i => |x i - y| < |x i - z|), w i

/-- `y` beats `z` in a pairwise challenge. -/
def Beats (y z : ℝ) : Prop := support x w z y < support x w y z

variable {x w}

theorem weightLE_add_weightGT (a : ℝ) : weightLE x w a + weightGT x w a = total w := by
  unfold weightLE weightGT total
  rw [← sum_filter_add_sum_filter_not univ (fun i => a < x i), add_comm]
  congr 2
  ext i; simp

theorem weightGE_add_weightLT (a : ℝ) :
    (∑ i ∈ univ.filter (fun i => a ≤ x i), w i) + weightLT x w a = total w := by
  unfold weightLT total
  rw [← sum_filter_add_sum_filter_not univ (fun i => x i < a), add_comm]
  congr 2
  ext i; simp

/-- **The weighted median is unbeaten.** With nonnegative weights, no position `z` beats a
weighted median `m` in a pairwise challenge. -/
theorem median_unbeaten (hw : ∀ i, 0 ≤ w i) {m : ℝ} (hm : IsWeightedMedian x w m) (z : ℝ) :
    ¬ Beats x w z m := by
  unfold Beats
  push Not
  rcases lt_trichotomy m z with h | h | h
  · -- `z` to the right: its backers lie right of `m`; everyone at or left of `m` backs `m`.
    have h1 : support x w z m ≤ weightGT x w m := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_contra hc; push Not at hc
      rw [abs_of_nonpos (by linarith : x i - m ≤ 0),
        abs_of_nonpos (by linarith : x i - z ≤ 0)] at hi
      linarith
    have h2 : weightLE x w m ≤ support x w m z := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rw [abs_of_nonpos (by linarith : x i - m ≤ 0),
        abs_of_nonpos (by linarith : x i - z ≤ 0)]
      linarith
    have := weightLE_add_weightGT (x := x) (w := w) m
    linarith [hm.2]
  · subst h; exact le_rfl
  · -- `z` to the left: symmetric.
    have h1 : support x w z m ≤ weightLT x w m := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      by_contra hc; push Not at hc
      rw [abs_of_nonneg (by linarith : 0 ≤ x i - m),
        abs_of_nonneg (by linarith : 0 ≤ x i - z)] at hi
      linarith
    have h2 : (∑ i ∈ univ.filter (fun i => m ≤ x i), w i) ≤ support x w m z := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hw i)
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rw [abs_of_nonneg (by linarith : 0 ≤ x i - m),
        abs_of_nonneg (by linarith : 0 ≤ x i - z)]
      linarith
    have := weightGE_add_weightLT (x := x) (w := w) m
    linarith [hm.1]

/-- **A weighted median exists at an actor's position** (nonnegative weights, at least one
actor). -/
theorem exists_weightedMedian [Nonempty ι] (hw : ∀ i, 0 ≤ w i) :
    ∃ j, IsWeightedMedian x w (x j) := by
  classical
  have hT : 0 ≤ total w := sum_nonneg fun i _ => hw i
  set C := univ.filter (fun j => total w / 2 ≤ weightLE x w (x j)) with hC
  -- the rightmost actor is in `C`
  obtain ⟨jmax, -, hjmax⟩ := exists_max_image univ x univ_nonempty
  have hCne : C.Nonempty := by
    refine ⟨jmax, ?_⟩
    simp only [hC, mem_filter, mem_univ, true_and]
    have : weightLE x w (x jmax) = total w := by
      unfold weightLE total
      congr 1
      ext i; simpa using hjmax i (mem_univ _)
    rw [this]; linarith
  obtain ⟨j0, hj0C, hj0⟩ := exists_min_image C x hCne
  have hj0C' : total w / 2 ≤ weightLE x w (x j0) := by
    simpa [hC] using hj0C
  refine ⟨j0, ?_, ?_⟩
  · -- weight strictly left of `x j0`
    set L := univ.filter (fun i => x i < x j0) with hL
    rcases L.eq_empty_or_nonempty with hLe | hLne
    · unfold weightLT; rw [← hL, hLe, sum_empty]; linarith
    · obtain ⟨j1, hj1L, hj1⟩ := exists_max_image L x hLne
      have hj1lt : x j1 < x j0 := by simpa [hL] using hj1L
      have heq : weightLT x w (x j0) = weightLE x w (x j1) := by
        unfold weightLT weightLE
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h; exact hj1 i (by simpa [hL] using h)
        · intro h; linarith
      rw [heq]
      by_contra hc
      push Not at hc
      have : j1 ∈ C := by simp only [hC, mem_filter, mem_univ, true_and]; exact hc.le
      have := hj0 j1 this
      linarith
  · have := weightLE_add_weightGT (x := x) (w := w) (x j0)
    linarith

/-- **Focal outcome of the forecasting model's starting point.** With capabilities `c i ≥ 0` and
saliences `s i ≥ 0` and at least one actor, some actor's position is a weighted median for weights
`c i · s i`, and no position beats it in a pairwise challenge. -/
theorem forecast_focal [Nonempty ι] (c s : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (hs : ∀ i, 0 ≤ s i) :
    ∃ j, IsWeightedMedian x (fun i => c i * s i) (x j) ∧
      ∀ z, ¬ Beats x (fun i => c i * s i) z (x j) := by
  have hw : ∀ i, 0 ≤ c i * s i := fun i => mul_nonneg (hc i) (hs i)
  obtain ⟨j, hj⟩ := exists_weightedMedian (x := x) hw
  exact ⟨j, hj, median_unbeaten hw hj⟩

end

end Unification.Anthro.Selectorate.Forecast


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
