/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# The prey-choice (diet-breadth) model

MacArthur & Pianka (1966, *On optimal use of a patchy environment*, American Naturalist 100,
603–609 [verify]); Charnov (1976, American Naturalist 110, 141–151 [verify]; title omitted);
Stephens & Krebs (1986, *Foraging Theory*, Princeton, ch. 2 [verify]). Applied to human
foragers by Hawkes, Hill & O'Connell (1982, *Why hunters gather: optimal foraging and the Aché
of eastern Paraguay*, American Ethnologist 9, 379–398 [verify]).

## Model (DEFINITION)

A forager searches and meets resource types `i` at rates `λ i > 0` per unit of search time.
Taking a type-`i` item yields energy `e i` and costs handling time `h i > 0`. Its
profitability is `e i / h i`. A forager taking the types in a set `S` (or each type `i` with
probability `p i ∈ [0, 1]` when met) has long-run return rate (Holling's disc equation)

  `R = (∑ p i λ i e i) / (1 + ∑ p i λ i h i)`.

## Main results

* `include_iff` (BRIDGE): adding type `k` to a diet `S` raises the return rate iff the
  profitability of `k` exceeds the return rate of `S`.
* `include_indep_encounter` (PROVED): whether `k` raises the rate does not depend on its own
  encounter rate `λ k` (any positive value gives the same answer).
* `optimal_diet_ranked` (BRIDGE): in an optimal diet, every included type is at least as
  profitable as every excluded type. So optimal diets are top sets in the profitability
  ranking. `optimal_diet_threshold` (BRIDGE): at an optimal diet `S`, included
  types have profitability at least `R(S)` and excluded types at most `R(S)`.
  `exists_optimal_diet` (PROVED): with finitely many types an optimal diet exists.
* `zero_one_rule` (BRIDGE): at a rate-maximising partial-preference vector, each type is
  taken always (`p = 1`) or never (`p = 0`), except a type whose profitability exactly equals
  the optimal rate. Existence of a maximising partial-preference vector is not formalised
  here.
-/

namespace Anthro.Foraging.PreyChoice

open Finset

noncomputable section

variable {ι : Type*} [DecidableEq ι]

/-- DEFINITION. Energy gained per unit search time from diet `S`. -/
def gain (lam e : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, lam i * e i

/-- DEFINITION. Total time per unit search time with diet `S`: `1 + ∑ λ h`. -/
def time (lam h : ι → ℝ) (S : Finset ι) : ℝ := 1 + ∑ i ∈ S, lam i * h i

/-- DEFINITION. Long-run return rate of diet `S` (Holling's disc equation). -/
def rate (lam e h : ι → ℝ) (S : Finset ι) : ℝ := gain lam e S / time lam h S

omit [DecidableEq ι] in
lemma time_pos {lam h : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hh : ∀ i, 0 < h i) (S : Finset ι) :
    0 < time lam h S := by
  unfold time
  have : 0 ≤ ∑ i ∈ S, lam i * h i := sum_nonneg fun i _ => (mul_pos (hlam i) (hh i)).le
  linarith

/-- BRIDGE (Charnov 1976; Stephens & Krebs 1986). Adding type `k ∉ S` raises the rate iff
`k`'s profitability exceeds the rate of `S`. -/
theorem include_iff {lam e h : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hh : ∀ i, 0 < h i)
    {S : Finset ι} {k : ι} (hk : k ∉ S) :
    rate lam e h S < rate lam e h (insert k S) ↔ rate lam e h S < e k / h k := by
  have hB := time_pos hlam hh S
  have hB' := time_pos hlam hh (insert k S)
  unfold rate at *
  have hg : gain lam e (insert k S) = gain lam e S + lam k * e k := by
    unfold gain; rw [sum_insert hk]; ring
  have ht : time lam h (insert k S) = time lam h S + lam k * h k := by
    unfold time; rw [sum_insert hk]; ring
  rw [ht] at hB'
  rw [hg, ht]
  rw [div_lt_div_iff₀ hB hB', div_lt_div_iff₀ hB (hh k)]
  have hl := hlam k
  constructor
  · intro H; nlinarith
  · intro H; nlinarith

/-- PROVED. Weak form: adding `k ∉ S` does not lower the rate iff `k`'s profitability is at
least the rate of `S`. -/
theorem include_le_iff {lam e h : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hh : ∀ i, 0 < h i)
    {S : Finset ι} {k : ι} (hk : k ∉ S) :
    rate lam e h S ≤ rate lam e h (insert k S) ↔ rate lam e h S ≤ e k / h k := by
  have hB := time_pos hlam hh S
  have hB' := time_pos hlam hh (insert k S)
  unfold rate at *
  have hg : gain lam e (insert k S) = gain lam e S + lam k * e k := by
    unfold gain; rw [sum_insert hk]; ring
  have ht : time lam h (insert k S) = time lam h S + lam k * h k := by
    unfold time; rw [sum_insert hk]; ring
  rw [ht] at hB'
  rw [hg, ht]
  rw [div_le_div_iff₀ hB hB', div_le_div_iff₀ hB (hh k)]
  have hl := hlam k
  constructor
  · intro H; nlinarith
  · intro H; nlinarith

/-- The rate of `insert k S` lies at or below `k`'s profitability whenever the rate of `S`
does (mediant property). -/
lemma rate_insert_le_of {lam e h : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hh : ∀ i, 0 < h i)
    {S : Finset ι} {k : ι} (hk : k ∉ S) (hS : rate lam e h S ≤ e k / h k) :
    rate lam e h (insert k S) ≤ e k / h k := by
  have hB := time_pos hlam hh S
  have hB' := time_pos hlam hh (insert k S)
  unfold rate at *
  have hg : gain lam e (insert k S) = gain lam e S + lam k * e k := by
    unfold gain; rw [sum_insert hk]; ring
  have ht : time lam h (insert k S) = time lam h S + lam k * h k := by
    unfold time; rw [sum_insert hk]; ring
  rw [ht] at hB'
  rw [hg, ht]
  rw [div_le_div_iff₀ hB (hh k)] at hS
  rw [div_le_div_iff₀ hB' (hh k)]
  nlinarith [hlam k]

/-- PROVED. The inclusion decision for `k` does not depend on `k`'s own encounter rate:
for encounter-rate vectors agreeing off `k`, both positive, the answer is the same. -/
theorem include_indep_encounter {lam lam' e h : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    (hlam' : ∀ i, 0 < lam' i) (hh : ∀ i, 0 < h i) {S : Finset ι} {k : ι} (hk : k ∉ S)
    (hagree : ∀ i, i ≠ k → lam i = lam' i) :
    rate lam e h S < rate lam e h (insert k S) ↔ rate lam' e h S < rate lam' e h (insert k S) := by
  rw [include_iff hlam hh hk, include_iff hlam' hh hk]
  have hS : rate lam e h S = rate lam' e h S := by
    have h1 : ∀ i ∈ S, lam i = lam' i := fun i hi => hagree i (fun h => hk (h ▸ hi))
    have hg : gain lam e S = gain lam' e S :=
      sum_congr rfl fun i hi => (by rw [h1 i hi] : lam i * e i = lam' i * e i)
    have ht : time lam h S = time lam' h S := by
      unfold time
      rw [sum_congr rfl fun i hi => (by rw [h1 i hi] : lam i * h i = lam' i * h i)]
    unfold rate
    rw [hg, ht]
  rw [hS]

/-- BRIDGE (Stephens & Krebs 1986). In a diet `S` that maximises the rate over all finite
diets, every included type is at least as profitable as every excluded type. -/
theorem optimal_diet_ranked {lam e h : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hh : ∀ i, 0 < h i)
    {S : Finset ι} (hopt : ∀ T : Finset ι, rate lam e h T ≤ rate lam e h S)
    {i j : ι} (hi : i ∉ S) (hj : j ∈ S) : e i / h i ≤ e j / h j := by
  have h1 : e i / h i ≤ rate lam e h S := by
    by_contra hc
    push Not at hc
    have := (include_iff hlam hh hi).mpr hc
    linarith [hopt (insert i S)]
  have hj' : j ∉ S.erase j := notMem_erase j S
  have hins : insert j (S.erase j) = S := insert_erase hj
  have h2 : rate lam e h (S.erase j) ≤ e j / h j := by
    have := (include_le_iff hlam hh hj').mp (by rw [hins]; exact hopt _)
    exact this
  have h3 := rate_insert_le_of hlam hh hj' h2
  rw [hins] at h3
  linarith

/-- BRIDGE (Charnov 1976; Stephens & Krebs 1986). Two-sided threshold at an optimal diet `S`:
every included type has profitability at least `R(S)`, every excluded type at most `R(S)`. -/
theorem optimal_diet_threshold {lam e h : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hh : ∀ i, 0 < h i)
    {S : Finset ι} (hopt : ∀ T : Finset ι, rate lam e h T ≤ rate lam e h S) :
    (∀ j ∈ S, rate lam e h S ≤ e j / h j) ∧ (∀ i ∉ S, e i / h i ≤ rate lam e h S) := by
  refine ⟨fun j hj => ?_, fun i hi => ?_⟩
  · have hj' : j ∉ S.erase j := notMem_erase j S
    have hins : insert j (S.erase j) = S := insert_erase hj
    have h2 : rate lam e h (S.erase j) ≤ e j / h j :=
      (include_le_iff hlam hh hj').mp (by rw [hins]; exact hopt _)
    have h3 := rate_insert_le_of hlam hh hj' h2
    rw [hins] at h3
    exact h3
  · by_contra hc
    push Not at hc
    have := (include_iff hlam hh hi).mpr hc
    linarith [hopt (insert i S)]

omit [DecidableEq ι] in
/-- PROVED. With finitely many resource types an optimal diet exists, so the hypotheses of
`optimal_diet_ranked` and `optimal_diet_threshold` are satisfiable. -/
theorem exists_optimal_diet [Fintype ι] (lam e h : ι → ℝ) :
    ∃ S : Finset ι, ∀ T : Finset ι, rate lam e h T ≤ rate lam e h S := by
  obtain ⟨S, -, hS⟩ := (Finset.univ : Finset (Finset ι)).exists_max_image (rate lam e h)
    ⟨∅, mem_univ _⟩
  exact ⟨S, fun T => hS T (mem_univ T)⟩

/-! ## Partial preferences and the zero-one rule -/

variable [Fintype ι]

/-- DEFINITION. Return rate when type `i` is taken with probability `p i` on encounter. -/
def rateP (lam e h p : ι → ℝ) : ℝ :=
  (∑ i, p i * lam i * e i) / (1 + ∑ i, p i * lam i * h i)

lemma sum_update (p c : ι → ℝ) (k : ι) (t : ℝ) :
    ∑ i, Function.update p k t i * c i = ∑ i, p i * c i + (t - p k) * c k := by
  have : ∀ i, Function.update p k t i * c i =
      p i * c i + (if i = k then (t - p k) * c k else 0) := by
    intro i
    by_cases hik : i = k
    · subst hik; simp; ring
    · simp [hik]
  simp_rw [this]
  rw [sum_add_distrib, sum_ite_eq' univ k]
  simp

/-- BRIDGE (zero-one rule; Stephens & Krebs 1986). If `p ∈ [0,1]^ι` maximises the rate over
all partial-preference vectors in `[0,1]^ι`, then for each type `k`: `p k = 0`, or
`p k = 1`, or `k`'s profitability equals the optimal rate (`e k = h k · R`). -/
theorem zero_one_rule {lam e h : ι → ℝ} (hlam : ∀ i, 0 < lam i) (hh : ∀ i, 0 < h i)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hopt : ∀ q : ι → ℝ, (∀ i, 0 ≤ q i ∧ q i ≤ 1) → rateP lam e h q ≤ rateP lam e h p)
    (k : ι) : p k = 0 ∨ p k = 1 ∨ e k = h k * rateP lam e h p := by
  by_contra hc
  push Not at hc
  obtain ⟨hk0, hk1, hke⟩ := hc
  have hpk0 : 0 < p k := lt_of_le_of_ne (hp k).1 (Ne.symm hk0)
  have hpk1 : p k < 1 := lt_of_le_of_ne (hp k).2 hk1
  set N := ∑ i, p i * lam i * e i with hN
  set D := 1 + ∑ i, p i * lam i * h i with hD
  have hDpos : ∀ q : ι → ℝ, (∀ i, 0 ≤ q i) → 0 < 1 + ∑ i, q i * lam i * h i := fun q hq => by
    have : 0 ≤ ∑ i, q i * lam i * h i :=
      sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hq i) (hlam i).le) (hh i).le
    linarith
  have hD0 : 0 < D := hDpos p fun i => (hp i).1
  -- the rate along coordinate `k`
  have hupd : ∀ t, rateP lam e h (Function.update p k t) =
      (N + (t - p k) * (lam k * e k)) / (D + (t - p k) * (lam k * h k)) := by
    intro t
    unfold rateP
    have e1 := sum_update p (fun i => lam i * e i) k t
    have e2 := sum_update p (fun i => lam i * h i) k t
    simp only [mul_assoc] at e1 e2 ⊢
    rw [e1, e2, hN, hD]
    simp only [mul_assoc]
    ring
  have hR : rateP lam e h p = N / D := rfl
  rw [hR] at hke
  have hsign : e k * D - h k * N ≠ 0 := by
    intro h0; apply hke; field_simp; linarith
  have hupd_ok : ∀ t, 0 ≤ t → t ≤ 1 → ∀ i, 0 ≤ Function.update p k t i ∧
      Function.update p k t i ≤ 1 := by
    intro t ht0 ht1 i
    by_cases hik : i = k
    · subst hik; simp [ht0, ht1]
    · simp [hik, hp i]
  have hDt : ∀ t, 0 ≤ t → t ≤ 1 → 0 < D + (t - p k) * (lam k * h k) := by
    intro t ht0 ht1
    have := hDpos (Function.update p k t) fun i => (hupd_ok t ht0 ht1 i).1
    have e2 := sum_update p (fun i => lam i * h i) k t
    simp only [mul_assoc] at e2 this
    rw [e2] at this
    simp only [hD, mul_assoc] at *
    linarith
  rcases lt_or_gt_of_ne hsign with hneg | hpos
  · -- moving `p k` down to `0` raises the rate
    have hopt0 := hopt _ (hupd_ok 0 le_rfl zero_le_one)
    rw [hupd, hR, div_le_div_iff₀ (hDt 0 le_rfl zero_le_one) hD0] at hopt0
    nlinarith [mul_pos (mul_pos hpk0 (hlam k)) (show 0 < -(e k * D - h k * N) by linarith)]
  · have hopt1 := hopt _ (hupd_ok 1 zero_le_one le_rfl)
    rw [hupd, hR, div_le_div_iff₀ (hDt 1 zero_le_one le_rfl) hD0] at hopt1
    nlinarith [mul_pos (mul_pos (show 0 < 1 - p k by linarith) (hlam k)) hpos]

end

end Anthro.Foraging.PreyChoice
