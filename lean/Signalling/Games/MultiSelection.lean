/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.Selection
import Mathlib.Analysis.SpecificLimits.Normed

set_option linter.unusedSectionVars false

/-!
# Equilibrium selection with many actions

A symmetric `N`-action game with payoff `U i j` to an individual playing `i` against `j`. It is a
coordination game when every matched profile `(i, i)` is a strict equilibrium. Harsanyi and
Selten's risk dominance compares two equilibria through the `2 × 2` game restricted to their
actions; with many actions, the natural selection is an action that risk-dominates every other
pairwise (`RDWinner`).

* `rd_two`: for `N = 2` this is `Selection.RiskA`.
* `cycle_example`: from `N = 3` on, pairwise risk dominance can cycle. In a `3`-action
  coordination game with a strictly payoff-dominant action, no action risk-dominates both
  others, so the payoff-dominant one is not risk dominant and no risk-dominant action exists.
* `winner_prob` (the special case in which payoffs select nothing): all matched payoffs equal
  `c`, off-diagonal payoffs i.i.d. below `c` from a law with no point masses. Then pairwise risk
  dominance is a uniformly random tournament, and an action that risk-dominates every other
  exists with probability exactly `N / 2^(N−1)`, which tends to `0` (`winner_prob_tendsto`).

What is not formalised: the probability that payoff and risk dominance coincide when the
matched payoffs are random too. Simulation (seed 2, 20 000 games per point, conditioned on a
coordination game) gives, for `N = 2, 3, 5, 10, 20`: uniform `0.67, 0.39, 0.11, 0.003, 0.000`;
normal `0.67, 0.48, 0.28, 0.10, 0.02`; and for `N = 3, 5, 10, 20, 40` (5 000 games): exponential
`0.73, 0.62, 0.50, 0.41, 0.35`, while Pareto laws rise towards `1` (index `1/2`: `0.95` to
`0.999`). Whether selection by risk dominance fails as games grow depends on the tail of the
payoff law.

## References
* J. C. Harsanyi & R. Selten, *A General Theory of Equilibrium Selection in Games*, MIT Press
  (1988).
* J. W. Moon, *Topics on Tournaments*, Holt, Rinehart and Winston (1968). [verify]
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Unification.Signalling.GameTheory.MultiSelection

/-! ### Definitions -/

section Defs

variable {N : ℕ}

/-- DEFINITION. Every matched profile is a strict equilibrium of the symmetric game. -/
def IsCoord (U : Fin N → Fin N → ℝ) : Prop := ∀ i j, i ≠ j → U j i < U i i

/-- DEFINITION. `(i, i)` risk-dominates `(j, j)`: in the `2 × 2` game on `{i, j}`, its product of
deviation losses is larger (symmetric game, so the product is a square). -/
def RD (U : Fin N → Fin N → ℝ) (i j : Fin N) : Prop :=
  (U j j - U i j) * (U j j - U i j) < (U i i - U j i) * (U i i - U j i)

/-- DEFINITION. `i` strictly payoff-dominates every other matched profile. -/
def PayoffDom (U : Fin N → Fin N → ℝ) (i : Fin N) : Prop := ∀ j, j ≠ i → U j j < U i i

/-- DEFINITION. `i` risk-dominates every other action pairwise. -/
def RDWinner (U : Fin N → Fin N → ℝ) (i : Fin N) : Prop := ∀ j, j ≠ i → RD U i j

/-- PROVED. On a coordination game, risk dominance compares sums. -/
theorem rd_iff_sum {U : Fin N → Fin N → ℝ} (hU : IsCoord U) {i j : Fin N} (hij : i ≠ j) :
    RD U i j ↔ U j j + U j i < U i i + U i j := by
  have h1 := hU i j hij
  have h2 := hU j i (Ne.symm hij)
  unfold RD
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- PROVED. For two actions this is the risk dominance of `Selection`. -/
theorem rd_two (U : Fin 2 → Fin 2 → ℝ) :
    RD U 0 1 ↔ Selection.RiskA ![U 0 0, U 0 1, U 1 0, U 1 1] := by
  simp [RD, Selection.RiskA]

/-- PROVED. Two actions cannot risk-dominate each other. -/
theorem rd_asymm {U : Fin N → Fin N → ℝ} {i j : Fin N} (h : RD U i j) : ¬ RD U j i := by
  unfold RD at *; intro h'; linarith

end Defs

/-- DEFINITION. A `3`-action coordination game: matched payoffs `10, 10.1, 10.2`; off the
diagonal `U 0 1 = U 1 2 = U 2 0 = 5` and `U 1 0 = U 2 1 = U 0 2 = 1`. -/
def cycleGame : Fin 3 → Fin 3 → ℝ :=
  ![![10, 5, 1], ![1, 10.1, 5], ![5, 1, 10.2]]

/-- ILLUSTRATION. `cycleGame` is a coordination game in which action `2` is strictly payoff
dominant, yet `0` risk-dominates `1`, `1` risk-dominates `2` and `2` risk-dominates `0`: no
action risk-dominates both others. -/
theorem cycle_example :
    IsCoord cycleGame ∧ PayoffDom cycleGame 2 ∧ RD cycleGame 0 1 ∧ RD cycleGame 1 2 ∧
      RD cycleGame 2 0 ∧ ∀ i, ¬ RDWinner cycleGame i := by
  have hRD01 : RD cycleGame 0 1 := by norm_num [RD, cycleGame]
  have hRD12 : RD cycleGame 1 2 := by norm_num [RD, cycleGame]
  have hRD20 : RD cycleGame 2 0 := by norm_num [RD, cycleGame]
  refine ⟨?_, ?_, hRD01, hRD12, hRD20, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num [cycleGame]
  · intro j hj
    fin_cases j <;> first | exact absurd rfl hj | norm_num [cycleGame]
  · intro i hi
    fin_cases i
    · exact rd_asymm hRD20 (hi 2 (by decide))
    · exact rd_asymm hRD01 (hi 0 (by decide))
    · exact rd_asymm hRD12 (hi 1 (by decide))

/-! ### Equal matched payoffs: a random tournament -/

section Tournament

variable (N : ℕ)

/-- DEFINITION. Unordered pairs of actions, as `(a, b)` with `a < b`. -/
abbrev Pair := {p : Fin N × Fin N // p.1 < p.2}

/-- DEFINITION. Off-diagonal payoffs: for each pair `a < b`, the pair `(U a b, U b a)`. -/
abbrev Omega := Pair N → ℝ × ℝ

variable {N}

/-- DEFINITION. The game with matched payoffs `c` and off-diagonal payoffs from `ω`. -/
def game (c : ℝ) (ω : Omega N) (i j : Fin N) : ℝ :=
  if h : i < j then (ω ⟨(i, j), h⟩).1 else if h' : j < i then (ω ⟨(j, i), h'⟩).2 else c

theorem game_diag (c : ℝ) (ω : Omega N) (i : Fin N) : game c ω i i = c := by
  simp [game]

theorem game_lt (c : ℝ) (ω : Omega N) {i j : Fin N} (h : i < j) :
    game c ω i j = (ω ⟨(i, j), h⟩).1 ∧ game c ω j i = (ω ⟨(i, j), h⟩).2 := by
  refine ⟨by simp [game, h], ?_⟩
  simp [game, h, not_lt.mpr h.le]

/-- DEFINITION. Every off-diagonal payoff is below `c`. -/
def Below (c : ℝ) : Set (Omega N) := {ω | ∀ p, (ω p).1 < c ∧ (ω p).2 < c}

theorem game_lt_c {c : ℝ} {ω : Omega N} (hω : ω ∈ Below c) {i j : Fin N} (hij : i ≠ j) :
    game c ω i j < c := by
  rcases lt_or_gt_of_ne hij with h | h
  · rw [(game_lt c ω h).1]; exact (hω _).1
  · rw [(game_lt c ω h).2]; exact (hω _).2

/-- PROVED. Below `c`, the game is a coordination game. -/
theorem game_coord {c : ℝ} {ω : Omega N} (hω : ω ∈ Below c) : IsCoord (game c ω) := by
  intro i j hij
  rw [game_diag]; exact game_lt_c hω (Ne.symm hij)

/-- PROVED. Below `c`, `i` risk-dominates `j` iff `U j i < U i j`. -/
theorem rd_game {c : ℝ} {ω : Omega N} (hω : ω ∈ Below c) {i j : Fin N} (hij : i ≠ j) :
    RD (game c ω) i j ↔ game c ω j i < game c ω i j := by
  rw [rd_iff_sum (game_coord hω) hij, game_diag, game_diag]
  constructor <;> intro h <;> linarith

/-- DEFINITION. The box: on every pair containing `i`, `i`'s payoff is the larger. -/
def Box (i : Fin N) : Set (Omega N) :=
  univ.pi fun p : Pair N =>
    if p.1.1 = i then {q : ℝ × ℝ | q.2 < q.1} else if p.1.2 = i then {q | q.1 < q.2} else univ

theorem winner_iff_box {c : ℝ} {ω : Omega N} (hω : ω ∈ Below c) (i : Fin N) :
    RDWinner (game c ω) i ↔ ω ∈ Box i := by
  constructor
  · intro h p _
    obtain ⟨⟨a, b⟩, hab⟩ := p
    by_cases ha : a = i
    · subst ha
      have := (rd_game hω (Ne.symm (ne_of_lt hab).symm)).mp (h b (ne_of_lt hab).symm)
      rw [(game_lt c ω hab).1, (game_lt c ω hab).2] at this
      simpa using this
    · by_cases hb : b = i
      · subst hb
        have := (rd_game hω (ne_of_lt hab).symm).mp (h a (ne_of_lt hab))
        rw [(game_lt c ω hab).1, (game_lt c ω hab).2] at this
        simpa [ha] using this
      · simp [ha, hb]
  · intro h j hj
    rw [rd_game hω (Ne.symm hj)]
    rcases lt_or_gt_of_ne hj with hlt | hlt
    · have := h ⟨(j, i), hlt⟩ (Set.mem_univ _)
      rw [(game_lt c ω hlt).1, (game_lt c ω hlt).2]
      simpa [hj] using this
    · have := h ⟨(i, j), hlt⟩ (Set.mem_univ _)
      rw [(game_lt c ω hlt).1, (game_lt c ω hlt).2]
      simpa using this

theorem box_disjoint {i j : Fin N} (hij : i ≠ j) : Disjoint (Box i) (Box j) := by
  rw [Set.disjoint_left]
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · have h1 := hi ⟨(i, j), h⟩ (Set.mem_univ _)
    have h2 := hj ⟨(i, j), h⟩ (Set.mem_univ _)
    simp [hij] at h1 h2
    linarith
  · have h1 := hi ⟨(j, i), h⟩ (Set.mem_univ _)
    have h2 := hj ⟨(j, i), h⟩ (Set.mem_univ _)
    simp [Ne.symm hij] at h1 h2
    linarith

theorem measurableSet_box (i : Fin N) : MeasurableSet (Box i) := by
  refine MeasurableSet.univ_pi fun p => ?_
  split_ifs
  · exact measurableSet_lt measurable_snd measurable_fst
  · exact measurableSet_lt measurable_fst measurable_snd
  · exact MeasurableSet.univ

/-- PROVED. Exactly `N − 1` pairs contain a given action. -/
theorem card_pairs_with (i : Fin N) :
    (Finset.univ.filter fun p : Pair N => p.1.1 = i ∨ p.1.2 = i).card = N - 1 := by
  set s := Finset.univ.filter fun p : Pair N => p.1.1 = i ∨ p.1.2 = i
  let f : Pair N → Fin N := fun p => if p.1.1 = i then p.1.2 else p.1.1
  have hinj : Set.InjOn f s := by
    rintro ⟨⟨a, b⟩, hab⟩ hp ⟨⟨a', b'⟩, hab'⟩ hq hfe
    simp only [s, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    simp only [f] at hfe
    apply Subtype.ext
    rcases hp with rfl | rfl <;> rcases hq with h' | h'
    · subst h'; simp at hfe; simp [hfe]
    · subst h'; simp [(ne_of_lt hab'), (ne_of_lt hab)] at hfe
      exact absurd (hfe ▸ hab) (lt_asymm hab')
    · subst h'; simp [(ne_of_lt hab'), (ne_of_lt hab)] at hfe
      exact absurd (hfe ▸ hab') (lt_asymm hab)
    · subst h'; simp [(ne_of_lt hab), (ne_of_lt hab')] at hfe; simp [hfe]
  have himg : s.image f = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, s,
      Finset.mem_filter, true_and, f]
    constructor
    · rintro ⟨⟨⟨a, b⟩, hab⟩, hp, rfl⟩
      rcases hp with rfl | rfl
      · simp [(ne_of_lt hab).symm]
      · simp [ne_of_lt hab]
    · intro hj
      rcases lt_or_gt_of_ne hj with h | h
      · exact ⟨⟨(j, i), h⟩, Or.inr rfl, by simp [ne_of_lt h]⟩
      · exact ⟨⟨(i, j), h⟩, Or.inl rfl, by simp⟩
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]

/-- DEFINITION. Off-diagonal payoffs i.i.d. with law `ν`. -/
noncomputable def law : Measure (Omega N) := Measure.pi fun _ : Pair N => ν.prod ν

/-- BRIDGE. Of two i.i.d. draws from a law with no point masses, each is the larger with
probability `1/2`. -/
theorem half_lt : (ν.prod ν) {q : ℝ × ℝ | q.2 < q.1} = 2⁻¹ ∧
    (ν.prod ν) {q : ℝ × ℝ | q.1 < q.2} = 2⁻¹ := by
  set A : Set (ℝ × ℝ) := {q | q.2 < q.1}
  set B : Set (ℝ × ℝ) := {q | q.1 < q.2}
  set D : Set (ℝ × ℝ) := {q | q.1 = q.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_snd measurable_fst
  have hB : MeasurableSet B := measurableSet_lt measurable_fst measurable_snd
  have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
  have hAB : (ν.prod ν) B = (ν.prod ν) A := by
    have : B = Prod.swap ⁻¹' A := by ext q; simp [A, B]
    rw [this, ← Measure.map_apply measurable_swap hA, Measure.prod_swap]
  have hDnull : (ν.prod ν) D = 0 := by
    rw [Measure.prod_apply hD]
    have : ∀ y : ℝ, ν (Prod.mk y ⁻¹' D) = 0 := by
      intro y
      have : Prod.mk y ⁻¹' D = {y} := by ext z; simp [D, eq_comm]
      rw [this, measure_singleton]
    simp [this]
  have hcover : (ν.prod ν) (A ∪ B ∪ D) = 1 := by
    have : A ∪ B ∪ D = univ := by
      ext q; simp only [A, B, D, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rcases lt_trichotomy q.1 q.2 with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
    rw [this, measure_univ]
  have hsum : (ν.prod ν) (A ∪ B ∪ D) = (ν.prod ν) A + (ν.prod ν) A := by
    rw [measure_union _ hD, measure_union _ hB, hDnull, add_zero, hAB]
    · rw [Set.disjoint_left]; intro q h h'; simp only [A, B, Set.mem_ofPred_eq] at h h'; linarith
    · rw [Set.disjoint_left]
      rintro q (h | h) h' <;> simp only [A, B, D, Set.mem_ofPred_eq] at h h' <;> linarith
  have h2 : 2 * (ν.prod ν) A = 1 := by rw [two_mul, ← hsum, hcover]
  have hA2 : (ν.prod ν) A = 2⁻¹ := ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h2)
  exact ⟨hA2, hAB.trans hA2⟩

/-- PROVED (cf. Moon 1968). Each box (action `i` wins every off-diagonal comparison) has
probability `(1/2)^(N−1)`. It equals the risk-dominance event only on `Below c`
(`winner_iff_box`). -/
theorem box_prob (i : Fin N) : law ν (Box i) = (2⁻¹ : ℝ≥0∞) ^ (N - 1) := by
  classical
  rw [law, Box, Measure.pi_pi]
  have : ∀ p : Pair N, (ν.prod ν) (if p.1.1 = i then {q : ℝ × ℝ | q.2 < q.1}
      else if p.1.2 = i then {q | q.1 < q.2} else univ) =
      if p.1.1 = i ∨ p.1.2 = i then (2⁻¹ : ℝ≥0∞) else 1 := by
    intro p
    by_cases h1 : p.1.1 = i
    · simp [h1, (half_lt ν).1]
    · by_cases h2 : p.1.2 = i
      · simp [h1, h2, (half_lt ν).2]
      · simp [h1, h2]
  simp only [this]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, card_pairs_with]

/-- DEFINITION. The hypothesis that `c` exceeds every payoff the law can produce. -/
def LawBelow (c : ℝ) : Prop := ν (Set.Ici c) = 0

theorem below_ae {c : ℝ} (hc : LawBelow ν c) : law ν (Below (N := N) c)ᶜ = 0 := by
  have : (Below (N := N) c)ᶜ ⊆ ⋃ p : Pair N, ({ω : Omega N | c ≤ (ω p).1} ∪ {ω | c ≤ (ω p).2}) := by
    intro ω hω
    simp only [Below, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨p, hp⟩ := hω
    refine Set.mem_iUnion.mpr ⟨p, ?_⟩
    by_cases h1 : (ω p).1 < c
    · exact Or.inr (not_lt.mp fun h2 => hp ⟨h1, h2⟩)
    · exact Or.inl (not_lt.mp h1)
  refine measure_mono_null this (measure_iUnion_null fun p => measure_union_null ?_ ?_)
  · have : {ω : Omega N | c ≤ (ω p).1} = Function.eval p ⁻¹' (Ici c ×ˢ univ) := by
      ext ω; simp
    rw [this, law, (measurePreserving_eval _ p).measure_preimage
      (measurableSet_Ici.prod MeasurableSet.univ).nullMeasurableSet, Measure.prod_prod, hc,
      zero_mul]
  · have : {ω : Omega N | c ≤ (ω p).2} = Function.eval p ⁻¹' (univ ×ˢ Ici c) := by
      ext ω; simp
    rw [this, law, (measurePreserving_eval _ p).measure_preimage
      (MeasurableSet.univ.prod measurableSet_Ici).nullMeasurableSet, Measure.prod_prod, hc,
      mul_zero]

/-- DEFINITION. Some action risk-dominates every other. -/
def WinnerExists (c : ℝ) : Set (Omega N) := {ω | ∃ i, RDWinner (game c ω) i}

/-- PROVED (cf. random tournaments, Moon 1968). With all matched payoffs equal to `c` and
off-diagonal payoffs
i.i.d. below `c` from a law with no point masses, an action that risk-dominates every other
exists with probability exactly `N / 2^(N−1)`. -/
theorem winner_prob {c : ℝ} (hc : LawBelow ν c) :
    law ν (WinnerExists (N := N) c) = N * (2⁻¹ : ℝ≥0∞) ^ (N - 1) := by
  have hunion : law ν (⋃ i, Box (N := N) i) = N * (2⁻¹ : ℝ≥0∞) ^ (N - 1) := by
    rw [measure_iUnion (fun i j hij => box_disjoint hij) measurableSet_box, tsum_fintype]
    simp only [box_prob, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hunion]
  have hnull := below_ae (N := N) ν hc
  refine le_antisymm ?_ ?_
  · calc law ν (WinnerExists c) ≤ law ν ((⋃ i, Box i) ∪ (Below c)ᶜ) := measure_mono ?_
      _ ≤ law ν (⋃ i, Box i) + law ν (Below c)ᶜ := measure_union_le _ _
      _ = law ν (⋃ i, Box i) := by rw [hnull, add_zero]
    rintro ω ⟨i, hi⟩
    by_cases hω : ω ∈ Below c
    · exact Or.inl (Set.mem_iUnion.mpr ⟨i, (winner_iff_box hω i).mp hi⟩)
    · exact Or.inr hω
  · calc law ν (⋃ i, Box i) ≤ law ν (WinnerExists c ∪ (Below c)ᶜ) := measure_mono ?_
      _ ≤ law ν (WinnerExists c) + law ν (Below c)ᶜ := measure_union_le _ _
      _ = law ν (WinnerExists c) := by rw [hnull, add_zero]
    intro ω hω
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hω
    by_cases hb : ω ∈ Below c
    · exact Or.inl ⟨i, (winner_iff_box hb i).mpr hi⟩
    · exact Or.inr hb

/-- PROVED. `N / 2^(N−1) → 0`: a pairwise risk-dominant action becomes rare as the number of
actions grows. -/
theorem winner_prob_tendsto :
    Tendsto (fun N : ℕ => (N : ℝ) * (1 / 2 : ℝ) ^ (N - 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 (r := 2) (by norm_num)).const_mul 2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  simp only [Nat.add_sub_cancel, one_div, inv_pow, pow_succ]
  push_cast
  field_simp

/-- PROVED. The probability `N / 2^(N−1)` strictly decreases from `N = 2` on. -/
theorem winner_prob_strictAnti {N : ℕ} (hN : 2 ≤ N) :
    ((N + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ N < (N : ℝ) * (1 / 2 : ℝ) ^ (N - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  simp only [Nat.add_sub_cancel, pow_succ]
  push_cast
  have hp : (0 : ℝ) < (1 / 2) ^ k := by positivity
  nlinarith

end Tournament

end Unification.Signalling.GameTheory.MultiSelection

#print axioms Unification.Signalling.GameTheory.MultiSelection.rd_two
#print axioms Unification.Signalling.GameTheory.MultiSelection.cycle_example
#print axioms Unification.Signalling.GameTheory.MultiSelection.winner_prob
#print axioms Unification.Signalling.GameTheory.MultiSelection.winner_prob_tendsto
#print axioms Unification.Signalling.GameTheory.MultiSelection.winner_prob_strictAnti
