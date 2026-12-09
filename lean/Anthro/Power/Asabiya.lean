/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Asabiya and the metaethnic frontier: why imperial expansion stops

P. Turchin (2003), *Historical Dynamics: Why States Rise and Fall*, Princeton University Press
(2018 edition doi 10.23943/princeton/9780691180779.001.0001) proposes that *asabiya*, a group's
capacity for collective action, grows among people living on a "metaethnic frontier" (facing a
very different group) and decays among people in the secure interior, and that an empire stops
growing when the average asabiya of its territory becomes too low. The equations below are a
stylised model **in the style of** that argument, not a transcription of Turchin's own equations
[verify against Historical Dynamics].

## Per-cell dynamics (`S` = asabiya of the people in one territorial cell, `0 ≤ S ≤ 1`)

* frontier: `S' = r·S·(1 - S)`, fixed points `0` and `1` (`frontier_fixed_iff`); at `S = 1` the
  linearisation is `-r < 0`, at `0` it is `r > 0` (`frontier_linearisation`).
* interior: `S' = -δ·S`, fixed point `0` only (`interior_fixed_iff`); every solution is
  `S t = S 0 · e^{-δ t}` (`interior_decay`), so a unit of time in the interior multiplies asabiya
  by `q = e^{-δ}` (`interior_decay_one_period`).

That frontier asabiya actually converges to `1` is not proved here; the model below only takes the
frontier level as a constant `S_f`.

## An expanding territory

The empire is a band of `N` cells, ranked by how recently they were added. The newest `h` cells
form the frontier, with asabiya `S_f`. A cell of rank `i ≥ h` has spent `i - h` periods in the
interior, so its asabiya is `S_f·q^(i-h)` (`cellAsabiya`). Adding a cell raises every older cell's
rank by one. The empire adds one cell per period while the average asabiya is at least `θ > 0`.

* `avg_antitone`: average asabiya never rises as the empire grows.
* `avg_lt_of_large`: if `N > S_f·(h + 1/(1-q))/θ`, the average is below `θ`.
* `avg_ge_of_small`: if `h ≤ N` and `N·θ ≤ h·S_f`, the average is at least `θ`.
* `avg_lt_of_le`: sizes below threshold are upward closed (`N ≥ 1`).
* `expansion_stops_exact`: for `N₀ ≥ 1` the final size is the least size `≥ N₀` with average
  below `θ`.
* `expansion_stops`: from any starting size, the territory becomes constant after finitely many
  periods, at a size where average asabiya is below `θ` and no larger than
  `max N₀ (⌊S_f·(h + 1/(1-q))/θ⌋₊ + 1)`.

Rise-and-fall **cycles** (loss of territory, renewed frontier asabiya) are a THESIS here: nothing
in this file models contraction.
-/

namespace Unification.Anthro.Power.Asabiya

open Finset Filter

noncomputable section

/-! ## Per-cell asabiya ODEs -/

/-- Frontier asabiya growth rate. -/
def frontierRate (r S : ℝ) : ℝ := r * S * (1 - S)

/-- Interior asabiya decay rate. -/
def interiorRate (δ S : ℝ) : ℝ := -δ * S

/-- **Frontier fixed points** (`r ≠ 0`): `0` and `1`. -/
theorem frontier_fixed_iff {r : ℝ} (hr : r ≠ 0) (S : ℝ) :
    frontierRate r S = 0 ↔ S = 0 ∨ S = 1 := by
  unfold frontierRate
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h1 | h1
    · exact Or.inl ((mul_eq_zero.1 h1).resolve_left hr)
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> simp [h]

/-- **Frontier linearisation**: the derivative of `S ↦ r·S·(1-S)` is `r` at `0` and `-r` at `1`;
with `r > 0`, `1` is the attracting and `0` the repelling fixed point. -/
theorem frontier_linearisation (r : ℝ) :
    HasDerivAt (frontierRate r) r 0 ∧ HasDerivAt (frontierRate r) (-r) 1 := by
  have h : ∀ S, HasDerivAt (frontierRate r) (r * (1 - S) + r * S * (-1)) S := by
    intro S
    have := ((hasDerivAt_id' S).const_mul r).mul ((hasDerivAt_id' S).const_sub 1)
    unfold frontierRate
    convert this using 1
    ring
  constructor
  · simpa using h 0
  · simpa using h 1

/-- **Interior fixed point** (`δ ≠ 0`): only `0`. -/
theorem interior_fixed_iff {δ : ℝ} (hδ : δ ≠ 0) (S : ℝ) : interiorRate δ S = 0 ↔ S = 0 := by
  unfold interiorRate
  constructor
  · intro h
    exact (mul_eq_zero.1 h).resolve_left (neg_ne_zero.2 hδ)
  · intro h; simp [h]

/-- **Interior decay.** Every solution of `S' = -δ·S` is `S t = S 0 · e^{-δ t}`. -/
theorem interior_decay {δ : ℝ} {S : ℝ → ℝ} (hS : ∀ t, HasDerivAt S (interiorRate δ (S t)) t)
    (t : ℝ) : S t = S 0 * Real.exp (-δ * t) := by
  let F : ℝ → ℝ := fun t => S t * Real.exp (δ * t)
  have hF : ∀ t, HasDerivAt F 0 t := by
    intro t
    have he : HasDerivAt (fun t => Real.exp (δ * t)) (Real.exp (δ * t) * δ) t := by
      simpa using ((hasDerivAt_id t).const_mul δ).exp
    convert (hS t).mul he using 1
    unfold interiorRate
    ring
  have hc := is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) t 0
  simp only [F, mul_zero, Real.exp_zero, mul_one] at hc
  rw [← hc, mul_assoc, ← Real.exp_add]
  simp

/-- **One period in the interior multiplies asabiya by `q = e^{-δ}`.** -/
theorem interior_decay_one_period {δ : ℝ} {S : ℝ → ℝ}
    (hS : ∀ t, HasDerivAt S (interiorRate δ (S t)) t) (t : ℝ) :
    S (t + 1) = Real.exp (-δ) * S t := by
  rw [interior_decay hS (t + 1), interior_decay hS t]
  rw [show -δ * (t + 1) = -δ + -δ * t by ring, Real.exp_add]
  ring

/-! ## Average asabiya of an expanding territory -/

/-- Parameters: frontier asabiya `Sf`, interior decay factor per period `q`, frontier width `h`
(cells), expansion threshold `θ`. -/
structure Params where
  Sf : ℝ
  q : ℝ
  h : ℕ
  θ : ℝ

variable (p : Params)

/-- Asabiya of the cell of rank `i` (rank `0` is the newest cell). -/
def cellAsabiya (i : ℕ) : ℝ := if i < p.h then p.Sf else p.Sf * p.q ^ (i - p.h)

/-- Total asabiya of a territory of `N` cells. -/
def total (N : ℕ) : ℝ := ∑ i ∈ range N, cellAsabiya p i

/-- Average asabiya of a territory of `N` cells. -/
def avg (N : ℕ) : ℝ := total p N / N

/-- Standing assumptions: `0 ≤ S_f`, `0 ≤ q < 1`. -/
structure Valid : Prop where
  Sf_nonneg : 0 ≤ p.Sf
  q_nonneg : 0 ≤ p.q
  q_lt_one : p.q < 1

variable {p}

theorem cellAsabiya_nonneg (hv : Valid p) (i : ℕ) : 0 ≤ cellAsabiya p i := by
  unfold cellAsabiya
  split_ifs
  · exact hv.Sf_nonneg
  · exact mul_nonneg hv.Sf_nonneg (pow_nonneg hv.q_nonneg _)

theorem cellAsabiya_le_Sf (hv : Valid p) (i : ℕ) : cellAsabiya p i ≤ p.Sf := by
  unfold cellAsabiya
  split_ifs
  · exact le_rfl
  · exact mul_le_of_le_one_right hv.Sf_nonneg (pow_le_one₀ hv.q_nonneg hv.q_lt_one.le)

/-- Older cells never have more asabiya than newer ones. -/
theorem cellAsabiya_antitone (hv : Valid p) : Antitone (cellAsabiya p) := by
  intro i j hij
  unfold cellAsabiya
  by_cases hj : j < p.h
  · have hi : i < p.h := lt_of_le_of_lt hij hj
    simp [hi, hj]
  · by_cases hi : i < p.h
    · simp only [hi, hj, ↓reduceIte]
      exact mul_le_of_le_one_right hv.Sf_nonneg (pow_le_one₀ hv.q_nonneg hv.q_lt_one.le)
    · simp only [hi, hj, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hv.q_nonneg hv.q_lt_one.le (by omega)) hv.Sf_nonneg

/-- **Average asabiya never rises as the territory grows** (`N ≥ 1`). -/
theorem avg_antitone (hv : Valid p) {N : ℕ} (hN : 1 ≤ N) : avg p (N + 1) ≤ avg p N := by
  unfold avg total
  rw [sum_range_succ]
  have hlow : (N : ℝ) * cellAsabiya p N ≤ ∑ i ∈ range N, cellAsabiya p i := by
    have : ∑ _i ∈ range N, cellAsabiya p N ≤ ∑ i ∈ range N, cellAsabiya p i :=
      sum_le_sum fun i hi => cellAsabiya_antitone hv (mem_range.1 hi).le
    simpa [sum_const, card_range, nsmul_eq_mul] using this
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  push_cast
  rw [div_le_div_iff₀ (by positivity) hN']
  nlinarith

/-- Total asabiya is bounded: `total N ≤ S_f·(h + 1/(1-q))`. -/
theorem total_le (hv : Valid p) (N : ℕ) : total p N ≤ p.Sf * (p.h + 1 / (1 - p.q)) := by
  have hmono : total p N ≤ total p (p.h + N) := by
    unfold total
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun i _ _ => cellAsabiya_nonneg hv i
  refine hmono.trans ?_
  unfold total
  rw [sum_range_add]
  have h1 : ∑ i ∈ range p.h, cellAsabiya p i = p.h * p.Sf := by
    rw [sum_congr rfl (g := fun _ => p.Sf) fun i hi => by
      simp [cellAsabiya, mem_range.1 hi], sum_const, card_range, nsmul_eq_mul]
  have h2 : ∑ j ∈ range N, cellAsabiya p (p.h + j) = p.Sf * ∑ j ∈ range N, p.q ^ j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by simp [cellAsabiya]
  have h1q : 0 < 1 - p.q := by linarith [hv.q_lt_one]
  have hgeom : ∑ j ∈ range N, p.q ^ j ≤ 1 / (1 - p.q) := by
    rw [le_div_iff₀ h1q]
    have := geom_sum_mul p.q N
    have hqN : 0 ≤ p.q ^ N := pow_nonneg hv.q_nonneg N
    nlinarith
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_left hgeom hv.Sf_nonneg]

/-- **Large territories fall below the threshold.** If `θ > 0` and
`N > S_f·(h + 1/(1-q))/θ`, average asabiya is below `θ`. -/
theorem avg_lt_of_large (hv : Valid p) (hθ : 0 < p.θ) {N : ℕ}
    (hN : p.Sf * (p.h + 1 / (1 - p.q)) / p.θ < N) : avg p N < p.θ := by
  have hB : 0 ≤ p.Sf * (p.h + 1 / (1 - p.q)) / p.θ := by
    have h1q : 0 < 1 - p.q := by linarith [hv.q_lt_one]
    exact div_nonneg (mul_nonneg hv.Sf_nonneg
      (add_nonneg (Nat.cast_nonneg _) (one_div_nonneg.2 h1q.le))) hθ.le
  have hNpos : (0 : ℝ) < N := lt_of_le_of_lt hB hN
  unfold avg
  rw [div_lt_iff₀ hNpos]
  rw [div_lt_iff₀ hθ] at hN
  linarith [total_le hv N]

/-- **Small territories stay above the threshold.** If `h ≤ N`, `N ≥ 1` and `N·θ ≤ h·S_f`, average
asabiya is at least `θ`: the frontier alone carries it. -/
theorem avg_ge_of_small (hv : Valid p) {N : ℕ} (hN1 : 1 ≤ N) (hhN : p.h ≤ N)
    (hsmall : (N : ℝ) * p.θ ≤ p.h * p.Sf) : p.θ ≤ avg p N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  unfold avg total
  rw [le_div_iff₀ hNpos]
  have hsub : ∑ i ∈ range p.h, cellAsabiya p i ≤ ∑ i ∈ range N, cellAsabiya p i :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hhN)
      fun i _ _ => cellAsabiya_nonneg hv i
  have h1 : ∑ i ∈ range p.h, cellAsabiya p i = p.h * p.Sf := by
    rw [sum_congr rfl (g := fun _ => p.Sf) fun i hi => by
      simp [cellAsabiya, mem_range.1 hi], sum_const, card_range, nsmul_eq_mul]
  linarith

/-- **Below-threshold sizes are upward closed** (`N ≥ 1`): once a territory is too large to
sustain average asabiya `θ`, every larger one is too. -/
theorem avg_lt_of_le (hv : Valid p) {θ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hlt : avg p N < θ) (j : ℕ) :
    avg p (N + j) < θ := by
  induction j with
  | zero => simpa using hlt
  | succ j ih =>
    rw [← add_assoc]
    exact lt_of_le_of_lt (avg_antitone hv (by omega)) ih

/-! ## Expansion dynamics -/

variable (p) in
open Classical in
/-- One period: add a cell iff average asabiya is at least `θ`. -/
def step (N : ℕ) : ℕ := if p.θ ≤ avg p N then N + 1 else N

variable (p) in
/-- Territory size after `t` periods. -/
def orbit (N₀ : ℕ) : ℕ → ℕ
  | 0 => N₀
  | t + 1 => step p (orbit N₀ t)

theorem orbit_fixed_or_grows (N₀ : ℕ) (t : ℕ) :
    step p (orbit p N₀ t) = orbit p N₀ t ∨ orbit p N₀ t = N₀ + t := by
  induction t with
  | zero => exact Or.inr rfl
  | succ t ih =>
    by_cases hfix : step p (orbit p N₀ t) = orbit p N₀ t
    · left
      change step p (step p (orbit p N₀ t)) = step p (orbit p N₀ t)
      rw [hfix, hfix]
    · right
      have ht := ih.resolve_left hfix
      change step p (orbit p N₀ t) = N₀ + (t + 1)
      unfold step at hfix ⊢
      split_ifs at hfix ⊢ with h
      · omega
      · exact absurd rfl hfix

theorem orbit_stays (N₀ T : ℕ) (hT : step p (orbit p N₀ T) = orbit p N₀ T) (t : ℕ) :
    orbit p N₀ (T + t) = orbit p N₀ T := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change step p (orbit p N₀ (T + t)) = orbit p N₀ T
    rw [ih, hT]

/-- **Imperial expansion stops.** With `θ > 0`, `0 ≤ S_f`, `0 ≤ q < 1`, the territory is constant
from some period `T` on; at that size average asabiya is below `θ`; and the final size is at most
`max N₀ (⌊S_f·(h + 1/(1-q))/θ⌋₊ + 1)`. -/
theorem expansion_stops (hv : Valid p) (hθ : 0 < p.θ) (N₀ : ℕ) :
    ∃ T, (∀ t, T ≤ t → orbit p N₀ t = orbit p N₀ T) ∧ avg p (orbit p N₀ T) < p.θ ∧
      orbit p N₀ T ≤ max N₀ (⌊p.Sf * (p.h + 1 / (1 - p.q)) / p.θ⌋₊ + 1) := by
  set B := p.Sf * (p.h + 1 / (1 - p.q)) / p.θ with hBdef
  set M := ⌊B⌋₊ + 1 with hMdef
  have hlarge : ∀ N, M ≤ N → avg p N < p.θ := by
    intro N hN
    apply avg_lt_of_large hv hθ
    have : (M : ℝ) ≤ N := by exact_mod_cast hN
    have hfl : B < (⌊B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one B
    push_cast [hMdef] at this
    linarith
  have hfixAt : ∀ N, avg p N < p.θ → step p N = N := by
    intro N h
    unfold step
    simp only [not_le.2 h, ↓reduceIte]
  -- sizes never exceed `max N₀ M`
  have hbound : ∀ t, orbit p N₀ t ≤ max N₀ M := by
    intro t
    induction t with
    | zero => exact le_max_left _ _
    | succ t ih =>
      change step p (orbit p N₀ t) ≤ max N₀ M
      by_cases hl : avg p (orbit p N₀ t) < p.θ
      · rw [hfixAt _ hl]; exact ih
      · have hlt : orbit p N₀ t < M := by
          by_contra hge
          exact hl (hlarge _ (not_lt.1 hge))
        unfold step
        simp only [not_lt.1 hl, ↓reduceIte]
        omega
  -- at time `M` the orbit is a fixed point
  have hfixM : step p (orbit p N₀ M) = orbit p N₀ M := by
    rcases orbit_fixed_or_grows (p := p) N₀ M with h | h
    · exact h
    · exact hfixAt _ (hlarge _ (by omega))
  refine ⟨M, fun t ht => ?_, ?_, hbound M⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact orbit_stays N₀ M hfixM k
  · by_contra hge
    unfold step at hfixM
    simp only [not_lt.1 hge, ↓reduceIte] at hfixM
    omega

/-- Every size the territory has passed through had average asabiya at least `θ`. -/
theorem passed_sizes_above (N₀ : ℕ) (t : ℕ) :
    N₀ ≤ orbit p N₀ t ∧ ∀ M, N₀ ≤ M → M < orbit p N₀ t → p.θ ≤ avg p M := by
  induction t with
  | zero => exact ⟨le_rfl, fun M h1 h2 => absurd h2 (by change ¬ M < N₀; omega)⟩
  | succ t ih =>
    change N₀ ≤ step p (orbit p N₀ t) ∧
      ∀ M, N₀ ≤ M → M < step p (orbit p N₀ t) → p.θ ≤ avg p M
    unfold step
    split_ifs with h
    · refine ⟨by omega, fun M h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | h3
      · exact ih.2 M h1 h3
      · rw [h3]; exact h
    · exact ih

/-- **Expansion stops at the first size below threshold.** With `θ > 0`, `0 ≤ S_f`,
`0 ≤ q < 1` and `N₀ ≥ 1`, the final territory `N*` is the least size `≥ N₀` whose average asabiya
is below `θ`: every size in `[N₀, N*)` has average at least `θ`, and every size `≥ N*` has average
below `θ`. -/
theorem expansion_stops_exact (hv : Valid p) (hθ : 0 < p.θ) {N₀ : ℕ} (hN₀ : 1 ≤ N₀) :
    ∃ T, (∀ t, T ≤ t → orbit p N₀ t = orbit p N₀ T) ∧
      (∀ M, N₀ ≤ M → M < orbit p N₀ T → p.θ ≤ avg p M) ∧
      (∀ M, orbit p N₀ T ≤ M → avg p M < p.θ) := by
  obtain ⟨T, hconst, hbelow, -⟩ := expansion_stops hv hθ N₀
  obtain ⟨hge, hpassed⟩ := passed_sizes_above (p := p) N₀ T
  refine ⟨T, hconst, hpassed, fun M hM => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hM
  exact avg_lt_of_le hv (by omega) hbelow j

end

end Unification.Anthro.Power.Asabiya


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
