/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# The median voter (Black 1948)

D. Black (1948), "On the rationale of group decision-making", *Journal of Political Economy*
56(1):23–34, doi 10.1086/256633.

`n` voters; voter `i` has utility `u i` on a line of policies (`ℝ`), single-peaked at `peak i`:
strictly increasing up to the peak and strictly decreasing after it. Policy `x` is a (weak)
Condorcet winner if for every `y` at least as many voters strictly prefer `x` to `y` as strictly
prefer `y` to `x`.

## Results

* `median_condorcet`: with single-peaked utilities, any median `m` of the peaks (at least half
  the peaks `≤ m` and at least half `≥ m`; for even `n` it need not be a peak) is a weak Condorcet
  winner (BRIDGE, Black 1948).
* `median_beats_strictly`: with `n` odd, a median peak is preferred by a strict majority to every
  other policy. `median_unique`: hence it is the only Condorcet winner.
* `median_exists`: for `n ≥ 1` some peak is a median. With `median_condorcet`, under
  single-peaked utilities a weak Condorcet winner therefore exists.
* `witness`: three voters with distance-loss utilities and peaks `0, 1, 5`: `1` is the winner.
-/

namespace Unification.Anthro.Assemblies.MedianVoter

open Finset

variable {n : ℕ}

/-- Single-peaked utilities. -/
def SinglePeaked (u : Fin n → ℝ → ℝ) (peak : Fin n → ℝ) : Prop :=
  ∀ i, StrictMonoOn (u i) (Set.Iic (peak i)) ∧ StrictAntiOn (u i) (Set.Ici (peak i))

/-- Number of voters who strictly prefer `x` to `y`. -/
noncomputable def pref (u : Fin n → ℝ → ℝ) (x y : ℝ) : ℕ := #(univ.filter fun i => u i y < u i x)

/-- Weak Condorcet winner. -/
def CondorcetWinner (u : Fin n → ℝ → ℝ) (x : ℝ) : Prop := ∀ y, pref u y x ≤ pref u x y

/-- `m` is a median of the peaks. -/
def IsMedian (peak : Fin n → ℝ) (m : ℝ) : Prop :=
  n ≤ 2 * #(univ.filter fun i => peak i ≤ m) ∧ n ≤ 2 * #(univ.filter fun i => m ≤ peak i)

/-- Voters with peak `≤ m` prefer `m` to any `y > m`. -/
theorem left_prefers {u : Fin n → ℝ → ℝ} {peak : Fin n → ℝ} (hsp : SinglePeaked u peak) {m y : ℝ}
    (hmy : m < y) {i : Fin n} (hi : peak i ≤ m) : u i y < u i m :=
  (hsp i).2 (Set.mem_Ici.2 hi) (Set.mem_Ici.2 (hi.trans hmy.le)) hmy

theorem right_prefers {u : Fin n → ℝ → ℝ} {peak : Fin n → ℝ} (hsp : SinglePeaked u peak) {m y : ℝ}
    (hym : y < m) {i : Fin n} (hi : m ≤ peak i) : u i y < u i m :=
  (hsp i).1 (Set.mem_Iic.2 (hym.le.trans hi)) (Set.mem_Iic.2 hi) hym

/-- A group `A` all preferring `m` to `y` bounds both counts. -/
theorem counts_of_group {u : Fin n → ℝ → ℝ} {m y : ℝ} (A : Finset (Fin n))
    (hA : ∀ i ∈ A, u i y < u i m) : #A ≤ pref u m y ∧ pref u y m ≤ n - #A := by
  constructor
  · apply card_le_card
    intro i hi
    simp only [mem_filter, mem_univ, true_and]
    exact hA i hi
  · have hsub : univ.filter (fun i => u i m < u i y) ⊆ univ \ A := by
      intro i hi
      simp only [mem_filter, mem_univ, true_and] at hi
      simp only [mem_sdiff, mem_univ, true_and]
      intro hiA
      exact lt_asymm hi (hA i hiA)
    have := card_le_card hsub
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin] at this
    exact this

/-- **A median peak exists** (`n ≥ 1`). -/
theorem median_exists (hn : 1 ≤ n) (peak : Fin n → ℝ) : ∃ i, IsMedian peak (peak i) := by
  classical
  let S := univ.image peak
  have hS : S.Nonempty := ⟨peak ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩
  let T := S.filter fun v => n ≤ 2 * #(univ.filter fun i => peak i ≤ v)
  have hT : T.Nonempty := by
    refine ⟨S.max' hS, mem_filter.2 ⟨max'_mem _ _, ?_⟩⟩
    have : univ.filter (fun i => peak i ≤ S.max' hS) = univ := by
      ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
      exact le_max' _ _ (mem_image_of_mem _ (mem_univ _))
    rw [this, card_univ, Fintype.card_fin]; omega
  let m := T.min' hT
  have hmT : m ∈ T := min'_mem _ _
  obtain ⟨i, -, hi⟩ := mem_image.1 (mem_filter.1 hmT).1
  refine ⟨i, ?_⟩
  rw [hi]
  refine ⟨(mem_filter.1 hmT).2, ?_⟩
  -- the persons with peak below `m`
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun j => m ≤ peak j)
  rw [card_univ, Fintype.card_fin] at hsplit
  by_cases hlow : ∃ j, peak j < m
  · let L := (univ.filter fun j => peak j < m).image peak
    have hL : L.Nonempty := by
      obtain ⟨j, hj⟩ := hlow
      exact ⟨peak j, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hj⟩)⟩
    let v := L.max' hL
    have hvL : v ∈ L := max'_mem _ _
    obtain ⟨k, hk, hkv⟩ := mem_image.1 hvL
    have hvm : v < m := by rw [← hkv]; exact (mem_filter.1 hk).2
    have hvS : v ∈ S := by rw [← hkv]; exact mem_image_of_mem _ (mem_univ _)
    have hvT : v ∉ T := fun h => absurd (min'_le T v h) (not_le.2 hvm)
    have hv : 2 * #(univ.filter fun j => peak j ≤ v) < n := by
      by_contra hc
      exact hvT (mem_filter.2 ⟨hvS, not_lt.1 hc⟩)
    have heq : univ.filter (fun j => ¬ m ≤ peak j) = univ.filter fun j => peak j ≤ v := by
      ext j
      simp only [mem_filter, mem_univ, true_and, not_le]
      constructor
      · intro hj
        exact le_max' L (peak j) (mem_image_of_mem peak (mem_filter.2 ⟨mem_univ j, hj⟩))
      · intro hj; exact lt_of_le_of_lt hj hvm
    rw [heq] at hsplit
    omega
  · push Not at hlow
    have : univ.filter (fun j => ¬ m ≤ peak j) = ∅ := by
      ext j; simp [hlow j]
    rw [this, card_empty] at hsplit
    omega

/-- **Any median of the peaks is a weak Condorcet winner** (single-peaked utilities). -/
theorem median_condorcet {u : Fin n → ℝ → ℝ} {peak : Fin n → ℝ} (hsp : SinglePeaked u peak)
    {m : ℝ} (hm : IsMedian peak m) : CondorcetWinner u m := by
  intro y
  rcases lt_trichotomy m y with hmy | rfl | hym
  · obtain ⟨h1, h2⟩ := counts_of_group (u := u) (univ.filter fun i => peak i ≤ m)
      (fun i hi => left_prefers hsp hmy (mem_filter.1 hi).2)
    have := hm.1
    have hc : #(univ.filter fun i => peak i ≤ m) ≤ n := by
      simpa using card_le_univ (univ.filter fun i => peak i ≤ m)
    omega
  · exact le_rfl
  · obtain ⟨h1, h2⟩ := counts_of_group (u := u) (univ.filter fun i => m ≤ peak i)
      (fun i hi => right_prefers hsp hym (mem_filter.1 hi).2)
    have := hm.2
    have hc : #(univ.filter fun i => m ≤ peak i) ≤ n := by
      simpa using card_le_univ (univ.filter fun i => m ≤ peak i)
    omega

/-- **With an odd number of voters the median wins by a strict majority.** -/
theorem median_beats_strictly {u : Fin n → ℝ → ℝ} {peak : Fin n → ℝ} (hsp : SinglePeaked u peak)
    (hodd : Odd n) {m : ℝ} (hm : IsMedian peak m) {y : ℝ} (hy : y ≠ m) :
    pref u y m < pref u m y := by
  obtain ⟨r, hr⟩ := hodd
  rcases lt_or_gt_of_ne hy with hym | hmy
  · obtain ⟨h1, h2⟩ := counts_of_group (u := u) (univ.filter fun i => m ≤ peak i)
      (fun i hi => right_prefers hsp hym (mem_filter.1 hi).2)
    have := hm.2
    have hc : #(univ.filter fun i => m ≤ peak i) ≤ n := by
      simpa using card_le_univ (univ.filter fun i => m ≤ peak i)
    omega
  · obtain ⟨h1, h2⟩ := counts_of_group (u := u) (univ.filter fun i => peak i ≤ m)
      (fun i hi => left_prefers hsp hmy (mem_filter.1 hi).2)
    have := hm.1
    have hc : #(univ.filter fun i => peak i ≤ m) ≤ n := by
      simpa using card_le_univ (univ.filter fun i => peak i ≤ m)
    omega

/-- **... and it is the only Condorcet winner.** -/
theorem median_unique {u : Fin n → ℝ → ℝ} {peak : Fin n → ℝ} (hsp : SinglePeaked u peak)
    (hodd : Odd n) {m : ℝ} (hm : IsMedian peak m) {x : ℝ} (hx : CondorcetWinner u x) : x = m := by
  by_contra hne
  have := median_beats_strictly hsp hodd hm hne
  have := hx m
  omega

/-- Distance-loss utilities `-|x - a|` are single-peaked at `a`. -/
theorem absLoss_singlePeaked (peak : Fin n → ℝ) :
    SinglePeaked (fun i x => -|x - peak i|) peak := by
  intro i
  constructor
  · intro a ha b hb hab
    simp only [Set.mem_Iic] at ha hb
    simp only [abs_of_nonpos (sub_nonpos.2 ha), abs_of_nonpos (sub_nonpos.2 hb)]
    linarith
  · intro a ha b hb hab
    simp only [Set.mem_Ici] at ha hb
    simp only [abs_of_nonneg (sub_nonneg.2 ha), abs_of_nonneg (sub_nonneg.2 hb)]
    linarith

/-- Witness: peaks `0, 1, 5`; `1` is a median and hence the unique Condorcet winner. -/
theorem witness : IsMedian (![0, 1, 5] : Fin 3 → ℝ) 1 ∧
    ∀ x, CondorcetWinner (fun i x => -|x - (![0, 1, 5] : Fin 3 → ℝ) i|) x ↔ x = 1 := by
  have hm : IsMedian (![0, 1, 5] : Fin 3 → ℝ) 1 := by
    unfold IsMedian
    have e1 : (univ.filter fun i : Fin 3 => (![0, 1, 5] : Fin 3 → ℝ) i ≤ 1) = {0, 1} := by
      ext i; fin_cases i <;> simp
    have e2 : (univ.filter fun i : Fin 3 => (1 : ℝ) ≤ (![0, 1, 5] : Fin 3 → ℝ) i) = {1, 2} := by
      ext i; fin_cases i <;> simp
    rw [e1, e2]
    constructor <;> decide
  refine ⟨hm, fun x => ⟨fun hx => median_unique (absLoss_singlePeaked _) ⟨1, rfl⟩ hm hx,
    fun h => by subst h; exact median_condorcet (absLoss_singlePeaked _) hm⟩⟩

end Unification.Anthro.Assemblies.MedianVoter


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
