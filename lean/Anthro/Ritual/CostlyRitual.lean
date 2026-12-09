/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Costly ritual as a commitment signal (stylised)

R. Sosis and E. R. Bressler (2003), "Cooperation and commune longevity: a test of the costly
signaling theory of religion", *Cross-Cultural Research* 37(2):211–239, doi 10.1177/1069397103037002003;
W. Irons (2001), "Religion as a hard-to-fake sign of commitment", in R. M. Nesse (ed.),
*Evolution and the Capacity for Commitment*, Russell Sage Foundation [verify]. Only the incentive
structure is modelled; nothing here is a claim about any religion.

A person who joins a group and performs its rituals receives the cooperative benefit `B` that
members extend to one another. Performing the ritual costs a committed person `c_H` and an
uncommitted person `c_L`, with `c_H < c_L` (the committed person values the practice, or finds
it less of a sacrifice).

## Results

* `separation_iff`: committed persons join and uncommitted persons stay out iff
  `c_H ≤ B ≤ c_L` (DEFINITION, rearranged). Cf. `separating_iff` in
  `Anthro/Behaviour/HuntingSignal.lean` (not imported here).
* `no_reverse_separation`: with `c_H < c_L` the reverse sorting is impossible.

Commitment as a continuum. Person `i` has commitment `θ i`; a ritual of demand `r > 0` costs
them `r·κ·(1 - θ i)` (`κ > 0`). They stay iff that cost is at most `B`.

* `stays_iff`: person `i` stays iff `θ i ≥ 1 - B/(r·κ)`; `threshold_strictMono`: the
  threshold strictly rises with the demand `r` (`B > 0`, `κ > 0`, `0 < r < r'`).
* `stayers_anti`: a costlier ritual keeps a subset of the persons a cheaper one keeps
  (`κ ≥ 0`, `r ≤ r'`, `θ ≤ 1`).
* `mean_commitment_mono`: the mean commitment of those who stay weakly rises with the demand
  (`κ > 0`, `0 < r ≤ r'`, `θ ≤ 1`, the stayers at the higher demand nonempty).

Readings (that demanding religious communities last longer, as Sosis and Bressler report for
nineteenth-century communes) are THESIS.
-/

namespace Unification.Anthro.Ritual.CostlyRitual

open Finset

noncomputable section

/-- Separation: the committed join (`B - c_H ≥ 0`) and the uncommitted do not (`B - c_L ≤ 0`). -/
def Separates (B cH cL : ℝ) : Prop := 0 ≤ B - cH ∧ B - cL ≤ 0

/-- Reverse separation: the uncommitted join and the committed do not. -/
def ReverseSeparates (B cH cL : ℝ) : Prop := 0 ≤ B - cL ∧ B - cH ≤ 0

/-- **Separation iff `c_H ≤ B ≤ c_L`.** -/
theorem separation_iff (B cH cL : ℝ) : Separates B cH cL ↔ cH ≤ B ∧ B ≤ cL := by
  unfold Separates; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- With `c_H < c_L` the reverse sorting is impossible. -/
theorem no_reverse_separation {B cH cL : ℝ} (h : cH < cL) : ¬ ReverseSeparates B cH cL := by
  unfold ReverseSeparates; rintro ⟨h1, h2⟩; linarith

/-! ## Commitment as a continuum -/

variable {ι : Type*} [DecidableEq ι]

/-- Person `i` stays under ritual demand `r`. -/
def Stays (B κ r : ℝ) (θ : ι → ℝ) (i : ι) : Prop := r * κ * (1 - θ i) ≤ B

/-- The commitment threshold. -/
def threshold (B κ r : ℝ) : ℝ := 1 - B / (r * κ)

omit [DecidableEq ι] in
/-- **Who stays.** -/
theorem stays_iff {B κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) (θ : ι → ℝ) (i : ι) :
    Stays B κ r θ i ↔ threshold B κ r ≤ θ i := by
  unfold Stays threshold
  have hrk : 0 < r * κ := mul_pos hr hκ
  rw [sub_le_comm, le_div_iff₀ hrk]
  constructor <;> intro h <;> nlinarith

/-- **Costlier ritual, higher threshold** (`B > 0`). -/
theorem threshold_strictMono {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ) {r r' : ℝ} (hr : 0 < r)
    (hrr : r < r') : threshold B κ r < threshold B κ r' := by
  unfold threshold
  have : B / (r' * κ) < B / (r * κ) :=
    div_lt_div_of_pos_left hB (mul_pos hr hκ) (mul_lt_mul_of_pos_right hrr hκ)
  linarith

/-- Those who stay, from a population `pop`. -/
def stayers (B κ r : ℝ) (θ : ι → ℝ) (pop : Finset ι) : Finset ι :=
  pop.filter fun i => r * κ * (1 - θ i) ≤ B

omit [DecidableEq ι] in
/-- **A costlier ritual keeps a subset** (`θ ≤ 1`, `κ ≥ 0`). -/
theorem stayers_anti {B κ r r' : ℝ} (hκ : 0 ≤ κ) (hrr : r ≤ r') (θ : ι → ℝ)
    (hθ : ∀ i, θ i ≤ 1) (pop : Finset ι) : stayers B κ r' θ pop ⊆ stayers B κ r θ pop := by
  intro i hi
  simp only [stayers, mem_filter] at hi ⊢
  refine ⟨hi.1, le_trans ?_ hi.2⟩
  have : 0 ≤ κ * (1 - θ i) := mul_nonneg hκ (by linarith [hθ i])
  nlinarith

/-- Mean of `θ` over a nonempty set. -/
def mean (θ : ι → ℝ) (S : Finset ι) : ℝ := (∑ i ∈ S, θ i) / S.card

/-- If everyone in `S'` is at least `a` and everyone in `S \ S'` is below `a`, the mean over
`S'` is at least the mean over `S`. -/
theorem mean_le_of_split {θ : ι → ℝ} {S S' : Finset ι} {a : ℝ} (hsub : S' ⊆ S)
    (hne : S'.Nonempty) (hhi : ∀ i ∈ S', a ≤ θ i) (hlo : ∀ i ∈ S \ S', θ i < a) :
    mean θ S ≤ mean θ S' := by
  classical
  unfold mean
  have hc' : (0 : ℝ) < S'.card := by exact_mod_cast hne.card_pos
  have hc : (0 : ℝ) < S.card := by exact_mod_cast (hne.mono hsub).card_pos
  set m := (∑ i ∈ S', θ i) / S'.card with hm
  have ham : a ≤ m := by
    rw [hm, le_div_iff₀ hc']
    have := sum_le_sum hhi
    simpa [sum_const, nsmul_eq_mul, mul_comm] using this
  have hD : ∑ i ∈ S \ S', θ i ≤ (S \ S').card * m := by
    have := sum_le_sum fun i hi => (hlo i hi).le.trans ham
    simpa [sum_const, nsmul_eq_mul] using this
  have hsplit : ∑ i ∈ S, θ i = ∑ i ∈ S \ S', θ i + ∑ i ∈ S', θ i :=
    (sum_sdiff hsub).symm
  have hcard : (S.card : ℝ) = (S \ S').card + S'.card := by
    rw [← card_sdiff_add_card_eq_card hsub]; push_cast; ring
  have hS' : ∑ i ∈ S', θ i = S'.card * m := by rw [hm]; field_simp
  rw [div_le_iff₀ hc, hsplit, hcard, hS']
  nlinarith

/-- **Costlier ritual, stayers at least as committed on average**: the mean weakly rises
(`κ > 0`, `0 < r ≤ r'`, `θ ≤ 1`, the stayers at `r'` nonempty). -/
theorem mean_commitment_mono {B κ r r' : ℝ} (hκ : 0 < κ) (hr : 0 < r)
    (hrr : r ≤ r') (θ : ι → ℝ) (hθ : ∀ i, θ i ≤ 1) (pop : Finset ι)
    (hne : (stayers B κ r' θ pop).Nonempty) :
    mean θ (stayers B κ r θ pop) ≤ mean θ (stayers B κ r' θ pop) := by
  have hr' : 0 < r' := lt_of_lt_of_le hr hrr
  apply mean_le_of_split (a := threshold B κ r') (stayers_anti hκ.le hrr θ hθ pop) hne
  · intro i hi
    simp only [stayers, mem_filter] at hi
    exact (stays_iff hκ hr' θ i).1 hi.2
  · intro i hi
    simp only [stayers, mem_sdiff, mem_filter, not_and] at hi
    have h2 : ¬ Stays B κ r' θ i := hi.2 hi.1.1
    rw [stays_iff hκ hr' θ i] at h2
    exact lt_of_not_ge h2

/-- Witness: `B = 1`, `κ = 2`: demand `1` gives threshold `1/2`, demand `4` gives `7/8`. -/
theorem witness :
    threshold 1 2 1 = 1 / 2 ∧ threshold 1 2 4 = 7 / 8 := by
  unfold threshold; norm_num

end

end Unification.Anthro.Ritual.CostlyRitual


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
