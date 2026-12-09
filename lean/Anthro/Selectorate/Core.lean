/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Selectorate theory: the leader's mix of public and private goods

B. Bueno de Mesquita, A. Smith, R. M. Siverson and J. D. Morrow (2003), *The Logic of Political
Survival*, MIT Press, doi 10.7551/mitpress/4292.001.0001. The model below is a stylised, static
reading of the book's goods-allocation logic, not its dynamic game.

## Setting

A leader (a person) is kept in office by a winning coalition of `W > 0` persons drawn from a
selectorate. She spends `M ≥ 0` on her coalition. A unit of public good costs `p > 0` and is worth
one unit to every person; whatever is not spent on public goods is split equally among the `W`
coalition members as private goods. With `g` units of public good, each member receives

`memberWelfare p W M g = g + (M - p·g)/W`,

feasible when `0 ≤ g` and `p·g ≤ M`. A dollar of public goods gives each member `1/p`; a dollar of
private goods gives each member `1/W`.

## Results

* `memberWelfare_sub`: welfare differences are `(g - g')·(1 - p/W)`: linear in `g`.
* `allPrivate_uniqueMax_iff`: for `M > 0`, all-private (`g = 0`) is the unique optimal mix iff the
  private value of a dollar per member exceeds its public value, `1/p < 1/W`.
* `allPublic_uniqueMax_iff`: all-public (`g = M/p`) is the unique optimum iff `1/W < 1/p`.
* `all_mixes_tie`: at `W = p` every feasible mix gives the same welfare.
* `publicShare_threshold`: the public share of spending in the unique optimum is `0` below the
  threshold `W* = p` and `1` above it. With linear value the share is a step, not a smooth rise.
* `optimal_public_mono`: for an *arbitrary* value of public goods `v`, any optimal public-good
  level at coalition size `W₁` is at most any optimal level at `W₂ > W₁`. This is the general
  "larger coalitions buy more public goods" comparative static.
-/

namespace Unification.Anthro.Selectorate.Core

noncomputable section

/-- Welfare of a coalition member when the leader spends `M` on `g` units of public good at price
`p` and splits the rest as private goods over `W` members, with value `v g` from the public good. -/
def welfareV (v : ℝ → ℝ) (p W M g : ℝ) : ℝ := v g + (M - p * g) / W

/-- Linear case: a unit of public good is worth one unit to each member. -/
def memberWelfare (p W M g : ℝ) : ℝ := welfareV id p W M g

/-- A mix is feasible if the public good level is nonnegative and affordable. -/
def Feasible (p M g : ℝ) : Prop := 0 ≤ g ∧ p * g ≤ M

/-- `g₀` is the unique welfare-maximising feasible mix. -/
def IsUniqueMax (p W M g₀ : ℝ) : Prop :=
  Feasible p M g₀ ∧ ∀ g, Feasible p M g → g ≠ g₀ → memberWelfare p W M g < memberWelfare p W M g₀

/-- Welfare differences are linear in the public-good level. -/
theorem memberWelfare_sub {p W M : ℝ} (hW : W ≠ 0) (g g' : ℝ) :
    memberWelfare p W M g - memberWelfare p W M g' = (g - g') * (1 - p / W) := by
  unfold memberWelfare welfareV
  simp only [id]
  field_simp
  ring

/-- **All-private is the unique optimum iff a dollar is worth more to a member as private goods.**
For `p, W, M > 0`: `g = 0` is the unique optimal mix iff `1/p < 1/W`. -/
theorem allPrivate_uniqueMax_iff {p W M : ℝ} (hp : 0 < p) (hW : 0 < W) (hM : 0 < M) :
    IsUniqueMax p W M 0 ↔ 1 / p < 1 / W := by
  rw [one_div_lt_one_div hp hW]
  constructor
  · rintro ⟨-, h⟩
    by_contra hle
    push Not at hle
    have hf : Feasible p M (M / p) := ⟨by positivity, by field_simp; exact le_rfl⟩
    have hne : M / p ≠ 0 := by positivity
    have := h _ hf hne
    have hs := memberWelfare_sub (p := p) (M := M) hW.ne' (M / p) 0
    have hc : 0 ≤ 1 - p / W := by rw [sub_nonneg, div_le_one hW]; exact hle
    have : 0 ≤ (M / p - 0) * (1 - p / W) := mul_nonneg (by simp; positivity) hc
    linarith
  · intro hWp
    refine ⟨⟨le_rfl, by simp; exact hM.le⟩, fun g hg hne => ?_⟩
    have hs := memberWelfare_sub (p := p) (M := M) hW.ne' g 0
    have hg0 : 0 < g := lt_of_le_of_ne hg.1 (Ne.symm hne)
    have hc : 1 - p / W < 0 := by rw [sub_neg, one_lt_div hW]; exact hWp
    have : (g - 0) * (1 - p / W) < 0 := mul_neg_of_pos_of_neg (by simpa using hg0) hc
    linarith

/-- **All-public is the unique optimum iff a dollar is worth more to a member as public goods.**
For `p, W, M > 0`: `g = M/p` is the unique optimal mix iff `1/W < 1/p`. -/
theorem allPublic_uniqueMax_iff {p W M : ℝ} (hp : 0 < p) (hW : 0 < W) (hM : 0 < M) :
    IsUniqueMax p W M (M / p) ↔ 1 / W < 1 / p := by
  rw [one_div_lt_one_div hW hp]
  have hf : Feasible p M (M / p) := ⟨by positivity, by field_simp; exact le_rfl⟩
  constructor
  · rintro ⟨-, h⟩
    by_contra hle
    push Not at hle
    have hne : (0 : ℝ) ≠ M / p := (ne_of_lt (by positivity))
    have := h 0 ⟨le_rfl, by simp; exact hM.le⟩ hne
    have hs := memberWelfare_sub (p := p) (M := M) hW.ne' 0 (M / p)
    have hc : 1 - p / W ≤ 0 := by rw [sub_nonpos, le_div_iff₀ hW]; linarith
    have : 0 ≤ (0 - M / p) * (1 - p / W) :=
      mul_nonneg_of_nonpos_of_nonpos (by simp; positivity) hc
    linarith
  · intro hpW
    refine ⟨hf, fun g hg hne => ?_⟩
    have hs := memberWelfare_sub (p := p) (M := M) hW.ne' g (M / p)
    have hgle : g ≤ M / p := by rw [le_div_iff₀ hp, mul_comm]; exact hg.2
    have hglt : g < M / p := lt_of_le_of_ne hgle hne
    have hc : 0 < 1 - p / W := by rw [sub_pos, div_lt_one hW]; exact hpW
    have : (g - M / p) * (1 - p / W) < 0 := mul_neg_of_neg_of_pos (by linarith) hc
    linarith

/-- **At the threshold every mix ties.** When `W = p` all feasible mixes give the same welfare. -/
theorem all_mixes_tie {p M : ℝ} (hp : 0 < p) (g g' : ℝ) :
    memberWelfare p p M g = memberWelfare p p M g' := by
  have := memberWelfare_sub (p := p) (M := M) hp.ne' g g'
  rw [div_self hp.ne', sub_self, mul_zero] at this
  linarith

/-- **Exact switching threshold `W* = p`.** For `p, W, M > 0`, the unique optimal mix spends
share `0` of the budget on public goods when `W < p` and share `1` when `W > p`; at `W = p` there
is no unique optimum. -/
theorem publicShare_threshold {p W M : ℝ} (hp : 0 < p) (hW : 0 < W) (hM : 0 < M) :
    (W < p → IsUniqueMax p W M 0 ∧ p * 0 / M = 0) ∧
    (p < W → IsUniqueMax p W M (M / p) ∧ p * (M / p) / M = 1) ∧
    (W = p → ∀ g₀, ¬ IsUniqueMax p W M g₀) := by
  refine ⟨fun h => ⟨(allPrivate_uniqueMax_iff hp hW hM).2
      ((one_div_lt_one_div hp hW).2 h), by simp⟩,
    fun h => ⟨(allPublic_uniqueMax_iff hp hW hM).2 ((one_div_lt_one_div hW hp).2 h),
      by field_simp⟩, fun h g₀ hu => ?_⟩
  subst h
  obtain ⟨hf, hmax⟩ := hu
  -- another feasible mix exists and ties
  by_cases hg : g₀ = 0
  · subst hg
    have hf' : Feasible W M (M / W) := ⟨by positivity, by field_simp; exact le_rfl⟩
    have := hmax _ hf' (by positivity)
    rw [all_mixes_tie hW (M / W) 0] at this
    exact lt_irrefl _ this
  · have := hmax 0 ⟨le_rfl, by simp; exact hM.le⟩ (Ne.symm hg)
    rw [all_mixes_tie hW 0 g₀] at this
    exact lt_irrefl _ this

/-- **Larger coalitions buy weakly more public goods, for any value function.** Let `v` be any
value of public goods to a member, `p > 0`, `0 < W₁ < W₂`. If `g₁` maximises `welfareV v` over
feasible mixes at coalition size `W₁`, and `g₂` does so at `W₂`, then `g₁ ≤ g₂`. -/
theorem optimal_public_mono (v : ℝ → ℝ) {p M W₁ W₂ g₁ g₂ : ℝ} (hp : 0 < p) (hW₁ : 0 < W₁)
    (h12 : W₁ < W₂) (hg₁ : Feasible p M g₁) (hg₂ : Feasible p M g₂)
    (h₁ : ∀ g, Feasible p M g → welfareV v p W₁ M g ≤ welfareV v p W₁ M g₁)
    (h₂ : ∀ g, Feasible p M g → welfareV v p W₂ M g ≤ welfareV v p W₂ M g₂) : g₁ ≤ g₂ := by
  by_contra hlt
  push Not at hlt
  have a := h₁ g₂ hg₂
  have b := h₂ g₁ hg₁
  unfold welfareV at a b
  have hW₂ : 0 < W₂ := hW₁.trans h12
  have hd : 0 < p * (g₁ - g₂) := mul_pos hp (by linarith)
  have hlt' : p * (g₁ - g₂) / W₂ < p * (g₁ - g₂) / W₁ := div_lt_div_of_pos_left hd hW₁ h12
  have ea : (M - p * g₂) / W₁ - (M - p * g₁) / W₁ = p * (g₁ - g₂) / W₁ := by ring
  have eb : (M - p * g₂) / W₂ - (M - p * g₁) / W₂ = p * (g₁ - g₂) / W₂ := by ring
  linarith

end

end Unification.Anthro.Selectorate.Core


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
