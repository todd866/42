/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.SocialStructure.NestedLayers
import Mathlib.Data.Nat.Log

/-!
# Constant layer ratios, and why ratio 3 and ratio 4 are different predictions

Two published estimates of the ratio between successive human grouping layers are kept
apart here:

* W.-X. Zhou, D. Sornette, R. A. Hill, R. I. M. Dunbar (2005), *Discrete hierarchical
  organization of social group sizes*, Proceedings of the Royal Society B **272**(1561),
  439–444, doi `10.1098/rspb.2004.2970`. The abstract reports "a preferred scaling ratio
  close to three".
* M. J. Hamilton, B. T. Milne, R. S. Walker, O. Burger, J. H. Brown (2007), *The complex
  structure of hunter–gatherer social networks*, Proceedings of the Royal Society B
  **274**(1622), 2195–2203, doi `10.1098/rspb.2007.0564`. The abstract reports a branching
  ratio near 4 across 1189 groups in 339 hunter-gatherer societies.

They are not merged into one constant. The ratio is always a parameter `r`; `3` and `4` are
two instantiations. Nothing here claims that either dataset fits the model; the theorems say
what a constant ratio would imply, and how far apart the two implications are.

"Ratio" here means the upstream `scalingRatio`: the ratio of mean unit sizes of adjacent
levels, which equals the mean number of child units per parent
(`Unification.Anthro.Nested.scalingRatio_eq_branching_factor`). It is not a claim that every
unit has exactly `r` children. Whether the two papers measure the same quantity is not
asserted here.

## Main results

1. **Constant ratio gives geometric layers** (`meanLayerSize_eq_pow_of_const_ratio`,
   `card_eq_pow_of_const_ratio`, `depth_eq_log_div_log_of_const_ratio`): if every mean
   ratio equals `r`, the mean level-`l` unit has `r ^ l` members, `N = r ^ k`, and
   `k = log N / log r`.
2. **The ratio is forced by size and depth** (`const_ratio_unique`): two constant-ratio
   chains of the same depth `k ≥ 1` on the same population have the same ratio.
3. **No population has both exact ratios** (`exact_coprime_ratios_force_singleton`,
   `no_population_has_exact_ratio_three_and_four`): a population of size `N > 1` cannot
   carry both an exact constant ratio `3` chain and an exact constant ratio `4` chain, at
   any depths, because `3 ^ a = 4 ^ b` forces `a = b = 0`.
4. **Quantitative gap between the two predictions** (`predictedDepth`,
   `predictedDepth_four_lt_three`, `predictedDepth_ratio_three_four`,
   `predictedDepth_gap_strictMono`): at the same `N > 1`, ratio 3 predicts
   `log 4 / log 3` times as many levels as ratio 4, and the gap in levels is strictly
   increasing in `N`. ILLUSTRATION (unfoldings of the definitions, `unfold`/`ring`):
   `predictedDepth_three_sub_four` (the gap is `log N · (1 / log 3 − 1 / log 4)`) and
   `predictedSize_ratio_four_three` (with the same innermost unit size, layer `l` is
   `(4/3) ^ l` times larger under ratio 4).
5. **Society-level comparison and satisfiability** (`depth_ratio_le_three_gt_depth_ratio_ge_four`,
   `depth_eq_predictedDepth`, `twoLevel`, `scalingRatio_twoLevel`, `exact_ratio_witnesses`):
   on one population of `N > 1`, any chain with all ratios `≤ 3` is strictly deeper than any
   chain with all ratios `≥ 4`; for `r > 1` the predicted depth is the depth of every
   constant-ratio-`r` society; exact constant ratios 3 and 4 are each realised (depth one, on 3 and 4
   individuals), so the hypotheses above are not vacuous.
6. **Whole-level depth** (`minDepth`, `minDepth_four_le_three`,
   `minDepth_example_150`): the least whole number of levels whose ratio ceiling `r`
   accommodates `N` is `Nat.clog r N`; ratio 4 never needs more levels than ratio 3, and at
   `N = 150` they need 4 and 5 (ILLUSTRATION).
-/

namespace Unification.Anthro.SocialStructure

noncomputable section

open Finset Unification.Anthro.Nested

variable {ι : Type*} [DecidableEq ι]

section ConstantRatio

/-- A constant mean ratio `r` gives geometric mean layer sizes `r ^ l`. -/
theorem meanLayerSize_eq_pow_of_const_ratio {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {r : ℝ} (hr : ∀ l < k, scalingRatio M l = r) :
    ∀ l ≤ k, meanLayerSize M l = r ^ l := by
  intro l
  induction l with
  | zero => intro _; rw [meanLayerSize_zero hs M, pow_zero]
  | succ l ih =>
    intro hl
    have hlk : l < k := Nat.lt_of_succ_le hl
    have hpos := (meanLayerSize_pos hs M l).ne'
    have h := hr l hlk
    unfold scalingRatio at h
    rw [div_eq_iff hpos] at h
    rw [h, ih hlk.le, pow_succ, mul_comm]

/-- A constant mean ratio `r` over `k` levels forces `N = r ^ k`. -/
theorem card_eq_pow_of_const_ratio {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {r : ℝ} (hr : ∀ l < k, scalingRatio M l = r) :
    (s.card : ℝ) = r ^ k := by
  rw [← meanLayerSize_top hs M, meanLayerSize_eq_pow_of_const_ratio hs M hr k le_rfl]

/-- A constant mean ratio `r > 1` forces exactly `k = log N / log r` levels. -/
theorem depth_eq_log_div_log_of_const_ratio {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {r : ℝ} (hr1 : 1 < r) (hr : ∀ l < k, scalingRatio M l = r) :
    (k : ℝ) = Real.log (s.card : ℝ) / Real.log r := by
  rw [card_eq_pow_of_const_ratio hs M hr, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos hr1).ne']

/-- Size and depth force the ratio: two constant-ratio chains of the same depth `k ≥ 1` on
the same population have the same ratio. -/
theorem const_ratio_unique {s : Finset ι} (hs : s.Nonempty) {k : ℕ} (hk : k ≠ 0)
    (M₁ M₂ : MultilevelSociety s k) {r₁ r₂ : ℝ} (h₁ : ∀ l < k, scalingRatio M₁ l = r₁)
    (h₂ : ∀ l < k, scalingRatio M₂ l = r₂) : r₁ = r₂ := by
  have hr₁ : 0 ≤ r₁ := by
    rw [← h₁ 0 (Nat.pos_of_ne_zero hk)]
    exact le_trans zero_le_one (scalingRatio_ge_one hs M₁ (Nat.pos_of_ne_zero hk))
  have hr₂ : 0 ≤ r₂ := by
    rw [← h₂ 0 (Nat.pos_of_ne_zero hk)]
    exact le_trans zero_le_one (scalingRatio_ge_one hs M₂ (Nat.pos_of_ne_zero hk))
  have := (card_eq_pow_of_const_ratio hs M₁ h₁).symm.trans (card_eq_pow_of_const_ratio hs M₂ h₂)
  exact (pow_left_inj₀ hr₁ hr₂ hk).mp this

end ConstantRatio

section ExactRatiosExclude

/-- If a population carries an exact constant ratio `r₁` chain of depth `a` and an exact
constant ratio `r₂` chain of depth `b`, with `r₁` and `r₂` coprime natural numbers, then the
population has a single member. -/
theorem exact_coprime_ratios_force_singleton {s : Finset ι} (hs : s.Nonempty) {a b r₁ r₂ : ℕ}
    (hcop : Nat.Coprime r₁ r₂) (M₁ : MultilevelSociety s a) (M₂ : MultilevelSociety s b)
    (h₁ : ∀ l < a, scalingRatio M₁ l = r₁) (h₂ : ∀ l < b, scalingRatio M₂ l = r₂) :
    s.card = 1 := by
  have e₁ : s.card = r₁ ^ a := by exact_mod_cast card_eq_pow_of_const_ratio hs M₁ h₁
  have e₂ : s.card = r₂ ^ b := by exact_mod_cast card_eq_pow_of_const_ratio hs M₂ h₂
  have hc : Nat.Coprime (r₁ ^ a) (r₂ ^ b) := Nat.Coprime.pow a b hcop
  rw [← e₁, ← e₂, Nat.coprime_self] at hc
  exact hc

/-- No population of more than one individual carries both an exact constant ratio `3`
chain and an exact constant ratio `4` chain, at any depths. -/
theorem no_population_has_exact_ratio_three_and_four {s : Finset ι} (hs : s.Nonempty)
    {a b : ℕ} (M₃ : MultilevelSociety s a) (M₄ : MultilevelSociety s b)
    (h₃ : ∀ l < a, scalingRatio M₃ l = 3) (h₄ : ∀ l < b, scalingRatio M₄ l = 4) :
    s.card = 1 := by
  have h₃' : ∀ l < a, scalingRatio M₃ l = ((3 : ℕ) : ℝ) := by
    intro l hl; rw [h₃ l hl]; norm_num
  have h₄' : ∀ l < b, scalingRatio M₄ l = ((4 : ℕ) : ℝ) := by
    intro l hl; rw [h₄ l hl]; norm_num
  exact exact_coprime_ratios_force_singleton hs (by norm_num) M₃ M₄ h₃' h₄'

end ExactRatiosExclude

section Predictions

/-- Number of levels predicted for a population of `N` under a constant ratio `r`:
`log N / log r`. DEFINITION. -/
def predictedDepth (r N : ℝ) : ℝ := Real.log N / Real.log r

/-- Mean size of layer `l` predicted under a constant ratio `r` with innermost unit size `c`:
`c · r ^ l`. DEFINITION. -/
def predictedSize (r c : ℝ) (l : ℕ) : ℝ := c * r ^ l

/-- The gap in predicted levels between ratio 3 and ratio 4 at the same `N`. -/
theorem predictedDepth_three_sub_four (N : ℝ) :
    predictedDepth 3 N - predictedDepth 4 N =
      Real.log N * (1 / Real.log 3 - 1 / Real.log 4) := by
  unfold predictedDepth; ring

private lemma log_three_lt_log_four : Real.log 3 < Real.log 4 :=
  Real.log_lt_log (by norm_num) (by norm_num)

private lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

/-- For every `N > 1`, ratio 4 predicts strictly fewer levels than ratio 3. -/
theorem predictedDepth_four_lt_three {N : ℝ} (hN : 1 < N) :
    predictedDepth 4 N < predictedDepth 3 N := by
  unfold predictedDepth
  exact div_lt_div_of_pos_left (Real.log_pos hN) log_three_pos log_three_lt_log_four

/-- The ratio of predicted depths does not depend on `N`: it is `log 4 / log 3`. -/
theorem predictedDepth_ratio_three_four {N : ℝ} (hN : 1 < N) :
    predictedDepth 3 N / predictedDepth 4 N = Real.log 4 / Real.log 3 := by
  unfold predictedDepth
  have h3 := log_three_pos.ne'
  have h4 : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne'
  have hN' : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  field_simp

/-- The gap in predicted levels grows strictly with population size. -/
theorem predictedDepth_gap_strictMono :
    StrictMonoOn (fun N => predictedDepth 3 N - predictedDepth 4 N) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [predictedDepth_three_sub_four]
  have hc : 0 < 1 / Real.log 3 - 1 / Real.log 4 := by
    rw [sub_pos]
    exact one_div_lt_one_div_of_lt log_three_pos log_three_lt_log_four
  exact mul_lt_mul_of_pos_right (Real.log_lt_log hx hxy) hc

/-- With the same innermost unit size `c ≠ 0`, layer `l` under ratio 4 is `(4/3) ^ l` times
its size under ratio 3. -/
theorem predictedSize_ratio_four_three {c : ℝ} (hc : c ≠ 0) (l : ℕ) :
    predictedSize 4 c l / predictedSize 3 c l = (4 / 3 : ℝ) ^ l := by
  unfold predictedSize
  rw [div_pow, mul_div_mul_left _ _ hc]

end Predictions

section SocietyLevel

/-- **Society-level comparison.** On one population of more than one individual, a chain
whose mean ratios are all at most 3 has strictly more levels than a chain whose mean ratios
are all at least 4. -/
theorem depth_ratio_le_three_gt_depth_ratio_ge_four {s : Finset ι} (hs : s.Nonempty)
    (hN : 1 < s.card) {a b : ℕ} (M₃ : MultilevelSociety s a) (M₄ : MultilevelSociety s b)
    (h₃ : ∀ l < a, scalingRatio M₃ l ≤ 3) (h₄ : ∀ l < b, 4 ≤ scalingRatio M₄ l) : b < a := by
  have hN' : (1 : ℝ) < s.card := by exact_mod_cast hN
  have ha := depth_ge_log_of_scalingRatio_le hs M₃ (by norm_num) h₃
  have hb := depth_le_log_of_le_scalingRatio hs M₄ (by norm_num) h₄
  have hlt : Real.log (s.card : ℝ) / Real.log 4 < Real.log (s.card : ℝ) / Real.log 3 :=
    predictedDepth_four_lt_three hN'
  exact_mod_cast lt_of_le_of_lt hb (lt_of_lt_of_le hlt ha)

/-- For `r > 1`, `predictedDepth r N` is the depth of every constant-ratio-`r` society of
size `N`. -/
theorem depth_eq_predictedDepth {s : Finset ι} (hs : s.Nonempty) {k : ℕ}
    (M : MultilevelSociety s k) {r : ℝ} (hr1 : 1 < r) (hr : ∀ l < k, scalingRatio M l = r) :
    (k : ℝ) = predictedDepth r (s.card : ℝ) :=
  depth_eq_log_div_log_of_const_ratio hs M hr1 hr

/-- The two-level society on `s`: individuals, then the whole population. DEFINITION. -/
def twoLevel (s : Finset ι) : MultilevelSociety s 1 where
  level l := if l = 0 then ⊥ else ⊤
  bot_eq := ite_eq_left rfl
  top_eq := ite_eq_right one_ne_zero
  mono l hl := by
    obtain rfl : l = 0 := Nat.lt_one_iff.mp hl
    simp

/-- The two-level society's only ratio is the population size. -/
theorem scalingRatio_twoLevel {s : Finset ι} (hs : s.Nonempty) :
    scalingRatio (twoLevel s) 0 = s.card := by
  unfold scalingRatio
  rw [meanLayerSize_top (k := 1) hs, meanLayerSize_zero hs, div_one]

/-- ILLUSTRATION (the constant-ratio hypotheses are satisfiable): three individuals carry an
exact ratio-3 chain and four individuals an exact ratio-4 chain, each of depth one. -/
theorem exact_ratio_witnesses :
    (∀ l < 1, scalingRatio (twoLevel (Finset.univ : Finset (Fin 3))) l = 3) ∧
      (∀ l < 1, scalingRatio (twoLevel (Finset.univ : Finset (Fin 4))) l = 4) := by
  constructor
  · intro l hl
    obtain rfl : l = 0 := Nat.lt_one_iff.mp hl
    rw [scalingRatio_twoLevel Finset.univ_nonempty]
    simp
  · intro l hl
    obtain rfl : l = 0 := Nat.lt_one_iff.mp hl
    rw [scalingRatio_twoLevel Finset.univ_nonempty]
    simp

end SocietyLevel

section WholeLevels

/-- Least whole number of levels `k` with `N ≤ r ^ k`: the depth a ratio ceiling `r` forces
on a population of `N` (compare `card_le_pow_of_branching`). DEFINITION. -/
def minDepth (r N : ℕ) : ℕ := Nat.clog r N

/-- `minDepth r N` is the least `k` with `N ≤ r ^ k` (Mathlib's `Nat.clog_le_iff_le_pow`). -/
theorem minDepth_spec {r : ℕ} (hr : 1 < r) (N k : ℕ) : N ≤ r ^ k ↔ minDepth r N ≤ k :=
  (Nat.clog_le_iff_le_pow hr).symm

/-- Ratio 4 never forces more whole levels than ratio 3. -/
theorem minDepth_four_le_three (N : ℕ) : minDepth 4 N ≤ minDepth 3 N :=
  Nat.clog_anti_left (by norm_num) (by norm_num)

/-- ILLUSTRATION at `N = 150`: ratio 3 needs 5 whole levels, ratio 4 needs 4. -/
theorem minDepth_example_150 : minDepth 3 150 = 5 ∧ minDepth 4 150 = 4 := by
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact (minDepth_spec (by norm_num) 150 5).mp (by norm_num)
  · by_contra h
    push Not at h
    have := (minDepth_spec (by norm_num : 1 < 3) 150 4).mpr (by omega)
    norm_num at this
  · exact (minDepth_spec (by norm_num) 150 4).mp (by norm_num)
  · by_contra h
    push Not at h
    have := (minDepth_spec (by norm_num : 1 < 4) 150 3).mpr (by omega)
    norm_num at this

end WholeLevels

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
