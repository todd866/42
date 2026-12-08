/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lanchester's laws of combat between two groups

Two groups of fighters, sizes `x t` and `y t`. Each member of `x` removes `a` members of `y`
per unit time and each member of `y` removes `b` members of `x`
(F. W. Lanchester (1916), *Aircraft in Warfare: The Dawn of the Fourth Arm*, Constable,
London [verify edition]).

* **Square law** (aimed fire, everyone engaged): `x' = -b·y`, `y' = -a·x`.
* **Linear law** (one-on-one encounters, losses proportional to contacts): `x' = -b·x·y`,
  `y' = -a·x·y`.

The functions `x`, `y` are any solutions (given as `HasDerivAt` hypotheses at every time); no
existence theorem for the ODE is used. Fighters are individuals; a group is the set of them.

## Main results

1. **Square-law invariant** (`square_law_invariant`): `a·x² - b·y²` is constant.
2. **Square-law survivors** (`square_law_survivors`): when `y` is eliminated with `x ≥ 0`,
   `x = √(x₀² - (b/a)·y₀²)`.
3. **Square-law winner** (`square_law_never_annihilated`, `square_law_winner`): if
   `a·x₀² > b·y₀²` then `x` never reaches zero, and (with `x₀, y₀ > 0`) `y` is eliminated at a
   finite time `T ≥ 0` with `x` positive throughout `[0, T]` and `√(x₀² - (b/a)·y₀²)` left.
4. **Group size enters squared** (`square_law_equal_quality`): with equal effectiveness the
   larger group wins and keeps `√(x₀² - y₀²)`; matching a group `k` times larger needs `k²`
   times the effectiveness (`square_law_size_vs_quality`).
5. **Linear law** (`linear_law_invariant`, `linear_law_survivors`,
   `linear_law_never_annihilated`, `linear_law_limit`): `a·x - b·y` is constant; if `y` is
   eliminated, `x = x₀ - (b/a)·y₀`; if `a·x₀ > b·y₀`, `x` stays above `x₀ - (b/a)y₀ > 0`
   while `y ≥ 0`; if `y → 0`, then `x → x₀ - (b/a)·y₀`. Under the linear law elimination is
   only approached as time goes on; that `y → 0` is not proved here.
-/

namespace Unification.Anthro.Power

noncomputable section

open Filter Topology Set

section Square

variable {a b : ℝ} {x y : ℝ → ℝ}

/-- **Square-law invariant.** -/
theorem square_law_invariant (hx : ∀ t, HasDerivAt x (-b * y t) t)
    (hy : ∀ t, HasDerivAt y (-a * x t) t) (t : ℝ) :
    a * x t ^ 2 - b * y t ^ 2 = a * x 0 ^ 2 - b * y 0 ^ 2 := by
  let F : ℝ → ℝ := fun t => a * x t ^ 2 - b * y t ^ 2
  have hF : ∀ t, HasDerivAt F 0 t := by
    intro t
    have h := (((hx t).pow 2).const_mul a).sub (((hy t).pow 2).const_mul b)
    convert h using 1
    push_cast
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) t 0

/-- **Square-law survivors.** If `y` is eliminated at time `T` with `x T ≥ 0`, then
`x T = √(x₀² - (b/a)·y₀²)`. -/
theorem square_law_survivors (ha : 0 < a) (hx : ∀ t, HasDerivAt x (-b * y t) t)
    (hy : ∀ t, HasDerivAt y (-a * x t) t) {T : ℝ} (hyT : y T = 0) (hxT : 0 ≤ x T) :
    x T = Real.sqrt (x 0 ^ 2 - b / a * y 0 ^ 2) := by
  have h := square_law_invariant hx hy T
  rw [hyT] at h
  have hsq : x T ^ 2 = x 0 ^ 2 - b / a * y 0 ^ 2 := by
    field_simp
    linarith
  rw [← hsq, Real.sqrt_sq hxT]

/-- **The stronger side is never annihilated.** If `a·x₀² > b·y₀²` and `a, b ≥ 0`, then at every
time `x t² ≥ x₀² - (b/a)·y₀² > 0`; in particular `x t ≠ 0`. -/
theorem square_law_never_annihilated (ha : 0 < a) (hb : 0 ≤ b)
    (hx : ∀ t, HasDerivAt x (-b * y t) t) (hy : ∀ t, HasDerivAt y (-a * x t) t)
    (hwin : b * y 0 ^ 2 < a * x 0 ^ 2) (t : ℝ) :
    0 < x 0 ^ 2 - b / a * y 0 ^ 2 ∧ x 0 ^ 2 - b / a * y 0 ^ 2 ≤ x t ^ 2 ∧ x t ≠ 0 := by
  have h := square_law_invariant hx hy t
  have hk : 0 < x 0 ^ 2 - b / a * y 0 ^ 2 := by
    rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ ha]; linarith
  have hle : x 0 ^ 2 - b / a * y 0 ^ 2 ≤ x t ^ 2 := by
    rw [div_mul_eq_mul_div, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ ha]
    nlinarith [mul_nonneg hb (sq_nonneg (y t))]
  refine ⟨hk, hle, fun h0 => ?_⟩
  rw [h0] at hle
  linarith

/-- **Square-law winner.** With `a, b > 0`, `x₀, y₀ > 0` and `a·x₀² > b·y₀²`, there is a time
`T ≥ 0` at which `y` is eliminated, `x` is positive on `[0, T]`, and
`x T = √(x₀² - (b/a)·y₀²)`. -/
theorem square_law_winner (ha : 0 < a) (hb : 0 < b) (hx : ∀ t, HasDerivAt x (-b * y t) t)
    (hy : ∀ t, HasDerivAt y (-a * x t) t) (hx0 : 0 < x 0) (hy0 : 0 < y 0)
    (hwin : b * y 0 ^ 2 < a * x 0 ^ 2) :
    ∃ T, 0 ≤ T ∧ y T = 0 ∧ (∀ t ∈ Icc 0 T, 0 < x t) ∧
      x T = Real.sqrt (x 0 ^ 2 - b / a * y 0 ^ 2) := by
  set k := x 0 ^ 2 - b / a * y 0 ^ 2 with hk_def
  have hna := square_law_never_annihilated ha hb.le hx hy hwin
  have hk : 0 < k := (hna 0).1
  have hxc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have hyc : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  -- `x` stays positive for `t ≥ 0`
  have hxpos : ∀ t, 0 ≤ t → 0 < x t := by
    intro t ht
    by_contra hneg
    push Not at hneg
    have hmem : (0 : ℝ) ∈ Icc (x t) (x 0) := ⟨hneg, hx0.le⟩
    obtain ⟨c, -, hc⟩ := intermediate_value_Icc' ht hxc.continuousOn hmem
    exact (hna c).2.2 hc
  -- and at least `√k`
  have hxge : ∀ t, 0 ≤ t → Real.sqrt k ≤ x t := by
    intro t ht
    rw [← Real.sqrt_sq (hxpos t ht).le]
    exact Real.sqrt_le_sqrt (hna t).2.1
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk
  -- `y t + a √k t` is antitone on `[0, ∞)`
  let g : ℝ → ℝ := fun t => y t + a * Real.sqrt k * t
  have hg : ∀ t, HasDerivAt g (-a * x t + a * Real.sqrt k) t := by
    intro t
    exact ((hy t).add ((hasDerivAt_id' t).const_mul (a * Real.sqrt k))).congr_deriv (by ring)
  have hganti : AntitoneOn g (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (hyc.add (continuous_const.mul continuous_id)).continuousOn
    · exact fun t _ => (hg t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hg t).deriv]
      have := hxge t (le_of_lt ht)
      nlinarith
  set T₁ := y 0 / (a * Real.sqrt k) with hT₁
  have hT₁pos : 0 < T₁ := div_pos hy0 (mul_pos ha hsk)
  have hyT₁ : y T₁ ≤ 0 := by
    have h := hganti (Set.mem_Ici.mpr le_rfl) (le_of_lt hT₁pos : (0 : ℝ) ≤ T₁) hT₁pos.le
    simp only [g, mul_zero, add_zero] at h
    have : a * Real.sqrt k * T₁ = y 0 := by
      rw [hT₁]; field_simp
    linarith
  obtain ⟨T, hTmem, hyT⟩ := intermediate_value_Icc' hT₁pos.le hyc.continuousOn
    (⟨hyT₁, hy0.le⟩ : (0 : ℝ) ∈ Icc (y T₁) (y 0))
  refine ⟨T, hTmem.1, hyT, fun t ht => hxpos t ht.1, ?_⟩
  exact square_law_survivors ha hx hy hyT (hxpos T hTmem.1).le

/-- **Equal quality: size decides.** With `a = b > 0` and `x₀, y₀ > 0`, if `x₀ > y₀` then `y` is
eliminated at a finite time with `√(x₀² - y₀²)` of `x` left. -/
theorem square_law_equal_quality (ha : 0 < a) (hx : ∀ t, HasDerivAt x (-a * y t) t)
    (hy : ∀ t, HasDerivAt y (-a * x t) t) (hy0 : 0 < y 0) (hxy : y 0 < x 0) :
    ∃ T, 0 ≤ T ∧ y T = 0 ∧ x T = Real.sqrt (x 0 ^ 2 - y 0 ^ 2) := by
  have hsq : y 0 ^ 2 < x 0 ^ 2 := by nlinarith
  obtain ⟨T, hT, hyT, -, hxT⟩ := square_law_winner ha ha hx hy (by linarith) hy0
    (mul_lt_mul_of_pos_left hsq ha)
  refine ⟨T, hT, hyT, ?_⟩
  rw [hxT, div_self ha.ne', one_mul]

/-- **Size versus quality.** Against a group `k > 0` times larger (`y₀ = k·x₀`, `x₀ ≠ 0`), the
square-law winning condition `a·x₀² > b·y₀²` holds iff `a > k²·b`. -/
theorem square_law_size_vs_quality {k x₀ : ℝ} (hx₀ : x₀ ≠ 0) :
    b * (k * x₀) ^ 2 < a * x₀ ^ 2 ↔ k ^ 2 * b < a := by
  have : 0 < x₀ ^ 2 := by positivity
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

end Square

section Linear

variable {a b : ℝ} {x y : ℝ → ℝ}

/-- **Linear-law invariant.** -/
theorem linear_law_invariant (hx : ∀ t, HasDerivAt x (-b * x t * y t) t)
    (hy : ∀ t, HasDerivAt y (-a * x t * y t) t) (t : ℝ) :
    a * x t - b * y t = a * x 0 - b * y 0 := by
  let F : ℝ → ℝ := fun t => a * x t - b * y t
  have hF : ∀ t, HasDerivAt F 0 t := by
    intro t
    have h := ((hx t).const_mul a).sub ((hy t).const_mul b)
    convert h using 1
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hF t).differentiableAt)
    (fun t => (hF t).deriv) t 0

/-- **Linear-law survivors.** If `y` is eliminated at time `T`, `x T = x₀ - (b/a)·y₀`. -/
theorem linear_law_survivors (ha : 0 < a) (hx : ∀ t, HasDerivAt x (-b * x t * y t) t)
    (hy : ∀ t, HasDerivAt y (-a * x t * y t) t) {T : ℝ} (hyT : y T = 0) :
    x T = x 0 - b / a * y 0 := by
  have h := linear_law_invariant hx hy T
  rw [hyT] at h
  field_simp
  linarith

/-- **Linear law: the stronger side stays above its survivor level.** If `a·x₀ > b·y₀`
(`a > 0`, `b ≥ 0`), then whenever `y t ≥ 0`, `x t ≥ x₀ - (b/a)·y₀ > 0`. -/
theorem linear_law_never_annihilated (ha : 0 < a) (hb : 0 ≤ b)
    (hx : ∀ t, HasDerivAt x (-b * x t * y t) t) (hy : ∀ t, HasDerivAt y (-a * x t * y t) t)
    (hwin : b * y 0 < a * x 0) {t : ℝ} (hyt : 0 ≤ y t) :
    0 < x 0 - b / a * y 0 ∧ x 0 - b / a * y 0 ≤ x t := by
  have h := linear_law_invariant hx hy t
  constructor
  · rw [sub_pos, div_mul_eq_mul_div, div_lt_iff₀ ha]; linarith
  · rw [div_mul_eq_mul_div, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ ha]
    nlinarith [mul_nonneg hb hyt]

/-- **Linear law in the limit.** If `y t → 0` as `t → ∞`, then `x t → x₀ - (b/a)·y₀`. -/
theorem linear_law_limit (ha : 0 < a) (hx : ∀ t, HasDerivAt x (-b * x t * y t) t)
    (hy : ∀ t, HasDerivAt y (-a * x t * y t) t) (hlim : Tendsto y atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (x 0 - b / a * y 0)) := by
  have hx_eq : ∀ t, x t = (a * x 0 - b * y 0 + b * y t) / a := by
    intro t
    have h := linear_law_invariant hx hy t
    field_simp
    linarith
  have : Tendsto (fun t => (a * x 0 - b * y 0 + b * y t) / a) atTop
      (𝓝 ((a * x 0 - b * y 0 + b * 0) / a)) :=
    ((hlim.const_mul b).const_add _).div_const a
  have hval : (a * x 0 - b * y 0 + b * 0) / a = x 0 - b / a * y 0 := by
    rw [mul_zero, add_zero]
    field_simp
  rw [hval] at this
  exact this.congr fun t => (hx_eq t).symm

end Linear

end

end Unification.Anthro.Power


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
