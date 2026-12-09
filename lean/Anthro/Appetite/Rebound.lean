/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Restriction and the rebound: adaptive thermogenesis, stylised

Dulloo, Jacquet & Montani (2012, *How dieting makes some fatter: from a perspective of human
body composition autoregulation*, Proceedings of the Nutrition Society 71, 379–389
[verify]); Rosenbaum & Leibel (2010, *Adaptive thermogenesis in humans*, International
Journal of Obesity 34, S47–S55 [verify]).

## Model (DEFINITION)

After a period of restriction ends, the store sits a distance `D > 0` below its equilibrium
`E*`. Write `y = E − E*`, so `y(0) = −D`. Intake feedback pulls the store back at rate
`s > 0` (intake recovers), while expenditure is still lowered by an adaptive saving
`A e^{−λt}` (`A > 0`) that fades at rate `λ > 0`:

`dy/dt = −s y + A e^{−λt}`.

With `c = s − λ` and `Φ_c(t) = (e^{ct} − 1)/c` (`= t` when `c = 0`), the solution is
`y(t) = e^{−st} (−D + A Φ_c(t))` (`traj`, verified by `traj_solves`).

## Main results

* `overshoot_iff` (PROVED): the store ever rises above `E*` iff `λ ≤ s` (the adaptive saving
  fades no faster than intake recovers) or `D (λ − s) < A` (it fades faster, but its
  amplitude is large enough).
* `return_time` (PROVED): when that holds, the store returns to `E*` at exactly
  `t* = log(1 + c D / A) / c` (`= D / A` when `λ = s`), is below `E*` before `t*` and above
  after it. So every return overshoots.
* `no_return` (PROVED): otherwise the store stays below `E*` for ever.
* `overshoot_every_deficit_iff` (PROVED): the rebound overshoots after every deficit `D > 0`
  iff `λ ≤ s`. For a single deficit the exact condition is `overshoot_iff`, which also
  allows `λ > s` with a large enough amplitude.

Here `s` is the store's whole relaxation rate; in `Anthro.Appetite.SetPoint` it is `s + k`.
-/

namespace Anthro.Appetite.Rebound

open Real Set

/-- DEFINITION. `Φ_c(t) = (e^{ct} − 1)/c`, and `t` when `c = 0`. -/
noncomputable def Φ (c t : ℝ) : ℝ := if c = 0 then t else (exp (c * t) - 1) / c

/-- DEFINITION. Deviation from equilibrium after restriction ends. -/
noncomputable def traj (s l D A t : ℝ) : ℝ := exp (-(s * t)) * (-D + A * Φ (s - l) t)

/-- PROVED (helper). `Φ_c` has derivative `e^{ct}`. -/
lemma hasDerivAt_Φ (c t : ℝ) : HasDerivAt (Φ c) (exp (c * t)) t := by
  by_cases hc : c = 0
  · have : Φ c = fun t => t := by funext t; simp [Φ, hc]
    rw [this, hc, zero_mul, exp_zero]; exact hasDerivAt_id t
  · have : Φ c = fun t => (exp (c * t) - 1) / c := by funext t; simp [Φ, hc]
    rw [this]
    have h1 : HasDerivAt (fun t => c * t) (c * 1) t := (hasDerivAt_id' t).const_mul c
    have := ((h1.exp).sub_const 1).div_const c
    convert this using 1
    field_simp

/-- PROVED (helper). `Φ_c` is strictly increasing. -/
lemma Φ_strictMono (c : ℝ) : StrictMono (Φ c) :=
  strictMono_of_deriv_pos fun t => by rw [(hasDerivAt_Φ c t).deriv]; exact exp_pos _

/-- DEFINITION (unfolds `Φ`). `Φ_c(0) = 0`. -/
lemma Φ_zero (c : ℝ) : Φ c 0 = 0 := by simp [Φ]

/-- PROVED. `traj` starts at `−D` and solves `dy/dt = −s y + A e^{−λt}`. -/
theorem traj_solves (s l D A t : ℝ) :
    traj s l D A 0 = -D ∧
      HasDerivAt (traj s l D A) (-s * traj s l D A t + A * exp (-(l * t))) t := by
  constructor
  · simp [traj, Φ_zero]
  · have he : HasDerivAt (fun t => exp (-(s * t))) (exp (-(s * t)) * -(s * 1)) t :=
      ((hasDerivAt_id' t).const_mul s).neg.exp
    have hg : HasDerivAt (fun t => -D + A * Φ (s - l) t) (A * exp ((s - l) * t)) t :=
      ((hasDerivAt_Φ (s - l) t).const_mul A).const_add (-D)
    have := he.mul hg
    unfold traj
    convert this using 1
    have : exp (-(s * t)) * exp ((s - l) * t) = exp (-(l * t)) := by
      rw [← exp_add]; ring_nf
    linear_combination A * this.symm

/-- PROVED (helper). The sign of the deviation: `y(t) > 0 ↔ D < A Φ_c(t)`. -/
lemma traj_pos_iff (s l D A t : ℝ) : 0 < traj s l D A t ↔ D < A * Φ (s - l) t := by
  unfold traj
  rw [mul_pos_iff_of_pos_left (exp_pos _)]
  constructor <;> intro h <;> linarith

/-- PROVED (helper). `y(t) < 0 ↔ A Φ_c(t) < D`. -/
lemma traj_neg_iff (s l D A t : ℝ) : traj s l D A t < 0 ↔ A * Φ (s - l) t < D := by
  unfold traj
  constructor
  · intro h
    by_contra hc; push Not at hc
    have := mul_nonneg (exp_pos (-(s * t))).le (show 0 ≤ -D + A * Φ (s - l) t by linarith)
    linarith
  · intro h; exact mul_neg_of_pos_of_neg (exp_pos _) (by linarith)

/-- PROVED (helper). For `c < 0`, `Φ_c(t) < 1/(−c)`. -/
lemma Φ_lt_of_neg {c : ℝ} (hc : c < 0) (t : ℝ) : Φ c t < 1 / (-c) := by
  simp only [Φ, hc.ne, if_false]
  rw [div_lt_iff_of_neg hc]
  have : 1 / (-c) * c = -1 := by rw [div_mul_eq_mul_div, one_mul, div_neg, div_self hc.ne]
  linarith [exp_pos (c * t)]

/-- DEFINITION. Return time `log(1 + c D/A)/c`, and `D/A` when `c = 0`. -/
noncomputable def tReturn (c D A : ℝ) : ℝ := if c = 0 then D / A else log (1 + c * D / A) / c

/-- PROVED (helper). At the return time, `Φ_c = D/A`. -/
lemma Φ_tReturn {c D A : ℝ} (hq : 0 < 1 + c * D / A) : Φ c (tReturn c D A) = D / A := by
  by_cases hc : c = 0
  · simp [Φ, tReturn, hc]
  · simp only [Φ, tReturn, hc, if_false]
    rw [mul_div_cancel₀ _ hc, exp_log hq]
    field_simp
    ring

/-- PROVED. If `1 + (s − λ) D / A > 0` (with `A, D > 0`), the store returns to `E*` exactly at
`t* = tReturn (s − λ) D A > 0`, is below `E*` before and above `E*` after. -/
theorem return_time {s l D A : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hq : 0 < 1 + (s - l) * D / A) :
    let t₀ := tReturn (s - l) D A
    traj s l D A t₀ = 0 ∧ 0 < t₀ ∧ (∀ t, t < t₀ → traj s l D A t < 0) ∧
      (∀ t, t₀ < t → 0 < traj s l D A t) := by
  intro t₀
  have hΦ := Φ_tReturn hq
  have hAD : A * (D / A) = D := by field_simp
  refine ⟨?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · unfold traj; rw [show t₀ = tReturn (s - l) D A from rfl, hΦ, hAD]; ring
  · by_contra hc; push Not at hc
    have := (Φ_strictMono (s - l)).monotone hc
    rw [hΦ, Φ_zero] at this
    have : 0 < D / A := div_pos hD hA
    linarith
  · rw [traj_neg_iff]
    have := Φ_strictMono (s - l) ht
    rw [hΦ] at this
    calc A * Φ (s - l) t < A * (D / A) := mul_lt_mul_of_pos_left this hA
      _ = D := hAD
  · rw [traj_pos_iff]
    have := Φ_strictMono (s - l) ht
    rw [hΦ] at this
    calc D = A * (D / A) := hAD.symm
      _ < A * Φ (s - l) t := mul_lt_mul_of_pos_left this hA

/-- PROVED. If `1 + (s − λ) D / A ≤ 0`, the store stays below `E*` for ever. -/
theorem no_return {s l D A : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hq : 1 + (s - l) * D / A ≤ 0) (t : ℝ) : traj s l D A t < 0 := by
  have hc : s - l < 0 := by
    by_contra h; push Not at h
    have : 0 ≤ (s - l) * D / A := div_nonneg (mul_nonneg h hD.le) hA.le
    linarith
  rw [traj_neg_iff]
  have h1 := mul_lt_mul_of_pos_left (Φ_lt_of_neg hc t) hA
  have hq' : A + (s - l) * D ≤ 0 := by
    have e : A + (s - l) * D = (1 + (s - l) * D / A) * A := by field_simp
    rw [e]; nlinarith
  have h2 : A * (1 / (-(s - l))) ≤ D := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- PROVED. Overshoot: the store ever rises above `E*` iff `λ ≤ s` or `D (λ − s) < A`. -/
theorem overshoot_iff {s l D A : ℝ} (hA : 0 < A) (hD : 0 < D) :
    (∃ t, 0 ≤ t ∧ 0 < traj s l D A t) ↔ (l ≤ s ∨ D * (l - s) < A) := by
  have hcond : (l ≤ s ∨ D * (l - s) < A) ↔ 0 < 1 + (s - l) * D / A := by
    constructor
    · rintro (h | h)
      · have : 0 ≤ (s - l) * D / A := div_nonneg (mul_nonneg (by linarith) hD.le) hA.le
        linarith
      · have : (s - l) * D / A = -(D * (l - s)) / A := by ring
        rw [this, neg_div, ← sub_eq_add_neg, sub_pos, div_lt_one hA]
        exact h
    · intro h
      by_cases hls : l ≤ s
      · exact Or.inl hls
      · right
        have : (s - l) * D / A = -(D * (l - s)) / A := by ring
        rw [this, neg_div, ← sub_eq_add_neg, sub_pos, div_lt_one hA] at h
        exact h
  rw [hcond]
  constructor
  · rintro ⟨t, -, ht⟩
    by_contra hc; push Not at hc
    have := no_return hA hD hc t
    linarith
  · intro hq
    obtain ⟨-, hpos, -, hafter⟩ := return_time hA hD hq
    exact ⟨tReturn (s - l) D A + 1, by linarith, hafter _ (by linarith)⟩

/-- PROVED. The rebound overshoots after every deficit `D > 0` iff `λ ≤ s`. -/
theorem overshoot_every_deficit_iff {s l A : ℝ} (hA : 0 < A) :
    (∀ D, 0 < D → ∃ t, 0 ≤ t ∧ 0 < traj s l D A t) ↔ l ≤ s := by
  constructor
  · intro h
    by_contra hc; push Not at hc
    have hD : 0 < A / (l - s) := div_pos hA (by linarith)
    rcases (overshoot_iff hA hD).mp (h _ hD) with h1 | h1
    · linarith
    · rw [div_mul_cancel₀ _ (by linarith)] at h1; linarith
  · intro h D hD
    exact (overshoot_iff hA hD).mpr (Or.inl h)

end Anthro.Appetite.Rebound
