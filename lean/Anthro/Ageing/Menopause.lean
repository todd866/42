/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.Grandmother
import Anthro.LifeHistory.ForceOfSelection

/-!
# Menopause as stopping early to help grandchildren

Williams (1957, *Pleiotropy, natural selection, and the evolution of senescence*, Evolution
11, 398–411 [verify]); Hawkes, O'Connell, Blurton Jones, Alvarez & Charnov (1998,
*Grandmothering, menopause, and the evolution of human life histories*, PNAS 95, 1336–1339
[verify]); Rogers (1993, *Why menopause?*, Evolutionary Ecology 7, 406–420 [verify]).

## Model (DEFINITION)

Own net maternity `m` by age index, admissible, with resident root `r`. A woman who stops own
reproduction at index `A` forgoes `m x` for every `x ≥ A` (`stopLoss`). Her help then adds
grandchild births `g x ≥ 0`. Relatedness to own offspring is `R_o > 0` and to grandchildren
`R_g ≥ 0` (conventionally `1/2` and `1/4`). Her inclusive schedule is
`inclusiveSchedule m (stopLoss m A) g (R_g / R_o)` of `Anthro.LifeHistory.Grandmother`.

NAMED PREMISE (from `Anthro.LifeHistory.Grandmother`): the growth rate of this
relatedness-weighted schedule measures the selective value of stopping. It is the standard
approximation of the demographic kin-selection literature and is not derived here. Results
that rest on it are labelled CONDITIONAL.

## Main results

* `stoppingCost_eq_force` (PROVED): the discounted own births forgone by stopping at `A` are
  exactly `force(A) · T`, Hamilton's force at `A` times the generation-time sum.
* `menopause_iff` (CONDITIONAL): stopping at `A` raises the inclusive growth rate iff
  `R_o · ∑_{x ≥ A} m x e^{-r(x+1)} < R_g · ∑ₓ g x e^{-r(x+1)}`.
* `menopause_iff_force` (CONDITIONAL): equivalently `R_o · force(A) · T < R_g · G`.
* `menopause_half_quarter` (ILLUSTRATION): at `R_o = 1/2`, `R_g = 1/4`, stopping pays iff the
  discounted grandchildren gained exceed twice the discounted own births forgone.
* `later_stop_pays` (CONDITIONAL): if stopping at `A` pays, stopping at any later `A′ ≥ A`
  with at least the same discounted help also pays: the cost falls with the force.
-/

namespace Anthro.Ageing.Menopause

open Finset Real Anthro.LifeHistory.EulerLotka Anthro.LifeHistory.ForceOfSelection
  Anthro.LifeHistory.Grandmother

noncomputable section

variable {n : ℕ}

/-- DEFINITION. Own births forgone by stopping at index `A`. -/
def stopLoss (m : Fin n → ℝ) (A : Fin n) : Fin n → ℝ := fun x => if A ≤ x then m x else 0

/-- DEFINITION. Discounted help: `∑ₓ g x e^{-r(x+1)}`. -/
def helpDisc (g : Fin n → ℝ) (r : ℝ) : ℝ := ∑ x : Fin n, g x * exp (-(r * ((x : ℝ) + 1)))

/-- PROVED. The discounted own births forgone by stopping at `A` equal `force(A) · T`. -/
theorem stoppingCost_eq_force {m : Fin n → ℝ} (hm : Admissible m) (A : Fin n) :
    ∑ x : Fin n, stopLoss m A x * exp (-(root m * ((x : ℝ) + 1))) =
      force m A * genTime m (root m) := by
  unfold force
  rw [div_mul_cancel₀ _ (genTime_pos hm _).ne']
  rfl

/-- PROVED (helper). The inclusive schedule after stopping is admissible when some own
births come before `A`, help is non-negative and `R_g / R_o ≥ 0`. -/
lemma incl_admissible {m g : Fin n → ℝ} (hm : Admissible m) {A : Fin n} {Ro Rg : ℝ}
    (hRo : 0 < Ro) (hRg : 0 ≤ Rg) (hg : ∀ x, 0 ≤ g x) (hpre : ∃ x, x < A ∧ 0 < m x) :
    Admissible (inclusiveSchedule m (stopLoss m A) g (Rg / Ro)) := by
  have hρ : 0 ≤ Rg / Ro := div_nonneg hRg hRo.le
  have hval : ∀ x, inclusiveSchedule m (stopLoss m A) g (Rg / Ro) x =
      (if A ≤ x then 0 else m x) + Rg / Ro * g x := by
    intro x; unfold inclusiveSchedule stopLoss; split_ifs <;> ring
  obtain ⟨x₀, hx₀A, hx₀⟩ := hpre
  refine admissible_of_exists (fun x => ?_) ⟨x₀, ?_⟩
  · rw [hval]
    have := mul_nonneg hρ (hg x)
    split_ifs
    · linarith
    · linarith [hm.nonneg x]
  · rw [hval, if_neg (not_le.mpr hx₀A)]
    linarith [mul_nonneg hρ (hg x₀)]

/-- CONDITIONAL (on the named premise). Stopping at `A` raises the inclusive growth rate iff
`R_o · ∑_{x ≥ A} m x e^{-r(x+1)} < R_g · ∑ₓ g x e^{-r(x+1)}`. -/
theorem menopause_iff {m g : Fin n → ℝ} (hm : Admissible m) {A : Fin n} {Ro Rg : ℝ}
    (hRo : 0 < Ro) (hRg : 0 ≤ Rg) (hg : ∀ x, 0 ≤ g x) (hpre : ∃ x, x < A ∧ 0 < m x) :
    root m < root (inclusiveSchedule m (stopLoss m A) g (Rg / Ro)) ↔
      Ro * tailDisc m A (root m) < Rg * helpDisc g (root m) := by
  have h' := incl_admissible hm hRo hRg hg hpre
  rw [grandmother_tradeoff h' (lotka_root hm) (lotka_root h')]
  have hL : ∑ x : Fin n, stopLoss m A x * exp (-(root m * ((x : ℝ) + 1))) =
      tailDisc m A (root m) := rfl
  rw [hL, ← helpDisc, div_mul_eq_mul_div, lt_div_iff₀ hRo, mul_comm]

/-- CONDITIONAL (on the named premise). The same condition in Hamilton's terms:
`R_o · force(A) · T < R_g · G`. -/
theorem menopause_iff_force {m g : Fin n → ℝ} (hm : Admissible m) {A : Fin n} {Ro Rg : ℝ}
    (hRo : 0 < Ro) (hRg : 0 ≤ Rg) (hg : ∀ x, 0 ≤ g x) (hpre : ∃ x, x < A ∧ 0 < m x) :
    root m < root (inclusiveSchedule m (stopLoss m A) g (Rg / Ro)) ↔
      Ro * (force m A * genTime m (root m)) < Rg * helpDisc g (root m) := by
  rw [menopause_iff hm hRo hRg hg hpre, ← stoppingCost_eq_force hm A]
  rfl

/-- ILLUSTRATION (instance at `R_o = 1/2`, `R_g = 1/4`). Stopping pays iff discounted
grandchildren gained exceed twice the discounted own births forgone. -/
theorem menopause_half_quarter {m g : Fin n → ℝ} (hm : Admissible m) {A : Fin n}
    (hg : ∀ x, 0 ≤ g x) (hpre : ∃ x, x < A ∧ 0 < m x) :
    root m < root (inclusiveSchedule m (stopLoss m A) g ((1 / 4) / (1 / 2))) ↔
      2 * tailDisc m A (root m) < helpDisc g (root m) := by
  rw [menopause_iff hm (by norm_num) (by norm_num) hg hpre]
  constructor <;> intro h <;> linarith

/-- CONDITIONAL (on the named premise). If stopping at `A` with help `g` pays, stopping at
any later `A′ ≥ A` with help `g′` of at least the same discounted value also pays. -/
theorem later_stop_pays {m g g' : Fin n → ℝ} (hm : Admissible m) {A A' : Fin n} (hAA : A ≤ A')
    {Ro Rg : ℝ} (hRo : 0 < Ro) (hRg : 0 ≤ Rg) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, 0 ≤ g' x)
    (hpre : ∃ x, x < A ∧ 0 < m x) (hG : helpDisc g (root m) ≤ helpDisc g' (root m))
    (hpays : root m < root (inclusiveSchedule m (stopLoss m A) g (Rg / Ro))) :
    root m < root (inclusiveSchedule m (stopLoss m A') g' (Rg / Ro)) := by
  have hpre' : ∃ x, x < A' ∧ 0 < m x := by
    obtain ⟨x, hx, hpos⟩ := hpre
    exact ⟨x, lt_of_lt_of_le hx hAA, hpos⟩
  rw [menopause_iff hm hRo hRg hg hpre] at hpays
  rw [menopause_iff hm hRo hRg hg' hpre']
  have h1 := mul_le_mul_of_nonneg_left (tailDisc_antitone hm hAA (root m)) hRo.le
  have h2 := mul_le_mul_of_nonneg_left hG hRg
  linarith

end

end Anthro.Ageing.Menopause
