/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.EulerLotka

/-!
# A grandmother-hypothesis trade-off in Euler–Lotka form

The grandmother hypothesis (Hawkes, O'Connell, Blurton Jones, Alvarez & Charnov 1998,
*Grandmothering, menopause, and the evolution of human life histories*, PNAS 95, 1336–1339
[verify]) proposes that long post-reproductive survival in humans was favoured because older
women raise the reproduction of their kin. A demographic test of the idea in Euler–Lotka form
is Rogers (1993, *Why menopause?*, Evolutionary Ecology 7, 406–420 [verify]); the stopping-early
form goes back to Williams (1957, *Pleiotropy, natural selection, and the evolution of
senescence*, Evolution 11, 398–411 [verify]).

This module proves two things inside the discrete Euler–Lotka model of `EulerLotka`.

1. `postReproductive_survival_neutral` (PROVED): changing survivorship only at ages with zero
   own fecundity leaves the Euler–Lotka growth rate unchanged. Post-reproductive survival has
   no *direct* demographic value; any selective value must come through kin.
2. `grandmother_tradeoff` (CONDITIONAL): with an inclusive schedule
   `m x - loss x + ρ · gain x` (own births, minus own births forgone, plus births of kin
   attributable to the older woman's help, weighted by relatedness ratio `ρ`), the growth rate
   rises iff the relatedness-weighted gain, discounted at the current growth rate, exceeds the
   discounted loss:
   `∑ₓ loss x · e^{-r(x+1)} < ρ · ∑ₓ gain x · e^{-r(x+1)}`.
   For kin births that are grandchildren and own births that are children, the conventional
   `ρ = (1/4)/(1/2) = 1/2`.

NAMED PREMISE for (2): that the growth rate of this relatedness-weighted schedule measures
the selective value of the trait. This is the approximation of the demographic kin-selection
literature (Hamilton 1966; Charlesworth & Charnov 1981, *Kin selection in age-structured
populations*, J. Theor. Biol. 88, 103–119 [verify]); it is not derived here. The theorem is
the exact consequence of that premise in the Euler–Lotka model; it does not say what the
gains and losses were in any human population.
-/

namespace Anthro.LifeHistory.Grandmother

open Finset Real Anthro.LifeHistory.EulerLotka

noncomputable section

variable {n : ℕ}

/-- PROVED. Direct neutrality of post-reproductive survival. Let own maternity be
survivorship times fecundity, `l x * b x`. If own fecundity is zero from age index `A` on (calendar age `A+1`),
any change of survivorship from `A` on leaves the Euler–Lotka root unchanged. -/
theorem postReproductive_survival_neutral {l l' b : Fin n → ℝ} {A : ℕ}
    (hb : ∀ x : Fin n, A ≤ (x : ℕ) → b x = 0)
    (hl : ∀ x : Fin n, (x : ℕ) < A → l x = l' x)
    {r r' : ℝ} (h' : Admissible (fun x => l' x * b x))
    (hr : lotka (fun x => l x * b x) r = 1) (hr' : lotka (fun x => l' x * b x) r' = 1) :
    r = r' := by
  refine eulerLotka_root_eq_of_eq_on_support (fun x hbx => hl x ?_) h' hr hr'
  by_contra hc
  exact hbx (hb x (not_lt.mp hc))

/-- DEFINITION. Inclusive (relatedness-weighted) schedule: own births `m`, minus own births
forgone `loss`, plus kin births attributable to help `gain`, weighted by relatedness ratio
`ρ` (kin relatedness divided by relatedness to own offspring). -/
def inclusiveSchedule (m loss gain : Fin n → ℝ) (ρ : ℝ) : Fin n → ℝ :=
  fun x => m x - loss x + ρ * gain x

/-- CONDITIONAL (on the named premise in the module doc). Grandmother trade-off: the growth
rate of the inclusive schedule exceeds that of the baseline schedule iff the discounted
relatedness-weighted gain exceeds the discounted loss, discounting at the baseline rate. -/
theorem grandmother_tradeoff {m loss gain : Fin n → ℝ} {ρ : ℝ}
    (h' : Admissible (inclusiveSchedule m loss gain ρ))
    {r r' : ℝ} (hr : lotka m r = 1) (hr' : lotka (inclusiveSchedule m loss gain ρ) r' = 1) :
    r < r' ↔
      ∑ x : Fin n, loss x * exp (-(r * ((x : ℝ) + 1))) <
        ρ * ∑ x : Fin n, gain x * exp (-(r * ((x : ℝ) + 1))) := by
  rw [eulerLotka_root_lt_iff h' hr hr']
  have : ∑ x : Fin n, (inclusiveSchedule m loss gain ρ x - m x) * exp (-(r * ((x : ℝ) + 1)))
      = ρ * ∑ x : Fin n, gain x * exp (-(r * ((x : ℝ) + 1))) -
          ∑ x : Fin n, loss x * exp (-(r * ((x : ℝ) + 1))) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by unfold inclusiveSchedule; ring
  rw [this, sub_pos]

/-- PROVED (corollary). Help with no forgone own births strictly raises the growth rate as
soon as some help is given (`ρ > 0`, gains non-negative and positive at some age). -/
theorem pure_help_raises_growth {m gain : Fin n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : ∀ x, 0 ≤ gain x) (hg' : ∃ x, 0 < gain x)
    (h' : Admissible (inclusiveSchedule m 0 gain ρ))
    {r r' : ℝ} (hr : lotka m r = 1) (hr' : lotka (inclusiveSchedule m 0 gain ρ) r' = 1) :
    r < r' := by
  rw [grandmother_tradeoff h' hr hr']
  simp only [Pi.zero_apply, zero_mul, sum_const_zero]
  obtain ⟨x₀, hx₀⟩ := hg'
  apply mul_pos hρ
  apply sum_pos' (fun x _ => mul_nonneg (hg x) (exp_pos _).le)
  exact ⟨x₀, mem_univ _, mul_pos hx₀ (exp_pos _)⟩

/-- CONDITIONAL (on the named premise in the module doc). Survival-extension trade-off with
survivorship explicit. A woman's inclusive schedule at age index `x` is
`l x * (b x + ρ * h x)`: she contributes only while alive (`l`), through own fecundity `b`
and through kin births `h` attributable to her help, weighted by `ρ`. Help happens only from
age `A` on (`h x = 0` before `A`) and own fecundity is zero from `A` on (for both `b`, `b'`).
A variant extends survivorship from `A` on (`l'`, equal to `l` before `A`) at the price of a
changed fecundity `b'` before `A`. The variant's growth rate is higher iff the fecundity
forgone before `A`, discounted at the baseline rate, is less than the relatedness-weighted
help gained from the extra post-reproductive survival:
`∑ₓ l x (b x - b' x) e^{-r(x+1)} < ρ ∑ₓ (l' x - l x) h x e^{-r(x+1)}`. -/
theorem survival_extension_tradeoff {l l' b b' h : Fin n → ℝ} {ρ : ℝ} {A : ℕ}
    (hb : ∀ x : Fin n, A ≤ (x : ℕ) → b x = 0)
    (hb' : ∀ x : Fin n, A ≤ (x : ℕ) → b' x = 0)
    (hl : ∀ x : Fin n, (x : ℕ) < A → l x = l' x)
    (hh : ∀ x : Fin n, (x : ℕ) < A → h x = 0)
    (h' : Admissible (fun x => l' x * (b' x + ρ * h x)))
    {r r' : ℝ} (hr : lotka (fun x => l x * (b x + ρ * h x)) r = 1)
    (hr' : lotka (fun x => l' x * (b' x + ρ * h x)) r' = 1) :
    r < r' ↔
      ∑ x : Fin n, l x * (b x - b' x) * exp (-(r * ((x : ℝ) + 1))) <
        ρ * ∑ x : Fin n, (l' x - l x) * h x * exp (-(r * ((x : ℝ) + 1))) := by
  rw [eulerLotka_root_lt_iff h' hr hr']
  have hpt : ∀ x : Fin n, l' x * (b' x + ρ * h x) - l x * (b x + ρ * h x) =
      ρ * ((l' x - l x) * h x) - l x * (b x - b' x) := by
    intro x
    by_cases hx : (x : ℕ) < A
    · rw [hl x hx, hh x hx]; ring
    · have hAx : A ≤ (x : ℕ) := not_lt.mp hx
      rw [hb x hAx, hb' x hAx]; ring
  have : ∑ x : Fin n, (l' x * (b' x + ρ * h x) - l x * (b x + ρ * h x)) *
        exp (-(r * ((x : ℝ) + 1)))
      = ρ * ∑ x : Fin n, (l' x - l x) * h x * exp (-(r * ((x : ℝ) + 1))) -
          ∑ x : Fin n, l x * (b x - b' x) * exp (-(r * ((x : ℝ) + 1))) := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by rw [hpt x]; ring
  rw [this, sub_pos]

end

end Anthro.LifeHistory.Grandmother
