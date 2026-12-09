/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.ForceOfSelection

/-!
# Antagonistic pleiotropy: early fecundity against late survival (Williams 1957)

Williams (1957, *Pleiotropy, natural selection, and the evolution of senescence*, Evolution
11, 398–411 [verify]); Hamilton (1966, *The moulding of senescence by natural selection*,
Journal of Theoretical Biology 12, 12–45 [verify]).

## Model (DEFINITION)

Survival probabilities `p` and fecundity `b` by age index, as in
`Anthro.LifeHistory.ForceOfSelection`; survivorship `l x = ∏_{k ≤ x} p k`, net maternity
`m x = l x b x`, root `r`. An allele raises fecundity at index `a₁` by `Δ₁ ≥ 0` and cuts
survival at a later transition `a₂ > a₁` by the proportion `0 ≤ Δ₂ < 1`: `p a₂` becomes
`(1 − Δ₂) p a₂`. An absolute cut `δ` in `p a₂` is the proportion `Δ₂ = δ / p a₂`. The allele
spreads, in this model, iff the mutant schedule has the larger Euler–Lotka root.

## Main results

* `survivorship_scale` (PROVED): scaling `p j` by `s` scales survivorship from `j` on by `s`.
* `mutant_admissible` (PROVED): the mutant schedule is admissible.
* `pleiotropy_iff` (PROVED): the allele raises `r` iff
  `Δ₁ · l(a₁) e^{-r(a₁+1)} > Δ₂ · ∑_{x ≥ a₂} m x e^{-r(x+1)}`.
* `pleiotropy_iff_force` (PROVED): the same with the late weight written as Hamilton's force:
  `Δ₁ · l(a₁) e^{-r(a₁+1)} > Δ₂ · force(a₂) · T`, `T` the generation-time sum.
* `late_cost_free` (PROVED): if the survival cut falls after the last net fecundity, the
  allele spreads iff `Δ₁ l(a₁) > 0`.
-/

namespace Anthro.Ageing.Pleiotropy

open Finset Real Anthro.LifeHistory.EulerLotka Anthro.LifeHistory.ForceOfSelection

noncomputable section

variable {n : ℕ}

/-- PROVED. Scaling the survival probability `p j` by `s` scales survivorship at every index
`x ≥ j` by `s` and leaves earlier survivorship unchanged. -/
theorem survivorship_scale (p : Fin n → ℝ) (j : Fin n) (s : ℝ) (x : Fin n) :
    survivorship (Function.update p j (s * p j)) x =
      if j ≤ x then s * survivorship p x else survivorship p x := by
  unfold survivorship
  split_ifs with hjx
  · have hmem : j ∈ univ.filter (fun k => k ≤ x) := by simp [hjx]
    rw [prod_update_of_mem hmem, sdiff_singleton_eq_erase, ← mul_prod_erase _ _ hmem]
    ring
  · have hmem : j ∉ univ.filter (fun k => k ≤ x) := by simp [hjx]
    exact prod_update_of_notMem hmem _ _

/-- DEFINITION. Mutant net maternity: fecundity `+Δ₁` at `a₁`, survival at `a₂` scaled by
`1 − Δ₂`. -/
def mutant (p b : Fin n → ℝ) (a₁ a₂ : Fin n) (Δ₁ Δ₂ : ℝ) : Fin n → ℝ :=
  fun x => survivorship (Function.update p a₂ ((1 - Δ₂) * p a₂)) x *
    (b x + if x = a₁ then Δ₁ else 0)

/-- PROVED (helper). Pointwise form of the mutant schedule. -/
lemma mutant_apply {p b : Fin n → ℝ} {a₁ a₂ : Fin n} (h12 : a₁ < a₂) (Δ₁ Δ₂ : ℝ) (x : Fin n) :
    mutant p b a₁ a₂ Δ₁ Δ₂ x =
      survivorship p x * b x + (if x = a₁ then Δ₁ * survivorship p x else 0) -
        (if a₂ ≤ x then Δ₂ * (survivorship p x * b x) else 0) := by
  unfold mutant
  rw [survivorship_scale]
  by_cases h2 : a₂ ≤ x
  · have hx : x ≠ a₁ := fun h => absurd (h ▸ h2) (not_le.mpr h12)
    simp only [h2, hx, if_true, if_false]
    ring
  · by_cases hx : x = a₁
    · subst hx; simp only [h2, if_true, if_false]; ring
    · simp only [h2, hx, if_false]; ring

/-- PROVED (helper). Survivorship is non-negative when survival probabilities are. -/
lemma survivorship_nonneg {p : Fin n → ℝ} (hp : ∀ k, 0 ≤ p k) (x : Fin n) :
    0 ≤ survivorship p x :=
  prod_nonneg fun k _ => hp k

/-- PROVED. With `p, b ≥ 0`, `Δ₁ ≥ 0`, `0 ≤ Δ₂ < 1` and admissible resident schedule, the mutant
schedule is admissible. -/
theorem mutant_admissible {p b : Fin n → ℝ} {a₁ a₂ : Fin n} (h12 : a₁ < a₂) {Δ₁ Δ₂ : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hb : ∀ x, 0 ≤ b x) (hΔ₁ : 0 ≤ Δ₁) (hΔ₂0 : 0 ≤ Δ₂) (hΔ₂ : Δ₂ < 1)
    (hm : Admissible (fun x => survivorship p x * b x)) :
    Admissible (mutant p b a₁ a₂ Δ₁ Δ₂) := by
  have hlow : ∀ x, (1 - Δ₂) * (survivorship p x * b x) ≤ mutant p b a₁ a₂ Δ₁ Δ₂ x ∨
      survivorship p x * b x ≤ mutant p b a₁ a₂ Δ₁ Δ₂ x := by
    intro x
    rw [mutant_apply h12]
    have hl := survivorship_nonneg hp x
    have hA : 0 ≤ if x = a₁ then Δ₁ * survivorship p x else 0 := by
      split_ifs; exacts [mul_nonneg hΔ₁ hl, le_rfl]
    by_cases h2 : a₂ ≤ x
    · left; rw [if_pos h2]; linarith
    · right; rw [if_neg h2]; linarith
  have hlow' : ∀ x, (1 - Δ₂) * (survivorship p x * b x) ≤ mutant p b a₁ a₂ Δ₁ Δ₂ x ∧
      0 ≤ mutant p b a₁ a₂ Δ₁ Δ₂ x := by
    intro x
    have hmx : 0 ≤ survivorship p x * b x := mul_nonneg (survivorship_nonneg hp x) (hb x)
    have h1 : 0 ≤ (1 - Δ₂) * (survivorship p x * b x) := mul_nonneg (by linarith) hmx
    have h2 : (1 - Δ₂) * (survivorship p x * b x) ≤ survivorship p x * b x := by
      nlinarith
    rcases hlow x with h | h <;> constructor <;> linarith
  refine ⟨fun x => (hlow' x).2, ?_⟩
  unfold netReproductiveRate
  have := hm.total_pos
  unfold netReproductiveRate at this
  calc 0 < (1 - Δ₂) * ∑ x, survivorship p x * b x := mul_pos (by linarith) this
    _ = ∑ x, (1 - Δ₂) * (survivorship p x * b x) := by rw [mul_sum]
    _ ≤ ∑ x, mutant p b a₁ a₂ Δ₁ Δ₂ x := sum_le_sum fun x _ => (hlow' x).1

/-- PROVED. The allele raises the root iff
`Δ₁ · l(a₁) e^{-r(a₁+1)} > Δ₂ · ∑_{x ≥ a₂} m x e^{-r(x+1)}`, `r` the resident root. -/
theorem pleiotropy_iff {p b : Fin n → ℝ} {a₁ a₂ : Fin n} (h12 : a₁ < a₂) {Δ₁ Δ₂ : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hb : ∀ x, 0 ≤ b x) (hΔ₁ : 0 ≤ Δ₁) (hΔ₂0 : 0 ≤ Δ₂) (hΔ₂ : Δ₂ < 1)
    (hm : Admissible (fun x => survivorship p x * b x)) :
    let m := fun x => survivorship p x * b x
    root m < root (mutant p b a₁ a₂ Δ₁ Δ₂) ↔
      Δ₂ * tailDisc m a₂ (root m) <
        Δ₁ * (survivorship p a₁ * exp (-(root m * ((a₁ : ℝ) + 1)))) := by
  intro m
  rw [root_lt_iff hm (mutant_admissible h12 hp hb hΔ₁ hΔ₂0 hΔ₂ hm)]
  set r := root m
  have e : ∑ x : Fin n, (mutant p b a₁ a₂ Δ₁ Δ₂ x - m x) * exp (-(r * ((x : ℝ) + 1))) =
      Δ₁ * (survivorship p a₁ * exp (-(r * ((a₁ : ℝ) + 1)))) - Δ₂ * tailDisc m a₂ r := by
    unfold tailDisc
    have hpt : ∀ x : Fin n, (mutant p b a₁ a₂ Δ₁ Δ₂ x - m x) * exp (-(r * ((x : ℝ) + 1))) =
        (if x = a₁ then Δ₁ * (survivorship p x * exp (-(r * ((x : ℝ) + 1)))) else 0) -
          Δ₂ * ((if a₂ ≤ x then m x else 0) * exp (-(r * ((x : ℝ) + 1)))) := by
      intro x
      rw [mutant_apply h12]
      show (survivorship p x * b x + _ - _ - survivorship p x * b x) * _ = _
      split_ifs <;> ring
    simp_rw [hpt]
    rw [sum_sub_distrib, sum_ite_eq' univ a₁, ← mul_sum]
    simp
  rw [e, sub_pos]

/-- PROVED. The same condition with the late weight as Hamilton's force:
`Δ₂ · force(a₂) · T < Δ₁ · l(a₁) e^{-r(a₁+1)}`. -/
theorem pleiotropy_iff_force {p b : Fin n → ℝ} {a₁ a₂ : Fin n} (h12 : a₁ < a₂) {Δ₁ Δ₂ : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hb : ∀ x, 0 ≤ b x) (hΔ₁ : 0 ≤ Δ₁) (hΔ₂0 : 0 ≤ Δ₂) (hΔ₂ : Δ₂ < 1)
    (hm : Admissible (fun x => survivorship p x * b x)) :
    let m := fun x => survivorship p x * b x
    root m < root (mutant p b a₁ a₂ Δ₁ Δ₂) ↔
      Δ₂ * (force m a₂ * genTime m (root m)) <
        Δ₁ * (survivorship p a₁ * exp (-(root m * ((a₁ : ℝ) + 1)))) := by
  intro m
  have hT : force m a₂ * genTime m (root m) = tailDisc m a₂ (root m) := by
    unfold force; exact div_mul_cancel₀ _ (genTime_pos hm _).ne'
  rw [hT]
  exact pleiotropy_iff h12 hp hb hΔ₁ hΔ₂0 hΔ₂ hm

/-- PROVED. If the survival cut falls after the last net fecundity, the allele spreads iff
`Δ₁ l(a₁) > 0`. -/
theorem late_cost_free {p b : Fin n → ℝ} {a₁ a₂ : Fin n} (h12 : a₁ < a₂) {Δ₁ Δ₂ : ℝ}
    (hp : ∀ k, 0 ≤ p k) (hb : ∀ x, 0 ≤ b x) (hΔ₁ : 0 ≤ Δ₁) (hΔ₂0 : 0 ≤ Δ₂) (hΔ₂ : Δ₂ < 1)
    (hm : Admissible (fun x => survivorship p x * b x))
    (hz : ∀ x, a₂ ≤ x → survivorship p x * b x = 0) :
    root (fun x => survivorship p x * b x) < root (mutant p b a₁ a₂ Δ₁ Δ₂) ↔
      0 < Δ₁ * survivorship p a₁ := by
  have hpi := pleiotropy_iff h12 hp hb hΔ₁ hΔ₂0 hΔ₂ hm
  dsimp only at hpi
  rw [hpi]
  have h0 : tailDisc (fun x => survivorship p x * b x) a₂
      (root (fun x => survivorship p x * b x)) = 0 := by
    unfold tailDisc
    refine sum_eq_zero fun x _ => ?_
    by_cases hx : a₂ ≤ x
    · rw [if_pos hx]; dsimp only; rw [hz x hx, zero_mul]
    · rw [if_neg hx, zero_mul]
  rw [h0, mul_zero, ← mul_assoc]
  constructor
  · intro h
    by_contra hc
    exact hc (pos_of_mul_pos_left h (exp_pos _).le)
  · intro h; exact mul_pos h (exp_pos _)

end

end Anthro.Ageing.Pleiotropy
