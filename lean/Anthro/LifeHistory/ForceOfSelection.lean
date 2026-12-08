/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.LifeHistory.EulerLotka
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Hamilton's force of selection and antagonistic pleiotropy

Discrete age structure as in `EulerLotka`: index `x : Fin n` stands for age `x + 1`, and the
net-maternity schedule is `m x = l x * b x`, survivorship times fecundity. Survivorship is
built from survival probabilities, `l x = ∏_{k ≤ x} p k` (`survivorship`). The Euler–Lotka
root of an admissible schedule is `root m`.

## Main results

* `hasDerivAt_root_perturb` (BRIDGE: Hamilton 1966, *The moulding of senescence by natural
  selection*, J. Theor. Biol. 12, 12–45 [verify]). Multiply survivorship at all ages from
  index `j` on by `e^h` (equivalently, by `survivorship_update`, multiply the survival
  probability `p j` by `e^h`). The Euler–Lotka root is differentiable in `h` at `h = 0`, with
  derivative
  `force m j = (∑_{x ≥ j} m x e^{-r(x+1)}) / (∑ₓ (x+1) m x e^{-r(x+1)})`,
  the discounted net fecundity from index `j` on divided by the generation-time sum. Proved by
  inverting `h = log((1 - A(r))/B(r))`, with explicit continuity of the root; no
  implicit-function theorem is assumed.
* `force_antitone`, `force_eq_zero_of`, `force_pos_iff` (PROVED): the force is non-increasing
  in age, zero from the first index after which no net fecundity remains, and positive exactly
  while some remains.
* `pleiotropy_survival_iff` (PROVED): a mutation multiplying survival at transition `j` by
  `e^{h₁}` and at a later transition `k` by `e^{-h₂}` raises `r` iff
  `(e^{h₁} - 1) ∑_{j ≤ x < k} m x e^{-r(x+1)} + (e^{h₁-h₂} - 1) ∑_{x ≥ k} m x e^{-r(x+1)} > 0`.
  `medawar_survival` (PROVED): with equal and opposite log effects (`h₁ = h₂ = h > 0`) the
  root never falls, whatever `r`: the late cost is discounted by the smaller force.
* `fecundity_change_iff`, `fecundityWeight_antitone`, `medawar_fecundity` (PROVED): a change
  `db` in fecundity raises `r` iff `∑ₓ l x db x e^{-r(x+1)} > 0`; for `r ≥ 0` and survival
  probabilities in `[0, 1]` the weight `l x e^{-r(x+1)}` is non-increasing in age, so an early
  fecundity gain `β` and a later loss `γ < β` raise `r` (Medawar 1952; Williams 1957 [verify]).
-/

namespace Anthro.LifeHistory.ForceOfSelection

open Finset Real Filter Topology Anthro.LifeHistory.EulerLotka

noncomputable section

variable {n : ℕ}

open scoped Classical in
/-- DEFINITION. The Euler–Lotka root of a schedule (its unique root when admissible). -/
def root (m : Fin n → ℝ) : ℝ :=
  if h : Admissible m then Classical.choose (eulerLotka_existsUnique h).exists else 0

lemma lotka_root {m : Fin n → ℝ} (h : Admissible m) : lotka m (root m) = 1 := by
  unfold root
  rw [dite_cond_eq_true (eq_true h)]
  exact Classical.choose_spec (eulerLotka_existsUnique h).exists

lemma root_eq {m : Fin n → ℝ} (h : Admissible m) {r : ℝ} (hr : lotka m r = 1) :
    root m = r :=
  (lotka_strictAnti h).injective ((lotka_root h).trans hr.symm)

lemma admissible_of_exists {m : Fin n → ℝ} (h0 : ∀ x, 0 ≤ m x) (hx : ∃ x, 0 < m x) :
    Admissible m := by
  refine ⟨h0, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hx
  unfold netReproductiveRate
  exact lt_of_lt_of_le hx₀ (single_le_sum (fun x _ => h0 x) (mem_univ x₀))

/-- PROVED. Comparison of roots, strict form. -/
theorem root_lt_iff {m m' : Fin n → ℝ} (hm : Admissible m) (hm' : Admissible m') :
    root m < root m' ↔
      0 < ∑ x : Fin n, (m' x - m x) * exp (-(root m * ((x : ℝ) + 1))) :=
  eulerLotka_root_lt_iff hm' (lotka_root hm) (lotka_root hm')

/-- PROVED. Comparison of roots, weak form. -/
theorem root_le_iff {m m' : Fin n → ℝ} (hm : Admissible m) (hm' : Admissible m') :
    root m ≤ root m' ↔
      0 ≤ ∑ x : Fin n, (m' x - m x) * exp (-(root m * ((x : ℝ) + 1))) := by
  have hdiff : ∑ x : Fin n, (m' x - m x) * exp (-(root m * ((x : ℝ) + 1))) =
      lotka m' (root m) - lotka m (root m) := by
    unfold lotka
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [hdiff, lotka_root hm, sub_nonneg, ← lotka_root hm']
  exact (lotka_strictAnti hm').le_iff_ge.symm

/-! ## Survival perturbations -/

/-- DEFINITION. Survivorship to index `x` from survival probabilities: `∏_{k ≤ x} p k`. -/
def survivorship (p : Fin n → ℝ) (x : Fin n) : ℝ :=
  ∏ k ∈ univ.filter (fun k => k ≤ x), p k

/-- DEFINITION. Multiply the schedule from index `j` on by `e^h`. -/
def perturb (m : Fin n → ℝ) (j : Fin n) (h : ℝ) : Fin n → ℝ :=
  fun x => if j ≤ x then exp h * m x else m x

/-- PROVED. Multiplying the survival probability `p j` by `e^h` multiplies survivorship at
every index `x ≥ j` by `e^h` and leaves earlier survivorship unchanged. -/
theorem survivorship_update (p : Fin n → ℝ) (j : Fin n) (h : ℝ) (x : Fin n) :
    survivorship (Function.update p j (exp h * p j)) x =
      if j ≤ x then exp h * survivorship p x else survivorship p x := by
  unfold survivorship
  split_ifs with hjx
  · have hmem : j ∈ univ.filter (fun k => k ≤ x) := by simp [hjx]
    rw [prod_update_of_mem hmem, sdiff_singleton_eq_erase, ← mul_prod_erase _ _ hmem]
    ring
  · have hmem : j ∉ univ.filter (fun k => k ≤ x) := by simp [hjx]
    exact prod_update_of_notMem hmem _ _

/-- PROVED. The survival perturbation acts on net maternity `l · b` as `perturb`. -/
theorem perturb_survival (p b : Fin n → ℝ) (j : Fin n) (h : ℝ) :
    (fun x => survivorship (Function.update p j (exp h * p j)) x * b x) =
      perturb (fun x => survivorship p x * b x) j h := by
  funext x
  rw [survivorship_update]
  unfold perturb
  split_ifs <;> ring

lemma perturb_zero (m : Fin n → ℝ) (j : Fin n) : perturb m j 0 = m := by
  funext x; simp [perturb]

lemma admissible_perturb {m : Fin n → ℝ} (hm : Admissible m) (j : Fin n) (h : ℝ) :
    Admissible (perturb m j h) := by
  obtain ⟨x₀, hx₀⟩ := hm.exists_pos
  refine admissible_of_exists (fun x => ?_) ⟨x₀, ?_⟩
  · unfold perturb; split_ifs
    · exact mul_nonneg (exp_pos h).le (hm.nonneg x)
    · exact hm.nonneg x
  · unfold perturb; split_ifs
    · exact mul_pos (exp_pos h) hx₀
    · exact hx₀

/-- DEFINITION. Discounted net fecundity before index `j`. -/
def early (m : Fin n → ℝ) (j : Fin n) (r : ℝ) : ℝ :=
  ∑ x : Fin n, (if j ≤ x then 0 else m x) * exp (-(r * ((x : ℝ) + 1)))

/-- DEFINITION. Discounted net fecundity from index `j` on. -/
def tailDisc (m : Fin n → ℝ) (j : Fin n) (r : ℝ) : ℝ :=
  ∑ x : Fin n, (if j ≤ x then m x else 0) * exp (-(r * ((x : ℝ) + 1)))

/-- DEFINITION. Generation-time sum `∑ₓ (x+1) m x e^{-r(x+1)}` (minus the derivative of the
Euler–Lotka function in `r`). -/
def genTime (m : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ x : Fin n, ((x : ℝ) + 1) * m x * exp (-(r * ((x : ℝ) + 1)))

/-- DEFINITION. Hamilton's force of selection on survival at transition `j`:
`tailDisc / genTime` at the Euler–Lotka root. -/
def force (m : Fin n → ℝ) (j : Fin n) : ℝ :=
  tailDisc m j (root m) / genTime m (root m)

lemma lotka_split (m : Fin n → ℝ) (j : Fin n) (r : ℝ) :
    lotka m r = early m j r + tailDisc m j r := by
  unfold lotka early tailDisc
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split_ifs <;> ring

lemma lotka_perturb (m : Fin n → ℝ) (j : Fin n) (h r : ℝ) :
    lotka (perturb m j h) r = early m j r + exp h * tailDisc m j r := by
  unfold lotka early tailDisc perturb
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by split_ifs <;> ring

/-- DEFINITION. Derivative in `r` of a weighted discounted sum. -/
def dW (c : Fin n → ℝ) (r : ℝ) : ℝ :=
  ∑ x : Fin n, -(((x : ℝ) + 1) * c x * exp (-(r * ((x : ℝ) + 1))))

lemma hasDerivAt_weighted (c : Fin n → ℝ) (r : ℝ) :
    HasDerivAt (fun r => ∑ x : Fin n, c x * exp (-(r * ((x : ℝ) + 1)))) (dW c r) r := by
  unfold dW
  refine HasDerivAt.fun_sum fun x _ => ?_
  have h1 : HasDerivAt (fun y : ℝ => -(y * ((x : ℝ) + 1))) (-((x : ℝ) + 1)) r :=
    (hasDerivAt_mul_const ((x : ℝ) + 1)).neg
  have h2 := h1.exp.const_mul (c x)
  convert h2 using 1
  ring

lemma genTime_pos {m : Fin n → ℝ} (hm : Admissible m) (r : ℝ) : 0 < genTime m r := by
  obtain ⟨x₀, hx₀⟩ := hm.exists_pos
  unfold genTime
  apply sum_pos' (fun x _ => by
    have : (0 : ℝ) ≤ (x : ℝ) + 1 := by positivity
    exact mul_nonneg (mul_nonneg this (hm.nonneg x)) (exp_pos _).le)
  exact ⟨x₀, mem_univ _, mul_pos (mul_pos (by positivity) hx₀) (exp_pos _)⟩

lemma tailDisc_nonneg {m : Fin n → ℝ} (hm : Admissible m) (j : Fin n) (r : ℝ) :
    0 ≤ tailDisc m j r :=
  sum_nonneg fun x _ => mul_nonneg (by split_ifs; exacts [hm.nonneg x, le_rfl]) (exp_pos _).le

/-- PROVED. The force of selection is zero from an index after which net fecundity is zero
(in particular after the last reproductive age, when `m = l · b` and `b` is zero there). -/
theorem force_eq_zero_of {m : Fin n → ℝ} {j : Fin n} (hz : ∀ x, j ≤ x → m x = 0) :
    force m j = 0 := by
  unfold force tailDisc
  have : ∀ x ∈ (univ : Finset (Fin n)),
      (if j ≤ x then m x else 0) * exp (-(root m * ((x : ℝ) + 1))) = 0 := by
    intro x _
    by_cases hx : j ≤ x
    · rw [if_pos hx, hz x hx, zero_mul]
    · rw [if_neg hx, zero_mul]
  rw [sum_eq_zero this, zero_div]

/-- BRIDGE (Hamilton 1966). Sensitivity of the Euler–Lotka root to log survival at
transition `j`: `d r / d h` at `h = 0` equals `force m j`. -/
theorem hasDerivAt_root_perturb {m : Fin n → ℝ} (hm : Admissible m) (j : Fin n) :
    HasDerivAt (fun h => root (perturb m j h)) (force m j) 0 := by
  by_cases ht : ∃ x, j ≤ x ∧ 0 < m x
  · obtain ⟨x₀, hjx₀, hx₀⟩ := ht
    set ρ : ℝ → ℝ := fun h => root (perturb m j h) with hρ
    have hρ0 : ρ 0 = root m := by simp only [ρ, perturb_zero]
    have hB : ∀ r, 0 < tailDisc m j r := fun r => by
      unfold tailDisc
      apply sum_pos' (fun x _ => mul_nonneg (by split_ifs; exacts [hm.nonneg x, le_rfl])
        (exp_pos _).le)
      exact ⟨x₀, mem_univ _, by rw [if_pos hjx₀]; exact mul_pos hx₀ (exp_pos _)⟩
    have hroot : ∀ h, early m j (ρ h) + exp h * tailDisc m j (ρ h) = 1 := fun h => by
      rw [← lotka_perturb]; exact lotka_root (admissible_perturb hm j h)
    have hfg : ∀ h, (fun r => log ((1 - early m j r) / tailDisc m j r)) (ρ h) = h := fun h => by
      have : (1 - early m j (ρ h)) / tailDisc m j (ρ h) = exp h := by
        rw [div_eq_iff (hB _).ne']; linarith [hroot h]
      simp only [this, log_exp]
    -- derivative of the inverse map at ρ 0
    set r₀ := ρ 0
    have hE : HasDerivAt (early m j) (dW (fun x => if j ≤ x then 0 else m x) r₀) r₀ :=
      hasDerivAt_weighted _ r₀
    have hT : HasDerivAt (tailDisc m j) (dW (fun x => if j ≤ x then m x else 0) r₀) r₀ :=
      hasDerivAt_weighted _ r₀
    have hq := ((hasDerivAt_const r₀ (1 : ℝ)).sub hE).div hT (hB r₀).ne'
    have h1E : 1 - early m j r₀ = tailDisc m j r₀ := by
      have := hroot 0
      rw [exp_zero, one_mul] at this
      linarith
    have hne : (1 - early m j r₀) / tailDisc m j r₀ ≠ 0 := by
      rw [h1E, div_self (hB r₀).ne']; exact one_ne_zero
    have hl := hq.log hne
    have hsum : dW (fun x => if j ≤ x then 0 else m x) r₀ +
        dW (fun x => if j ≤ x then m x else 0) r₀ = -genTime m r₀ := by
      unfold dW genTime
      rw [← sum_add_distrib, ← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by dsimp only; split_ifs <;> ring
    have hψ' : HasDerivAt (fun r => log ((1 - early m j r) / tailDisc m j r))
        (genTime m r₀ / tailDisc m j r₀) r₀ := by
      refine hl.congr_deriv ?_
      have hBr := (hB r₀).ne'
      have e1 : (((fun _ => (1 : ℝ)) - early m j : ℝ → ℝ)) r₀ = tailDisc m j r₀ := by
        simp only [Pi.sub_apply]; exact h1E
      have e2 : ((((fun _ => (1 : ℝ)) - early m j : ℝ → ℝ) / tailDisc m j : ℝ → ℝ)) r₀ = 1 := by
        simp only [Pi.div_apply, Pi.sub_apply]; rw [h1E, div_self hBr]
      rw [e1, e2, div_one]
      generalize dW (fun x => if j ≤ x then 0 else m x) r₀ = a at hsum ⊢
      generalize dW (fun x => if j ≤ x then m x else 0) r₀ = b at hsum ⊢
      generalize tailDisc m j r₀ = B at hBr ⊢
      have hG : genTime m r₀ = -(a + b) := by linarith
      rw [hG]
      field_simp
      ring
    have hcont : ContinuousAt ρ 0 := by
      rw [ContinuousAt, tendsto_order]
      constructor
      · intro a' ha'
        have h1 : 1 < early m j a' + exp 0 * tailDisc m j a' := by
          rw [← lotka_perturb, ← lotka_root (admissible_perturb hm j 0)]
          exact lotka_strictAnti (admissible_perturb hm j 0) ha'
        have hc : Continuous fun h => early m j a' + exp h * tailDisc m j a' := by fun_prop
        filter_upwards [(hc.tendsto 0).eventually (lt_mem_nhds h1)] with h hh
        by_contra hle
        push Not at hle
        have := (lotka_strictAnti (admissible_perturb hm j h)).antitone hle
        rw [lotka_root (admissible_perturb hm j h), lotka_perturb] at this
        linarith
      · intro a' ha'
        have h1 : early m j a' + exp 0 * tailDisc m j a' < 1 := by
          rw [← lotka_perturb, ← lotka_root (admissible_perturb hm j 0)]
          exact lotka_strictAnti (admissible_perturb hm j 0) ha'
        have hc : Continuous fun h => early m j a' + exp h * tailDisc m j a' := by fun_prop
        filter_upwards [(hc.tendsto 0).eventually (gt_mem_nhds h1)] with h hh
        by_contra hle
        push Not at hle
        have := (lotka_strictAnti (admissible_perturb hm j h)).antitone hle
        rw [lotka_root (admissible_perturb hm j h), lotka_perturb] at this
        linarith
    have hfinal := HasDerivAt.of_local_left_inverse (f := fun r => log ((1 - early m j r) /
        tailDisc m j r)) hcont hψ'
      (div_ne_zero (genTime_pos hm r₀).ne' (hB r₀).ne') (Eventually.of_forall hfg)
    convert hfinal using 1
    unfold force
    rw [inv_div, hρ0]
  · push Not at ht
    have hz : ∀ x, j ≤ x → m x = 0 := fun x hx =>
      le_antisymm (ht x hx) (hm.nonneg x)
    have hconst : (fun h => root (perturb m j h)) = fun _ => root m := by
      funext h
      congr 1
      funext x
      unfold perturb
      split_ifs with hx
      · rw [hz x hx, mul_zero]
      · rfl
    rw [hconst, force_eq_zero_of hz]
    exact hasDerivAt_const _ _

/-- PROVED. The same derivative stated for survival probabilities: multiplying `p j` by
`e^h` changes the root at rate `force (l · b) j`. -/
theorem hasDerivAt_root_survival (p b : Fin n → ℝ) (j : Fin n)
    (hm : Admissible (fun x => survivorship p x * b x)) :
    HasDerivAt (fun h => root (fun x => survivorship (Function.update p j (exp h * p j)) x * b x))
      (force (fun x => survivorship p x * b x) j) 0 := by
  simp_rw [perturb_survival]
  exact hasDerivAt_root_perturb hm j

lemma tailDisc_antitone {m : Fin n → ℝ} (hm : Admissible m) {j k : Fin n} (hjk : j ≤ k)
    (r : ℝ) : tailDisc m k r ≤ tailDisc m j r := by
  unfold tailDisc
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  by_cases hk : k ≤ x
  · rw [if_pos hk, if_pos (hjk.trans hk)]
  · rw [if_neg hk]; split_ifs; exacts [hm.nonneg x, le_rfl]

/-- PROVED. The force of selection is non-increasing in age. -/
theorem force_antitone {m : Fin n → ℝ} (hm : Admissible m) {j k : Fin n} (hjk : j ≤ k) :
    force m k ≤ force m j :=
  div_le_div_of_nonneg_right (tailDisc_antitone hm hjk _) (genTime_pos hm _).le

/-- PROVED. The force is positive iff some net fecundity remains from index `j` on. -/
theorem force_pos_iff {m : Fin n → ℝ} (hm : Admissible m) (j : Fin n) :
    0 < force m j ↔ ∃ x, j ≤ x ∧ 0 < m x := by
  constructor
  · intro hf
    by_contra hc
    push Not at hc
    have := force_eq_zero_of (fun x hx => le_antisymm (hc x hx) (hm.nonneg x))
    linarith
  · rintro ⟨x₀, hjx₀, hx₀⟩
    refine div_pos ?_ (genTime_pos hm _)
    unfold tailDisc
    apply sum_pos' (fun x _ => mul_nonneg (by split_ifs; exacts [hm.nonneg x, le_rfl])
      (exp_pos _).le)
    exact ⟨x₀, mem_univ _, by rw [if_pos hjx₀]; exact mul_pos hx₀ (exp_pos _)⟩

/-! ## Antagonistic pleiotropy -/

/-- DEFINITION. A survival pleiotropy: log survival raised by `h₁` at transition `j`,
lowered by `h₂` at transition `k`. -/
def pleio (m : Fin n → ℝ) (j k : Fin n) (h₁ h₂ : ℝ) : Fin n → ℝ :=
  perturb (perturb m j h₁) k (-h₂)

/-- PROVED. Exact weighted inequality for survival pleiotropy (`j ≤ k`): the root rises iff
`(e^{h₁} - 1) ∑_{j ≤ x < k} m x e^{-r(x+1)} + (e^{h₁ - h₂} - 1) ∑_{x ≥ k} m x e^{-r(x+1)} > 0`,
with `r` the original root. -/
theorem pleiotropy_survival_iff {m : Fin n → ℝ} (hm : Admissible m) {j k : Fin n}
    (hjk : j ≤ k) (h₁ h₂ : ℝ) :
    root m < root (pleio m j k h₁ h₂) ↔
      0 < (exp h₁ - 1) * ∑ x : Fin n, (if j ≤ x ∧ ¬ k ≤ x then m x else 0) *
            exp (-(root m * ((x : ℝ) + 1))) +
        (exp (h₁ - h₂) - 1) * tailDisc m k (root m) := by
  have hadm : Admissible (pleio m j k h₁ h₂) :=
    admissible_perturb (admissible_perturb hm j h₁) k (-h₂)
  rw [root_lt_iff hm hadm]
  unfold tailDisc
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  apply iff_of_eq
  congr 1
  refine sum_congr rfl fun x _ => ?_
  unfold pleio perturb
  rw [sub_eq_add_neg h₁ h₂, exp_add]
  by_cases hk : k ≤ x
  · have hj : j ≤ x := hjk.trans hk
    simp only [hk, hj, if_true, not_true_eq_false, and_false, if_false]
    ring
  · by_cases hj : j ≤ x
    · simp only [hk, hj, if_true, if_false, not_false_eq_true, and_self]
      ring
    · simp only [hk, hj, if_false, false_and]
      ring

/-- PROVED (Medawar's argument, survival form). Equal and opposite log-survival effects,
beneficial early (`j`) and harmful late (`k ≥ j`), never lower the root, at any growth
rate; they raise it strictly iff some net fecundity falls in `[j, k)`. -/
theorem medawar_survival {m : Fin n → ℝ} (hm : Admissible m) {j k : Fin n} (hjk : j ≤ k)
    {h : ℝ} (hh : 0 < h) :
    root m ≤ root (pleio m j k h h) ∧
      (root m < root (pleio m j k h h) ↔ ∃ x, j ≤ x ∧ ¬ k ≤ x ∧ 0 < m x) := by
  have hadm : Admissible (pleio m j k h h) :=
    admissible_perturb (admissible_perturb hm j h) k (-h)
  have hS : 0 ≤ ∑ x : Fin n, (if j ≤ x ∧ ¬ k ≤ x then m x else 0) *
      exp (-(root m * ((x : ℝ) + 1))) :=
    sum_nonneg fun x _ => mul_nonneg (by split_ifs; exacts [hm.nonneg x, le_rfl])
      (exp_pos _).le
  have he : 0 < exp h - 1 := by linarith [add_one_lt_exp hh.ne']
  have hiff := pleiotropy_survival_iff hm hjk h h
  rw [sub_self, exp_zero, sub_self, zero_mul, add_zero] at hiff
  refine ⟨?_, ?_⟩
  · rcases (mul_nonneg he.le hS).lt_or_eq with hlt | heq
    · exact (hiff.mpr hlt).le
    · -- equal case: the sum vanishes, and the schedules agree up to a null change
      have h0 : ∑ x : Fin n, (pleio m j k h h x - m x) * exp (-(root m * ((x : ℝ) + 1))) =
          (exp h - 1) * ∑ x : Fin n, (if j ≤ x ∧ ¬ k ≤ x then m x else 0) *
            exp (-(root m * ((x : ℝ) + 1))) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        unfold pleio perturb
        by_cases hk : k ≤ x
        · have hj : j ≤ x := hjk.trans hk
          simp only [hk, hj, if_true, not_true_eq_false, and_false, if_false]
          rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero]
          ring
        · by_cases hj : j ≤ x
          · simp only [hk, hj, if_true, if_false, not_false_eq_true, and_self]
            ring
          · simp only [hk, hj, if_false, false_and]
            ring
      exact (root_le_iff hm hadm).mpr (by rw [h0]; exact mul_nonneg he.le hS)
  · rw [hiff]
    constructor
    · intro hpos
      by_contra hc
      push Not at hc
      have : ∑ x : Fin n, (if j ≤ x ∧ ¬ k ≤ x then m x else 0) *
          exp (-(root m * ((x : ℝ) + 1))) = 0 :=
        sum_eq_zero fun x _ => by
          split_ifs with hx
          · rw [le_antisymm (hc x hx.1 (not_le.mp hx.2)) (hm.nonneg x), zero_mul]
          · rw [zero_mul]
      rw [this, mul_zero] at hpos
      exact lt_irrefl _ hpos
    · rintro ⟨x₀, hj, hk, hx₀⟩
      refine mul_pos he (sum_pos' (fun x _ => mul_nonneg
        (by split_ifs; exacts [hm.nonneg x, le_rfl]) (exp_pos _).le) ⟨x₀, mem_univ _, ?_⟩)
      rw [if_pos ⟨hj, hk⟩]
      exact mul_pos hx₀ (exp_pos _)

/-- PROVED. A change `db` in age-specific fecundity raises the root iff
`∑ₓ l x db x e^{-r(x+1)} > 0`, `r` the original root. -/
theorem fecundity_change_iff {l b db : Fin n → ℝ}
    (hm : Admissible (fun x => l x * b x)) (hm' : Admissible (fun x => l x * (b x + db x))) :
    root (fun x => l x * b x) < root (fun x => l x * (b x + db x)) ↔
      0 < ∑ x : Fin n, l x * db x * exp (-(root (fun x => l x * b x) * ((x : ℝ) + 1))) := by
  rw [root_lt_iff hm hm']
  apply iff_of_eq
  congr 1
  exact sum_congr rfl fun x _ => by ring

lemma survivorship_antitone {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    {x y : Fin n} (hxy : x ≤ y) : survivorship p y ≤ survivorship p x := by
  unfold survivorship
  have hsub : univ.filter (fun k => k ≤ x) ⊆ univ.filter (fun k => k ≤ y) := by
    intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact hk.trans hxy
  rw [← prod_sdiff hsub]
  have h1 : ∏ k ∈ univ.filter (fun k => k ≤ y) \ univ.filter (fun k => k ≤ x), p k ≤ 1 :=
    prod_le_one₀ (fun k _ => hp0 k) (fun k _ => hp1 k)
  have h2 : 0 ≤ ∏ k ∈ univ.filter (fun k => k ≤ x), p k := prod_nonneg fun k _ => hp0 k
  nlinarith

/-- PROVED. For `r ≥ 0` and survival probabilities in `[0, 1]`, the weight
`l x e^{-r(x+1)}` on a fecundity change at index `x` is non-increasing in age. -/
theorem fecundityWeight_antitone {p : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) {x y : Fin n} (hxy : x ≤ y) :
    survivorship p y * exp (-(r * ((y : ℝ) + 1))) ≤
      survivorship p x * exp (-(r * ((x : ℝ) + 1))) := by
  have hl := survivorship_antitone hp0 hp1 hxy
  have hl0 : 0 ≤ survivorship p y := prod_nonneg fun k _ => hp0 k
  have hxy' : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy
  have he : exp (-(r * ((y : ℝ) + 1))) ≤ exp (-(r * ((x : ℝ) + 1))) :=
    exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul hl he (exp_pos _).le (le_trans hl0 hl)

/-- PROVED (Medawar 1952; Williams 1957 [verify], fecundity form). With a non-negative
growth rate and survival probabilities in `[0, 1]`, a mutation raising fecundity by `β` at
index `a` and lowering it by `γ` at a later index `k`, with `0 ≤ γ < β` and positive
survivorship to `a`, raises the root. -/
theorem medawar_fecundity {p b : Fin n → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1)
    {a k : Fin n} (hak : a ≤ k) {β γ : ℝ} (hγ : 0 ≤ γ) (hβγ : γ < β)
    (hla : 0 < survivorship p a)
    (hm : Admissible (fun x => survivorship p x * b x))
    (hm' : Admissible (fun x => survivorship p x *
      (b x + ((if x = a then β else 0) - (if x = k then γ else 0)))))
    (hr : 0 ≤ root (fun x => survivorship p x * b x)) :
    root (fun x => survivorship p x * b x) <
      root (fun x => survivorship p x *
        (b x + ((if x = a then β else 0) - (if x = k then γ else 0)))) := by
  rw [fecundity_change_iff hm hm']
  set r := root (fun x => survivorship p x * b x)
  have hsplit : ∑ x : Fin n, survivorship p x *
        ((if x = a then β else 0) - (if x = k then γ else 0)) * exp (-(r * ((x : ℝ) + 1))) =
      β * (survivorship p a * exp (-(r * ((a : ℝ) + 1)))) -
        γ * (survivorship p k * exp (-(r * ((k : ℝ) + 1)))) := by
    have e : ∀ x : Fin n, survivorship p x *
          ((if x = a then β else 0) - (if x = k then γ else 0)) * exp (-(r * ((x : ℝ) + 1))) =
        (if x = a then β * (survivorship p x * exp (-(r * ((x : ℝ) + 1)))) else 0) -
          (if x = k then γ * (survivorship p x * exp (-(r * ((x : ℝ) + 1)))) else 0) := by
      intro x; split_ifs <;> ring
    simp_rw [e]
    rw [sum_sub_distrib, sum_ite_eq' univ a, sum_ite_eq' univ k]
    simp
  rw [hsplit]
  have hw := fecundityWeight_antitone hp0 hp1 hr hak
  have hwa : 0 < survivorship p a * exp (-(r * ((a : ℝ) + 1))) := mul_pos hla (exp_pos _)
  nlinarith

end

end Anthro.LifeHistory.ForceOfSelection
