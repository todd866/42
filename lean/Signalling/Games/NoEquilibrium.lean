/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.RandomGames
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic

set_option linter.unusedSectionVars false

/-!
# Random two-player games: the probability of no pure equilibrium tends to `1/e`

Same model as `RandomGames`: in an `N × N` game a draw is a pair of best-reply functions
`r` (the row player's reply to each column) and `c` (the column player's reply to each row),
all `N^N · N^N` draws equally likely. `pNo N` is the fraction of draws with no pure Nash
equilibrium.

* `noNE_iff`: a draw has no pure equilibrium iff `c (r j) ≠ j` for every column `j`.
* `pNo_eq`: exact formula. Writing `load c j = |{i | c i = j}|` for the rows the column player answers with `j`,
  `pNo N = N^{-N} · Σ_c ∏_j (1 − load c j / N)`.
* `pNo_le`: `pNo N ≤ 1/e` for every `N ≥ 1`.
* `pNo_ge`: `pNo N ≥ (1/e) · (1 − (2N − 1)/N²)` for every `N ≥ 1`; the proof uses the exact
  second moment `Σ_c Σ_j (load c j)² = N^N (2N − 1)` (`sum_sq_load`).
* `pNo_tendsto`: so `pNo N → 1/e` as `N → ∞`.

## References
* K. Goldberg, A. J. Goldman & M. Newman, *The probability of an equilibrium point*, J. Res.
  Nat. Bur. Standards 72B (1968), 93–101. [verify]
* M. Dresher, *Probability of a pure equilibrium point in n-person games*, J. Comb. Theory 8
  (1970), 134–145. [verify]
-/

open Finset Filter Topology
open Unification.Signalling.GameTheory.RandomGames

namespace Unification.Signalling.GameTheory.NoEquilibrium

noncomputable section

variable {N : ℕ}

/-- DEFINITION. `|{i | c i = j}|`: the number of rows the column player answers with `j`. -/
def load (c : Fin N → Fin N) (j : Fin N) : ℕ := (univ.filter fun i => c i = j).card

theorem sum_load (c : Fin N → Fin N) : ∑ j, load c j = N := by
  have h := Finset.card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  simp only [card_univ, Fintype.card_fin] at h
  exact h.symm

theorem load_le (c : Fin N → Fin N) (j : Fin N) : load c j ≤ N :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem card_ne (c : Fin N → Fin N) (j : Fin N) :
    (univ.filter fun i => ¬ c i = j).card = N - load c j := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
    (fun i => c i = j)
  simp only [card_univ, Fintype.card_fin] at h
  unfold load
  omega

/-- PROVED. A draw has no pure equilibrium iff the column player's reply to the row player's
reply to `j` is never `j`. -/
theorem noNE_iff (d : Draw (Fin N) (Fin N)) : numNE2 d = 0 ↔ ∀ j, d.2 (d.1 j) ≠ j := by
  rw [numNE2, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h j hj
    exact h (Finset.mem_univ (d.1 j, j)) ⟨rfl, hj⟩
  · rintro h ⟨i, j⟩ _ ⟨h1, h2⟩
    apply h j
    rw [h1]; exact h2

theorem card_noNE :
    (univ.filter fun d : Draw (Fin N) (Fin N) => numNE2 d = 0).card =
      ∑ c : Fin N → Fin N, ∏ j, (N - load c j) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.card_filter]
  have : (univ.filter fun r : Fin N → Fin N => numNE2 (r, c) = 0) =
      Fintype.piFinset fun j => univ.filter fun i => ¬ c i = j := by
    ext r
    rw [Finset.mem_filter, Fintype.mem_piFinset, noNE_iff]
    simp
  rw [this, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ => card_ne c j

/-- DEFINITION. Fraction of draws with no pure equilibrium. -/
def pNo (N : ℕ) : ℝ :=
  ((univ.filter fun d : Draw (Fin N) (Fin N) => numNE2 d = 0).card : ℝ) /
    Fintype.card (Draw (Fin N) (Fin N))

/-- DEFINITION. Conditional probability of no equilibrium given the column player's replies. -/
def P (c : Fin N → Fin N) : ℝ := ∏ j, (1 - (load c j : ℝ) / N)

/-- PROVED (exact formula). `pNo N = N^{-N} Σ_c ∏_j (1 − load c j / N)`. -/
theorem pNo_eq (hN : 0 < N) : pNo N = (∑ c : Fin N → Fin N, P c) / (N : ℝ) ^ N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold pNo
  rw [card_noNE]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hterm : ∀ c : Fin N → Fin N,
      ∏ j, (((N - load c j : ℕ)) : ℝ) = (N : ℝ) ^ N * P c := by
    intro c
    have : ∀ j, (((N - load c j : ℕ)) : ℝ) = (N : ℝ) * (1 - (load c j : ℝ) / N) := by
      intro j; rw [Nat.cast_sub (load_le c j)]; field_simp
    rw [Finset.prod_congr rfl fun j _ => this j, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rfl
  rw [Nat.cast_sum]
  simp only [Nat.cast_prod, hterm]
  rw [← Finset.mul_sum]
  push_cast
  field_simp

theorem one_sub_nonneg (c : Fin N → Fin N) (j : Fin N) (hN : 0 < N) :
    0 ≤ 1 - (load c j : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have : (load c j : ℝ) ≤ N := by exact_mod_cast load_le c j
  rw [sub_nonneg, div_le_one hN']; exact this

theorem prod_exp (c : Fin N → Fin N) (hN : 0 < N) :
    ∏ j, Real.exp (-((load c j : ℝ) / N)) = Real.exp (-1) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← Nat.cast_sum, sum_load,
    div_self hN']

/-- PROVED. Given the column replies, the chance of no equilibrium is at most `1/e`. -/
theorem P_le (hN : 0 < N) (c : Fin N → Fin N) : P c ≤ Real.exp (-1) := by
  rw [← prod_exp c hN]
  exact Finset.prod_le_prod₀ (fun j _ => one_sub_nonneg c j hN)
    (fun j _ => by linarith [Real.add_one_le_exp (-((load c j : ℝ) / N))])

/-- PROVED. `pNo N ≤ 1/e` for every `N ≥ 1`. -/
theorem pNo_le (hN : 0 < N) : pNo N ≤ Real.exp (-1) := by
  have hpos : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  rw [pNo_eq hN, div_le_iff₀ hpos]
  calc ∑ c : Fin N → Fin N, P c ≤ ∑ _c : Fin N → Fin N, Real.exp (-1) :=
        Finset.sum_le_sum fun c _ => P_le hN c
    _ = Real.exp (-1) * (N : ℝ) ^ N := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

theorem exp_mul_le (x : ℝ) (_h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.exp (-x) * (1 - x ^ 2) ≤ 1 - x := by
  have h2 : Real.exp (-x) * (1 + x) ≤ 1 := by
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have : Real.exp (-x) * (1 - x ^ 2) = (1 - x) * (Real.exp (-x) * (1 + x)) := by ring
  rw [this]
  exact mul_le_of_le_one_right (by linarith) h2

theorem one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (y : ι → ℝ)
    (h : ∀ j ∈ s, 0 ≤ y j ∧ y j ≤ 1) : 1 - ∑ j ∈ s, y j ≤ ∏ j ∈ s, (1 - y j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    obtain ⟨h0, h1⟩ := h a (Finset.mem_insert_self _ _)
    have ih' := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hs : 0 ≤ ∑ j ∈ s, y j :=
      Finset.sum_nonneg fun j hj => (h j (Finset.mem_insert_of_mem hj)).1
    have hm := mul_le_mul_of_nonneg_left ih' (by linarith : 0 ≤ 1 - y a)
    nlinarith

/-- PROVED. Given the column replies, the chance of no equilibrium is at least
`(1/e)(1 − Σ_j (load/N)²)`. -/
theorem P_ge (hN : 0 < N) (c : Fin N → Fin N) :
    Real.exp (-1) * (1 - ∑ j, ((load c j : ℝ) / N) ^ 2) ≤ P c := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : ∀ j, 0 ≤ (load c j : ℝ) / N ∧ (load c j : ℝ) / N ≤ 1 := fun j =>
    ⟨by positivity, by linarith [one_sub_nonneg c j hN]⟩
  calc Real.exp (-1) * (1 - ∑ j, ((load c j : ℝ) / N) ^ 2)
      ≤ Real.exp (-1) * ∏ j, (1 - ((load c j : ℝ) / N) ^ 2) :=
        mul_le_mul_of_nonneg_left (one_sub_sum_le_prod _ _ fun j _ =>
          ⟨by positivity, by nlinarith [hx j]⟩) (Real.exp_pos _).le
    _ = ∏ j, (Real.exp (-((load c j : ℝ) / N)) * (1 - ((load c j : ℝ) / N) ^ 2)) := by
        rw [Finset.prod_mul_distrib, prod_exp c hN]
    _ ≤ P c := Finset.prod_le_prod₀
        (fun j _ => mul_nonneg (Real.exp_pos _).le (by nlinarith [hx j]))
        (fun j _ => exp_mul_le _ (hx j).1 (hx j).2)

/-! ### The second moment of the loads -/

theorem update_card {i i' : Fin N} (hii : i ≠ i') (y y' y'' : Fin N) :
    (univ.filter fun c : Fin N → Fin N => c i = y ∧ c i' = y').card =
      (univ.filter fun c : Fin N → Fin N => c i = y ∧ c i' = y'').card := by
  refine Finset.card_bij' (fun c _ => Function.update c i' y'')
    (fun c _ => Function.update c i' y') ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨by rw [Function.update_of_ne hii]; exact hc.1, Function.update_self _ _ _⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨by rw [Function.update_of_ne hii]; exact hc.1, Function.update_self _ _ _⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [Function.update_idem, ← hc.2, Function.update_eq_self]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [Function.update_idem, ← hc.2, Function.update_eq_self]

/-- For distinct rows `i ≠ i'`, `N · #{c | c i' = c i} = N^N`. -/
theorem pair_card {i i' : Fin N} (hii : i ≠ i') :
    N * (univ.filter fun c : Fin N → Fin N => c i' = c i).card = N ^ N := by
  -- For each `y`, `N · #{c i = y ∧ c i' = y} = #{c i = y}`.
  have hy : ∀ y : Fin N, N * (univ.filter fun c : Fin N → Fin N => c i = y ∧ c i' = y).card =
      (univ.filter fun c : Fin N → Fin N => c i = y).card := by
    intro y
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c : Fin N → Fin N => c i')
      (s := univ.filter fun c : Fin N → Fin N => c i = y) (t := univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    simp only [Finset.filter_filter]
    rw [Finset.sum_congr rfl fun y' _ => update_card hii y y' y, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsplit : (univ.filter fun c : Fin N → Fin N => c i' = c i).card =
      ∑ y : Fin N, (univ.filter fun c : Fin N → Fin N => c i = y ∧ c i' = y).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun c : Fin N → Fin N => c i)
      (s := univ.filter fun c : Fin N → Fin N => c i' = c i) (t := univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun y _ => ?_
    congr 1
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.trans h1.symm, h1⟩
  rw [hsplit, Finset.mul_sum, Finset.sum_congr rfl fun y _ => hy y]
  rw [← Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))]
  simp

theorem sum_sq_eq (c : Fin N → Fin N) :
    ∑ j, ((load c j : ℝ)) ^ 2 = ∑ i, ∑ i', (if c i' = c i then (1 : ℝ) else 0) := by
  simp only [load, Finset.natCast_card_filter, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [eq_comm]

/-- PROVED. `Σ_c Σ_j (load c j)² = N^N (2N − 1)`. -/
theorem sum_sq_load (hN : 0 < N) :
    ∑ c : Fin N → Fin N, ∑ j, ((load c j : ℝ)) ^ 2 = (N : ℝ) ^ N * (2 * N - 1) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [sum_sq_eq]
  rw [Finset.sum_comm]
  have hpc : ∀ i i' : Fin N, ∑ c : Fin N → Fin N, (if c i' = c i then (1 : ℝ) else 0) =
      if i' = i then (N : ℝ) ^ N else (N : ℝ) ^ N / N := by
    intro i i'
    rw [← Finset.natCast_card_filter]
    split_ifs with h
    · subst h; simp
    · rw [eq_div_iff hN']
      have := pair_card (Ne.symm h)
      exact_mod_cast (by rw [mul_comm]; exact this : _ = (N ^ N : ℕ))
  have : ∀ i : Fin N, ∑ i', ∑ c : Fin N → Fin N, (if c i' = c i then (1 : ℝ) else 0) =
      (N : ℝ) ^ N + (N - 1) * ((N : ℝ) ^ N / N) := by
    intro i
    rw [Finset.sum_congr rfl fun i' _ => hpc i i']
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
    rw [Finset.filter_eq' univ i]
    simp only [Finset.mem_univ, ite_true, Finset.card_singleton, one_smul, nsmul_eq_mul]
    have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun i' => i' = i)
    rw [Finset.filter_eq' univ i] at hc
    simp only [Finset.mem_univ, ite_true, Finset.card_singleton, card_univ,
      Fintype.card_fin] at hc
    have : ((univ.filter fun i' : Fin N => ¬ i' = i).card : ℝ) = N - 1 := by
      have : (univ.filter fun i' : Fin N => ¬ i' = i).card = N - 1 := by omega
      rw [this, Nat.cast_sub (by omega)]; simp
    rw [this]
  rw [Finset.sum_congr rfl fun i _ => (Finset.sum_comm).trans (this i)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-! ### Bounds and the limit -/

/-- PROVED. `pNo N ≥ (1/e)(1 − (2N − 1)/N²)` for every `N ≥ 1`. -/
theorem pNo_ge (hN : 0 < N) :
    Real.exp (-1) * (1 - (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2) ≤ pNo N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpos : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  rw [pNo_eq hN, le_div_iff₀ hpos]
  have h1 : ∀ c : Fin N → Fin N, Real.exp (-1) * (1 - ∑ j, ((load c j : ℝ) / N) ^ 2) =
      Real.exp (-1) - Real.exp (-1) / (N : ℝ) ^ 2 * ∑ j, ((load c j : ℝ)) ^ 2 := by
    intro c
    simp only [div_pow]
    rw [← Finset.sum_div]
    field_simp
  calc Real.exp (-1) * (1 - (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2) * (N : ℝ) ^ N
      = ∑ c : Fin N → Fin N, Real.exp (-1) * (1 - ∑ j, ((load c j : ℝ) / N) ^ 2) := by
        simp only [h1]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_sq_load hN, Finset.sum_const,
          Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
    _ ≤ ∑ c : Fin N → Fin N, P c := Finset.sum_le_sum fun c _ => P_ge hN c

/-- PROVED. The probability that a random `N × N` two-player game has no pure Nash
equilibrium tends to `1/e`. -/
theorem pNo_tendsto : Tendsto pNo atTop (𝓝 (Real.exp (-1))) := by
  have hsmall : Tendsto (fun N : ℕ => (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      exact div_nonneg (by linarith) (sq_nonneg _)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
  have hlow : Tendsto (fun N : ℕ => Real.exp (-1) * (1 - (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2))
      atTop (𝓝 (Real.exp (-1))) := by
    simpa using (tendsto_const_nhds (x := Real.exp (-1))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hsmall)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact pNo_ge hN
  · filter_upwards [eventually_ge_atTop 1] with N hN
    exact pNo_le hN

end

end Unification.Signalling.GameTheory.NoEquilibrium

#print axioms Unification.Signalling.GameTheory.NoEquilibrium.noNE_iff
#print axioms Unification.Signalling.GameTheory.NoEquilibrium.pNo_eq
#print axioms Unification.Signalling.GameTheory.NoEquilibrium.pNo_le
#print axioms Unification.Signalling.GameTheory.NoEquilibrium.sum_sq_load
#print axioms Unification.Signalling.GameTheory.NoEquilibrium.pNo_ge
#print axioms Unification.Signalling.GameTheory.NoEquilibrium.pNo_tendsto
