/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Commons.MultiplicativeLuck

/-!
# The Gini coefficient on a finite population

For wealth `x : Fin N → ℝ` with total `T = ∑ x i > 0`,
`Gini x = (∑ i, ∑ j, |x i - x j|) / (2·N·T)` (half the relative mean absolute difference;
C. Gini (1912), *Variabilità e mutabilità* [verify]).

Classical properties, re-proved here:

* `gini_smul`: scale invariance.
* `gini_nonneg`, `gini_le_one`: `0 ≤ Gini ≤ 1` for nonnegative wealth.
* `gini_eq_zero_iff`: `Gini = 0` iff everyone has the same wealth.
* `gini_transfer_lt`: **transfer principle** (H. Dalton (1920), "The measurement of the
  inequality of incomes", *Economic Journal* 30(119):348–361, doi 10.2307/2223525; often also
  credited to Pigou [verify]). Moving `δ > 0` from a richer person
  `k` to a poorer person `l` without reversing their order (`x l + δ ≤ x k - δ`) strictly
  lowers the Gini coefficient.

New here:

* `gini_le_of_floor`: if everyone holds at least `m`, `Gini ≤ 1 - N·m/T`.
* `pooled_gini_le`: under the pooling rule of `MultiplicativeLuck` with rate `τ ∈ (0, 1]`, for
  every sequence of positive factors, the Gini coefficient after one or more periods is at most
  `1 - τ`.

The exact Gini of a stationary distribution of the random pooled model is not computed.
-/

namespace Unification.Anthro.Commons.Gini

open Finset Unification.Anthro.Commons.MultiplicativeLuck

noncomputable section

variable {N : ℕ}

/-- Sum of absolute differences over all ordered pairs. -/
def absDiffSum (x : Fin N → ℝ) : ℝ := ∑ i, ∑ j, |x i - x j|

/-- The Gini coefficient. -/
def gini (x : Fin N → ℝ) : ℝ := absDiffSum x / (2 * N * ∑ i, x i)

/-- **Scale invariance.** -/
theorem gini_smul {c : ℝ} (hc : 0 < c) (x : Fin N → ℝ) : gini (fun i => c * x i) = gini x := by
  unfold gini absDiffSum
  simp_rw [← mul_sub, abs_mul, abs_of_pos hc, ← mul_sum]
  by_cases h : (N : ℝ) * ∑ i, x i = 0
  · have h' : 2 * (N : ℝ) * (c * ∑ i, x i) = 0 := by linear_combination 2 * c * h
    have h'' : 2 * (N : ℝ) * ∑ i, x i = 0 := by linear_combination 2 * h
    rw [h', h'', div_zero, div_zero]
  · rw [show 2 * (N : ℝ) * (c * ∑ i, x i) = c * (2 * N * ∑ i, x i) by ring,
      mul_div_mul_left _ _ hc.ne']

theorem absDiffSum_nonneg (x : Fin N → ℝ) : 0 ≤ absDiffSum x :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- `Gini ≥ 0` for nonnegative wealth. -/
theorem gini_nonneg {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ gini x :=
  div_nonneg (absDiffSum_nonneg x)
    (mul_nonneg (by positivity) (sum_nonneg fun i _ => hx i))

/-- **Floor bound.** If every `x i ≥ m` and `T > 0`, then `Gini ≤ 1 - N·m/T`. -/
theorem gini_le_of_floor {x : Fin N → ℝ} {m : ℝ} (hm : ∀ i, m ≤ x i)
    (hT : 0 < ∑ i, x i) : gini x ≤ 1 - N * m / ∑ i, x i := by
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hT
    · exact_mod_cast h
  have hpair : ∀ i j, |x i - x j| ≤ (x i - m) + (x j - m) := by
    intro i j
    have := hm i; have := hm j
    rw [abs_le]; constructor <;> linarith
  have hD : absDiffSum x ≤ 2 * N * (∑ i, x i - N * m) := by
    unfold absDiffSum
    calc ∑ i, ∑ j, |x i - x j| ≤ ∑ i : Fin N, ∑ j : Fin N, ((x i - m) + (x j - m)) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hpair i j
      _ = 2 * N * (∑ i, x i - N * m) := by
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_sum, sum_sub_distrib]
          ring
  unfold gini
  rw [div_le_iff₀ (by positivity)]
  have : (1 - N * m / ∑ i, x i) * (2 * N * ∑ i, x i) = 2 * N * (∑ i, x i - N * m) := by
    field_simp
  linarith

/-- `Gini ≤ 1` for nonnegative wealth with positive total. -/
theorem gini_le_one {x : Fin N → ℝ} (hx : ∀ i, 0 ≤ x i) (hT : 0 < ∑ i, x i) : gini x ≤ 1 := by
  have := gini_le_of_floor (m := 0) hx hT
  simpa using this

/-- **`Gini = 0` iff wealth is equal** (positive total). -/
theorem gini_eq_zero_iff {x : Fin N → ℝ} (hT : 0 < ∑ i, x i) :
    gini x = 0 ↔ ∀ i j, x i = x j := by
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hT
    · exact_mod_cast h
  unfold gini
  rw [div_eq_zero_iff, or_iff_left (by positivity)]
  unfold absDiffSum
  rw [sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _]
  constructor
  · intro h i j
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 (h i (mem_univ _)) j
      (mem_univ _)
    exact sub_eq_zero.1 (abs_eq_zero.1 this)
  · intro h i _
    exact sum_eq_zero fun j _ => by rw [h i j, sub_self, abs_zero]

/-! ## Transfer principle -/

/-- Moving `δ` from `k` to `l`. -/
def transfer (x : Fin N → ℝ) (k l : Fin N) (δ : ℝ) (i : Fin N) : ℝ :=
  if i = k then x k - δ else if i = l then x l + δ else x i

/-- One-point inequality: narrowing a pair symmetrically lowers the sum of distances to any `z`. -/
theorem pair_abs_le {a b δ z : ℝ} (hδ : 0 ≤ δ) (hab : a + δ ≤ b - δ) :
    |b - δ - z| + |a + δ - z| ≤ |b - z| + |a - z| := by
  rcases abs_cases (b - δ - z) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (a + δ - z) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases (b - z) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases (a - z) with ⟨h4, _⟩ | ⟨h4, _⟩ <;>
  linarith

theorem transfer_dist_le {x : Fin N → ℝ} {k l : Fin N} (hkl : k ≠ l) {δ : ℝ} (hδ : 0 ≤ δ)
    (hord : x l + δ ≤ x k - δ) (z : ℝ) :
    ∑ i, |transfer x k l δ i - z| ≤ ∑ i, |x i - z| := by
  have hdiff : ∑ i, (|transfer x k l δ i - z| - |x i - z|) =
      (|x k - δ - z| - |x k - z|) + (|x l + δ - z| - |x l - z|) := by
    rw [sum_eq_add_of_mem k l (mem_univ _) (mem_univ _) hkl]
    · simp [transfer, hkl.symm]
    · intro c _ hc
      simp [transfer, hc.1, hc.2]
  have := pair_abs_le (z := z) hδ hord
  have hsum := sum_sub_distrib (s := univ) (f := fun i => |transfer x k l δ i - z|)
    (g := fun i => |x i - z|)
  linarith

theorem transfer_dist_lt {x : Fin N → ℝ} {k l : Fin N} (hkl : k ≠ l) {δ : ℝ} (hδ : 0 < δ)
    (hord : x l + δ ≤ x k - δ) :
    ∑ i, |transfer x k l δ i - (x k - δ)| < ∑ i, |x i - (x k - δ)| := by
  have hdiff : ∑ i, (|transfer x k l δ i - (x k - δ)| - |x i - (x k - δ)|) =
      (|x k - δ - (x k - δ)| - |x k - (x k - δ)|) +
        (|x l + δ - (x k - δ)| - |x l - (x k - δ)|) := by
    rw [sum_eq_add_of_mem k l (mem_univ _) (mem_univ _) hkl]
    · simp [transfer, hkl.symm]
    · intro c _ hc
      simp [transfer, hc.1, hc.2]
  have e1 : |x k - δ - (x k - δ)| = 0 := by simp
  have e2 : |x k - (x k - δ)| = δ := by rw [show x k - (x k - δ) = δ by ring, abs_of_pos hδ]
  have e3 : |x l + δ - (x k - δ)| = x k - x l - 2 * δ := by
    rw [abs_of_nonpos (by linarith)]; ring
  have e4 : |x l - (x k - δ)| = x k - x l - δ := by
    rw [abs_of_neg (by linarith)]; ring
  have hsum := sum_sub_distrib (s := univ) (f := fun i => |transfer x k l δ i - (x k - δ)|)
    (g := fun i => |x i - (x k - δ)|)
  rw [e1, e2, e3, e4] at hdiff
  linarith

theorem transfer_sum {x : Fin N → ℝ} {k l : Fin N} (hkl : k ≠ l) (δ : ℝ) :
    ∑ i, transfer x k l δ i = ∑ i, x i := by
  have hdiff : ∑ i, (transfer x k l δ i - x i) = (x k - δ - x k) + (x l + δ - x l) := by
    rw [sum_eq_add_of_mem k l (mem_univ _) (mem_univ _) hkl]
    · simp [transfer, hkl.symm]
    · intro c _ hc
      simp [transfer, hc.1, hc.2]
  rw [sum_sub_distrib] at hdiff
  linarith

/-- **Transfer principle.** With `k ≠ l`, `δ > 0`, `x l + δ ≤ x k - δ` and positive total, the
transfer strictly lowers the Gini coefficient. -/
theorem gini_transfer_lt {x : Fin N → ℝ} {k l : Fin N} (hkl : k ≠ l) {δ : ℝ} (hδ : 0 < δ)
    (hord : x l + δ ≤ x k - δ) (hT : 0 < ∑ i, x i) :
    gini (transfer x k l δ) < gini x := by
  set y := transfer x k l δ with hy
  have hN : (0 : ℝ) < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp at hT
    · exact_mod_cast h
  -- D(y) = ∑_j ∑_i |y i - y j| < ∑_j ∑_i |x i - y j| = ∑_i ∑_j |y j - x i| ≤ ∑_i ∑_j |x j - x i|
  have h1 : absDiffSum y < ∑ j, ∑ i, |x i - y j| := by
    unfold absDiffSum
    rw [sum_comm]
    apply sum_lt_sum
    · intro j _; exact transfer_dist_le hkl hδ.le hord (y j)
    · refine ⟨k, mem_univ _, ?_⟩
      have hyk : y k = x k - δ := by simp [hy, transfer]
      rw [hyk]
      exact transfer_dist_lt hkl hδ hord
  have h2 : ∑ j, ∑ i, |x i - y j| ≤ absDiffSum x := by
    rw [sum_comm]
    unfold absDiffSum
    apply sum_le_sum
    intro i _
    have := transfer_dist_le hkl hδ.le hord (x i)
    calc ∑ j, |x i - y j| = ∑ j, |y j - x i| := sum_congr rfl fun j _ => abs_sub_comm _ _
      _ ≤ ∑ j, |x j - x i| := this
      _ = ∑ j, |x i - x j| := sum_congr rfl fun j _ => abs_sub_comm _ _
  unfold gini
  rw [hy, transfer_sum hkl]
  exact div_lt_div_of_pos_right (lt_of_lt_of_le h1 h2) (by positivity)

/-! ## Pooling bounds inequality -/

/-- **Pooling caps the Gini coefficient.** With `N ≥ 1`, `0 < τ ≤ 1`, positive initial wealth and
any sequence of positive factors, the Gini coefficient after `t + 1` periods is at most `1 - τ`. -/
theorem pooled_gini_le (hN : 1 ≤ N) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    {R : ℕ → Fin N → ℝ} (hR : ∀ t i, 0 < R t i) {w₀ : Fin N → ℝ} (hw₀ : ∀ i, 0 < w₀ i)
    (t : ℕ) : gini (pooledOrbit τ R w₀ (t + 1)) ≤ 1 - τ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set w := pooledOrbit τ R w₀ t with hw
  have hpos := pooledOrbit_pos hN hτ0 hτ1 hR hw₀ t
  have hne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  set T := ∑ j, R t j * w j with hT
  have hTpos : 0 < T := sum_pos (fun j _ => mul_pos (hR t j) (hpos j)) hne
  have hsum : ∑ i, pooledOrbit τ R w₀ (t + 1) i = T := poolStep_sum hN τ (R t) w
  have hfloor : ∀ i, τ * T / N ≤ pooledOrbit τ R w₀ (t + 1) i := by
    intro i
    change τ * T / N ≤ poolStep τ (R t) w i
    unfold poolStep
    have : 0 ≤ (1 - τ) * (R t i * w i) :=
      mul_nonneg (by linarith) (mul_pos (hR t i) (hpos i)).le
    linarith
  have := gini_le_of_floor hfloor (by rw [hsum]; exact hTpos)
  rw [hsum] at this
  have hval : (N : ℝ) * (τ * T / N) / T = τ := by field_simp
  rw [hval] at this
  exact this

end

end Unification.Anthro.Commons.Gini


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
