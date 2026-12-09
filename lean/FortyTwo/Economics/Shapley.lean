/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# The Shapley value

A transferable-utility game on a finite set `N` of players (individuals) assigns a worth `v S`
to each coalition `S`, with `v ∅ = 0`. A *value* `φ` divides `v N` among the players.

## Main results

* `shapley_axioms` (BRIDGE): the Shapley formula
  `φ_i(v) = ∑_{S ∌ i} |S|! (n - |S| - 1)! / n! · (v (S ∪ {i}) - v S)`
  is efficient, symmetric, gives null players zero, and is additive.
* `value_eq_dividends` (BRIDGE): any value with these four properties gives player `i` the sum,
  over coalitions `T ∋ i`, of `d_T / |T|`, where `d` are the Harsanyi dividends of `v`.
* `shapley_unique` (BRIDGE, Shapley 1953): hence any value with the four properties is the
  Shapley value.

The proof decomposes a game into unanimity games `u_T` (worth `c` exactly for coalitions
containing `T`); on `c u_T` the four axioms force the value `c/|T|` for members of `T`.
Additivity is used only for sums of games, never for scalar multiples.

## References

* L. S. Shapley (1953), "A value for n-person games", in *Contributions to the Theory of
  Games II*, Annals of Mathematics Studies 28, 307–317.
* J. C. Harsanyi (1959), "A bargaining model for the cooperative n-person game" [verify]
  (dividends).
-/

namespace FortyTwo.Economics.Shapley

open Finset

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- DEFINITION. A game: the worth of each coalition. -/
abbrev Game (N : Type*) := Finset N → ℝ

/-- DEFINITION. Efficiency: the value divides `v N` exactly. -/
def Efficient (φ : Game N → N → ℝ) : Prop :=
  ∀ v : Game N, v ∅ = 0 → ∑ i, φ v i = v univ

/-- DEFINITION. Symmetry: players who are interchangeable in `v` receive the same. -/
def Symmetric (φ : Game N → N → ℝ) : Prop :=
  ∀ v : Game N, v ∅ = 0 → ∀ i j : N,
    (∀ S, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → φ v i = φ v j

/-- DEFINITION. Null player: a player who adds nothing to any coalition receives zero. -/
def NullPlayer (φ : Game N → N → ℝ) : Prop :=
  ∀ v : Game N, v ∅ = 0 → ∀ i : N, (∀ S, v (insert i S) = v S) → φ v i = 0

/-- DEFINITION. Additivity: the value of a sum of games is the sum of the values. -/
def Additive (φ : Game N → N → ℝ) : Prop :=
  ∀ v w : Game N, v ∅ = 0 → w ∅ = 0 → φ (v + w) = φ v + φ w

/-- DEFINITION. The four Shapley axioms together. -/
def Axioms (φ : Game N → N → ℝ) : Prop :=
  Efficient φ ∧ Symmetric φ ∧ NullPlayer φ ∧ Additive φ

/-! ### The formula satisfies the axioms -/

/-- DEFINITION. The Shapley weight `s! (n - s - 1)! / n!`. -/
noncomputable def weight (n s : ℕ) : ℝ := ((s.factorial * (n - s - 1).factorial : ℕ) : ℝ) /
  (n.factorial : ℝ)

/-- DEFINITION. The Shapley value. -/
noncomputable def shapley (v : Game N) (i : N) : ℝ :=
  ∑ S : Finset N, if i ∉ S then weight (Fintype.card N) S.card * (v (insert i S) - v S) else 0

/-- PROVED (helper). `k w(k-1) = k! (n-k)! / n!` for `1 ≤ k ≤ n`. -/
lemma weight_join {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    (k : ℝ) * weight n (k - 1) = (k.factorial * (n - k).factorial : ℝ) / n.factorial := by
  have h1 : ((k * (k - 1).factorial : ℕ) : ℝ) = k.factorial := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  unfold weight
  rw [show n - (k - 1) - 1 = n - k by omega]
  push_cast at h1 ⊢
  rw [← h1]; ring

/-- PROVED (helper). `(n-k) w(k) = k! (n-k)! / n!` for `k < n`. -/
lemma weight_leave {n k : ℕ} (hk : k < n) :
    ((n - k : ℕ) : ℝ) * weight n k = (k.factorial * (n - k).factorial : ℝ) / n.factorial := by
  have h2 : (((n - k) * (n - k - 1).factorial : ℕ) : ℝ) = (n - k).factorial := by
    exact_mod_cast Nat.mul_factorial_pred (by omega)
  unfold weight
  rw [Nat.cast_mul] at h2
  rw [← h2]; push_cast; ring

/-- PROVED (helper). The weight identity behind efficiency: for `1 ≤ n` and `k ≤ n`,
`k w(k-1) - (n-k) w(k)` is `1` at `k = n`, `-1` at `k = 0`, and `0` otherwise. -/
lemma weight_coeff {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (k : ℝ) * weight n (k - 1) - ((n - k : ℕ) : ℝ) * weight n k =
      (if k = n then 1 else 0) - (if k = 0 then 1 else 0) := by
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [weight_leave (by omega), if_neg (by omega), if_pos rfl]
    simp [hnf]
  · rcases eq_or_lt_of_le hk with rfl | hkn
    · rw [weight_join hk0 le_rfl, Nat.sub_self, if_pos rfl, if_neg (by omega)]
      simp [hnf]
    · rw [weight_join hk0 hk, weight_leave hkn, if_neg (by omega), if_neg (by omega)]
      ring

/-- PROVED (helper). Reindexing the "join" terms: summing `F (insert i S) |S|` over `S ∌ i`
is summing `F T (|T| - 1)` over `T ∋ i`. -/
lemma sum_insert_reindex (i : N) (F : Finset N → ℕ → ℝ) :
    ∑ S : Finset N, (if i ∉ S then F (insert i S) S.card else 0) =
      ∑ T : Finset N, (if i ∈ T then F T (T.card - 1) else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (insert i) (fun T => T.erase i) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro T _; simp
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.erase_insert hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.insert_erase hT
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [Finset.card_insert_of_notMem hS, Nat.add_sub_cancel]

/-- PROVED (helper). Counting the players a sum ranges over. -/
lemma sum_mem_count (T : Finset N) (x : ℝ) :
    ∑ i : N, (if i ∈ T then x else 0) = T.card * x := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- PROVED (helper). Counting the players outside a coalition. -/
lemma sum_notMem_count (S : Finset N) (x : ℝ) :
    ∑ i : N, (if i ∉ S then x else 0) = ((Fintype.card N - S.card : ℕ) : ℝ) * x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    show (univ.filter fun i => i ∉ S) = Sᶜ by ext; simp, Finset.card_compl]

/-- PROVED (part of BRIDGE). The Shapley value is efficient (for a nonempty set of players). -/
theorem shapley_efficient [Nonempty N] : Efficient (shapley (N := N)) := by
  intro v hv
  set n := Fintype.card N
  have hn : 1 ≤ n := Fintype.card_pos
  unfold shapley
  have split : ∀ i : N, ∀ S : Finset N,
      (if i ∉ S then weight n S.card * (v (insert i S) - v S) else 0) =
        (if i ∉ S then weight n S.card * v (insert i S) else 0) -
          (if i ∉ S then weight n S.card * v S else 0) := by
    intro i S; split_ifs <;> ring
  have hsplit : ∀ i : N, ∑ S : Finset N,
      (if i ∉ S then weight n S.card * (v (insert i S) - v S) else 0) =
        ∑ S : Finset N, (if i ∉ S then weight n S.card * v (insert i S) else 0) -
          ∑ S : Finset N, (if i ∉ S then weight n S.card * v S else 0) := fun i => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun S _ => split i S
  rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_sub_distrib]
  have hA : ∀ i : N, ∑ S : Finset N, (if i ∉ S then weight n S.card * v (insert i S) else 0) =
      ∑ T : Finset N, (if i ∈ T then weight n (T.card - 1) * v T else 0) :=
    fun i => sum_insert_reindex i (fun T k => weight n k * v T)
  have hP : ∑ i : N, ∑ S : Finset N,
      (if i ∉ S then weight n S.card * v (insert i S) else 0) =
        ∑ T : Finset N, (T.card : ℝ) * (weight n (T.card - 1) * v T) := by
    rw [Finset.sum_congr rfl fun i _ => hA i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun T _ => sum_mem_count T _
  have hQ : ∑ i : N, ∑ S : Finset N, (if i ∉ S then weight n S.card * v S else 0) =
      ∑ S : Finset N, ((n - S.card : ℕ) : ℝ) * (weight n S.card * v S) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun S _ => sum_notMem_count S _
  rw [hP, hQ, ← Finset.sum_sub_distrib]
  have hc : ∀ T : Finset N, (T.card : ℝ) * (weight n (T.card - 1) * v T) -
      ((n - T.card : ℕ) : ℝ) * (weight n T.card * v T) =
        (if T = univ then v T else 0) - (if T = ∅ then v T else 0) := by
    intro T
    have := weight_coeff hn (Finset.card_le_univ T)
    rw [show (T.card : ℝ) * (weight n (T.card - 1) * v T) -
      ((n - T.card : ℕ) : ℝ) * (weight n T.card * v T) =
      ((T.card : ℝ) * weight n (T.card - 1) - ((n - T.card : ℕ) : ℝ) * weight n T.card) * v T
      by ring, this]
    have hcu : (#T = n) ↔ T = univ := Finset.card_eq_iff_eq_univ T
    simp only [hcu, Finset.card_eq_zero]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun T _ => hc T, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq', hv]

/-- PROVED (part of BRIDGE). The Shapley value gives a null player zero. -/
theorem shapley_null : NullPlayer (shapley (N := N)) := by
  intro v _ i h
  unfold shapley
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [h S]; simp

/-- PROVED (part of BRIDGE). The Shapley value is additive. -/
theorem shapley_additive : Additive (shapley (N := N)) := by
  intro v w _ _
  funext i
  simp only [shapley, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

/-- PROVED (helper). If `i` and `j` are interchangeable in `v`, then `v` is unchanged when the
two are swapped in any coalition. -/
lemma swap_invariant {v : Game N} {i j : N}
    (h : ∀ S, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) (S : Finset N) :
    v (S.map (Equiv.swap i j).toEmbedding) = v S := by
  have mem : ∀ x, x ∈ S.map (Equiv.swap i j).toEmbedding ↔ Equiv.swap i j x ∈ S := by
    intro x; rw [Finset.mem_map_equiv, Equiv.symm_swap]
  by_cases hij : i = j
  · subst hij; congr 1; ext x; rw [mem]; simp
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · congr 1; ext x; rw [mem]
    rcases eq_or_ne x i with rfl | hxi
    · simp [Equiv.swap_apply_left, hi, hj]
    rcases eq_or_ne x j with rfl | hxj
    · simp [Equiv.swap_apply_right, hi, hj]
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  · -- `S = insert i R`, swapped to `insert j R`
    have hR : S = insert i (S.erase i) := (Finset.insert_erase hi).symm
    have hmap : S.map (Equiv.swap i j).toEmbedding = insert j (S.erase i) := by
      ext x; rw [mem, Finset.mem_insert, Finset.mem_erase]
      rcases eq_or_ne x i with rfl | hxi
      · simp [Equiv.swap_apply_left, hj, hij]
      rcases eq_or_ne x j with rfl | hxj
      · simp [Equiv.swap_apply_right, hi]
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]; simp [hxi, hxj]
    rw [hmap, ← h (S.erase i) (by simp) (by simp [hj]), ← hR]
  · have hR : S = insert j (S.erase j) := (Finset.insert_erase hj).symm
    have hmap : S.map (Equiv.swap i j).toEmbedding = insert i (S.erase j) := by
      ext x; rw [mem, Finset.mem_insert, Finset.mem_erase]
      rcases eq_or_ne x i with rfl | hxi
      · simp [Equiv.swap_apply_left, hj]
      rcases eq_or_ne x j with rfl | hxj
      · simp [Equiv.swap_apply_right, hi, Ne.symm hij]
      rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]; simp [hxi, hxj]
    rw [hmap, h (S.erase j) (by simp [hi]) (by simp), ← hR]
  · congr 1; ext x; rw [mem]
    rcases eq_or_ne x i with rfl | hxi
    · simp [Equiv.swap_apply_left, hi, hj]
    rcases eq_or_ne x j with rfl | hxj
    · simp [Equiv.swap_apply_right, hi, hj]
    rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]

/-- PROVED (part of BRIDGE). The Shapley value is symmetric. -/
theorem shapley_symmetric : Symmetric (shapley (N := N)) := by
  intro v _ i j h
  unfold shapley
  set σ := Equiv.swap i j
  refine Fintype.sum_equiv (σ.finsetCongr) _ _ fun S => ?_
  rw [Equiv.finsetCongr_apply]
  have hmem : (j ∉ S.map σ.toEmbedding) ↔ i ∉ S := by
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]
  have hins : insert j (S.map σ.toEmbedding) = (insert i S).map σ.toEmbedding := by
    rw [Finset.map_insert]; simp [σ, Equiv.swap_apply_left]
  rw [Finset.card_map, hins, swap_invariant h, swap_invariant h]
  simp only [hmem]

/-- BRIDGE (Shapley 1953, existence). The Shapley value satisfies the four axioms. -/
theorem shapley_axioms [Nonempty N] : Axioms (shapley (N := N)) :=
  ⟨shapley_efficient, shapley_symmetric, shapley_null, shapley_additive⟩

/-! ### Uniqueness -/

/-- DEFINITION. The unanimity game: worth `c` for coalitions containing `T`, else `0`. -/
def unanimity (T : Finset N) (c : ℝ) : Game N := fun S => if T ⊆ S then c else 0

/-- PROVED. On a unanimity game (with `T` nonempty, or `c = 0`), the four axioms force the
value `c / |T|` for members of `T` and `0` for the rest. -/
theorem value_unanimity {φ : Game N → N → ℝ} (hφ : Axioms φ) (T : Finset N) (c : ℝ)
    (hT : T.Nonempty ∨ c = 0) (i : N) :
    φ (unanimity T c) i = if i ∈ T then c / T.card else 0 := by
  obtain ⟨hE, hS, hN, _⟩ := hφ
  have h0 : unanimity T c ∅ = 0 := by
    unfold unanimity
    rcases hT with hT | rfl
    · rw [if_neg]; rw [Finset.subset_empty]; exact hT.ne_empty
    · simp
  have hnull : ∀ k, k ∉ T → φ (unanimity T c) k = 0 := by
    intro k hk
    refine hN _ h0 k fun S => ?_
    unfold unanimity; simp only [Finset.subset_insert_iff_of_notMem hk]
  rcases hT with hT | rfl
  · obtain ⟨i₀, hi₀⟩ := hT
    have hsym : ∀ k, k ∈ T → φ (unanimity T c) k = φ (unanimity T c) i₀ := by
      intro k hk
      refine hS _ h0 k i₀ fun S hkS hiS => ?_
      unfold unanimity
      by_cases hki : k = i₀
      · subst hki; rfl
      have h1 : ¬ T ⊆ insert k S := fun hsub => by
        have := hsub hi₀; rw [Finset.mem_insert] at this
        rcases this with h | h
        · exact hki h.symm
        · exact hiS h
      have h2 : ¬ T ⊆ insert i₀ S := fun hsub => by
        have := hsub hk; rw [Finset.mem_insert] at this
        rcases this with h | h
        · exact hki h
        · exact hkS h
      rw [if_neg h1, if_neg h2]
    have heff := hE _ h0
    have hu : unanimity T c univ = c := by unfold unanimity; simp
    have hsum : ∑ k, φ (unanimity T c) k =
        ∑ k : N, (if k ∈ T then φ (unanimity T c) i₀ else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · exact hsym k hk
      · exact hnull k hk
    rw [hsum, sum_mem_count, hu] at heff
    have hcard : (T.card : ℝ) ≠ 0 := by
      have : 0 < T.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
      positivity
    split_ifs with hi
    · rw [hsym i hi]; field_simp; linarith
    · exact hnull i hi
  · have hz : unanimity T (0 : ℝ) = fun _ => 0 := by funext S; unfold unanimity; simp
    have : φ (unanimity T 0) i = 0 := by
      rw [hz]; exact hN _ rfl i fun _ => rfl
    rw [this]; simp

/-- PROVED (helper). The value of a finite sum of games with `v ∅ = 0` is the sum of values. -/
lemma value_sum {φ : Game N → N → ℝ} (hφ : Axioms φ) {ι : Type*} (s : Finset ι)
    (g : ι → Game N) (hg : ∀ t, g t ∅ = 0) (i : N) :
    φ (∑ t ∈ s, g t) i = ∑ t ∈ s, φ (g t) i := by
  classical
  obtain ⟨_, _, hN, hA⟩ := hφ
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hN 0 rfl i fun _ => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hA _ _ (hg a)
      (by rw [Finset.sum_apply]; exact Finset.sum_eq_zero fun t _ => hg t), Pi.add_apply, ih]

/-- DEFINITION. Harsanyi dividends, by recursion on coalitions:
`d S = v S - ∑_{T ⊊ S} d T`. -/
noncomputable def dividend (v : Game N) : Finset N → ℝ :=
  Finset.strongInduction fun S rec =>
    v S - ∑ T ∈ S.ssubsets.attach, rec T.1 (Finset.mem_ssubsets.1 T.2)

/-- PROVED (helper). The defining equation of the dividends. -/
lemma dividend_eq (v : Game N) (S : Finset N) :
    dividend v S = v S - ∑ T ∈ S.ssubsets, dividend v T := by
  rw [dividend, Finset.strongInduction_eq]
  congr 1
  exact Finset.sum_attach S.ssubsets (fun T => dividend v T)

/-- PROVED (helper). Every coalition's worth is the sum of its subcoalitions' dividends. -/
lemma sum_dividend (v : Game N) (S : Finset N) :
    ∑ T ∈ S.powerset, dividend v T = v S := by
  have hS : S ∈ S.powerset := Finset.mem_powerset_self S
  rw [← Finset.add_sum_erase _ _ hS, dividend_eq v S]
  have : S.powerset.erase S = S.ssubsets := rfl
  rw [this]; ring

/-- PROVED (helper). The dividend of the empty coalition is `v ∅`. -/
lemma dividend_empty (v : Game N) : dividend v ∅ = v ∅ := by
  have := sum_dividend v ∅
  simpa using this

/-- PROVED. Every game is the sum of unanimity games weighted by its dividends. -/
theorem decompose (v : Game N) :
    v = ∑ T : Finset N, unanimity T (dividend v T) := by
  funext S
  rw [Finset.sum_apply, ← sum_dividend v S]
  unfold unanimity
  rw [← Finset.sum_filter]
  congr 1
  ext T; simp

/-- BRIDGE (Harsanyi dividends). Any value satisfying the four axioms gives player `i` the sum,
over coalitions `T` containing `i`, of `d_T / |T|`. -/
theorem value_eq_dividends {φ : Game N → N → ℝ} (hφ : Axioms φ) (v : Game N) (hv : v ∅ = 0)
    (i : N) :
    φ v i = ∑ T : Finset N, (if i ∈ T then dividend v T / T.card else 0) := by
  have hT : ∀ T : Finset N, T.Nonempty ∨ dividend v T = 0 := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | h
    · right; rw [dividend_empty, hv]
    · left; exact h
  conv_lhs => rw [decompose v]
  rw [value_sum hφ _ _ (fun T => by
    unfold unanimity
    rcases hT T with h | h
    · rw [if_neg]; rw [Finset.subset_empty]; exact h.ne_empty
    · simp [h]) i]
  exact Finset.sum_congr rfl fun T _ => value_unanimity hφ T _ (hT T) i

/-- BRIDGE (Shapley 1953, uniqueness). On a nonempty set of players, any value that is
efficient, symmetric, gives null players zero and is additive is the Shapley value. -/
theorem shapley_unique [Nonempty N] {φ : Game N → N → ℝ} (hφ : Axioms φ) (v : Game N)
    (hv : v ∅ = 0) : φ v = shapley v := by
  funext i
  rw [value_eq_dividends hφ v hv, value_eq_dividends shapley_axioms v hv]

end FortyTwo.Economics.Shapley
