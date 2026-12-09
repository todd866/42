/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# The market for lemons: unravelling with finitely many quality types

A discrete version of Akerlof's (1970) adverse-selection market. There are `n + 1` quality
types `q 0 < q 1 < … < q n` of a good, held by individual sellers in proportions
`wt i > 0`. A seller of type `i` knows her quality and sells at price `p` iff `q i ≤ p` (her
reservation value is the quality). Buyers cannot observe quality; a buyer values quality
`x` at `β * x` and is willing to pay `β` times the mean quality of the goods offered at `p`.

A *competitive equilibrium price* `p` is one at which some good is offered and the price
equals buyers' willingness to pay for the pool on offer: `p = β * mean (pool p)`
(`IsEquilibrium`).

The **unravelling condition** (`Unravels`) says: for every type `j` above the lowest, buyers'
willingness to pay for the pool of types up to `j` falls short of type `j`'s reservation
value: `β * mean (pool (q j)) < q j`.

## Main results

* `equilibrium_only_lowest`: under the unravelling condition, at every equilibrium price
  only the lowest type is offered, and the price is `β * q 0`.
* `equilibrium_lowest_exists`: if the lowest type is willing to sell at `β * q 0`, under
  the unravelling condition `β * q 0` is an equilibrium price (so the market does not shut
  down completely; it collapses to the lowest type).
* `exists_equilibrium_above_lowest_of_not_unravels`: if the unravelling condition fails,
  there is an equilibrium price at which a type above the lowest is offered.
* `unravels_iff`: hence the unravelling condition is necessary and sufficient for every
  equilibrium to trade only the lowest type.
* `unravels_of_beta_eq_one`, `face_value_unravelling`: when buyers pay exactly the expected
  quality on offer (`β = 1`) the condition always holds, so with no further hypothesis `q 0`
  is an equilibrium price and every equilibrium trades only the lowest type at price `q 0`.

## Relation to Akerlof (1970)

Akerlof's own example uses a continuum of qualities, uniform on `[0, 2]`, with sellers
valuing quality `x` at `x` and buyers at `3x/2`; there no trade at all takes place at any
positive price. Here the quality set is finite and the lowest type always remains, so the
analogue of "the market collapses" is "only the lowest type trades". The finite version with
a type-by-type condition is the standard textbook rendering [verify: e.g. Mas-Colell,
Whinston and Green (1995), Ch. 13.B]; the necessary-and-sufficient statement is proved here.

* G. A. Akerlof (1970), "The market for 'lemons': quality uncertainty and the market
  mechanism", *Quarterly Journal of Economics* 84(3), 488–500.

Prior art: no Lean, Isabelle or Coq formalisation of the lemons model was found in searches
on 9 Dec 2026.
-/

namespace FortyTwo.Economics.Lemons

open Finset

/-- DEFINITION. A finite lemons market: strictly increasing qualities, positive population
weights, buyers' valuation multiplier `β > 0`. -/
structure Market (n : ℕ) where
  q : Fin (n + 1) → ℝ
  wt : Fin (n + 1) → ℝ
  β : ℝ
  q_strictMono : StrictMono q
  wt_pos : ∀ i, 0 < wt i
  β_pos : 0 < β

variable {n : ℕ} (L : Market n)

namespace Market

/-- DEFINITION. The types offered at price `p`: sellers whose quality is at most `p`. -/
noncomputable def pool (p : ℝ) : Finset (Fin (n + 1)) := univ.filter (fun i => L.q i ≤ p)

/-- DEFINITION. Weighted mean quality of a set of types. -/
noncomputable def mean (S : Finset (Fin (n + 1))) : ℝ :=
  (∑ i ∈ S, L.wt i * L.q i) / ∑ i ∈ S, L.wt i

/-- DEFINITION. `p` is a competitive equilibrium price: something is offered, and `p`
equals buyers' willingness to pay for the pool on offer. -/
def IsEquilibrium (p : ℝ) : Prop := (L.pool p).Nonempty ∧ p = L.β * L.mean (L.pool p)

/-- DEFINITION. The unravelling condition. -/
def Unravels : Prop := ∀ j : Fin (n + 1), j ≠ 0 → L.β * L.mean (L.pool (L.q j)) < L.q j

variable {L}

lemma mem_pool {p : ℝ} {i : Fin (n + 1)} : i ∈ L.pool p ↔ L.q i ≤ p := by simp [pool]

lemma wsum_pos {S : Finset (Fin (n + 1))} (hS : S.Nonempty) : 0 < ∑ i ∈ S, L.wt i :=
  Finset.sum_pos (fun i _ => L.wt_pos i) hS

/-- The mean of a set lies below any upper bound of its qualities. -/
lemma mean_le {S : Finset (Fin (n + 1))} (hS : S.Nonempty) {c : ℝ}
    (h : ∀ i ∈ S, L.q i ≤ c) : L.mean S ≤ c := by
  unfold mean
  rw [div_le_iff₀ (wsum_pos hS), Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => by
    have := L.wt_pos i; nlinarith [h i hi])

/-- The mean of a set lies above any lower bound of its qualities. -/
lemma le_mean {S : Finset (Fin (n + 1))} (hS : S.Nonempty) {c : ℝ}
    (h : ∀ i ∈ S, c ≤ L.q i) : c ≤ L.mean S := by
  unfold mean
  rw [le_div_iff₀ (wsum_pos hS), Finset.mul_sum]
  exact Finset.sum_le_sum (fun i hi => by
    have := L.wt_pos i; nlinarith [h i hi])

/-- Adding types of higher quality than all existing ones does not lower the mean. -/
lemma mean_mono {S T : Finset (Fin (n + 1))} (hS : S.Nonempty) (hST : S ⊆ T)
    (hhi : ∀ s ∈ S, ∀ t ∈ T, t ∉ S → L.q s ≤ L.q t) : L.mean S ≤ L.mean T := by
  set D := T \ S
  have hT : T = S ∪ D := by simp [D, Finset.union_sdiff_of_subset hST]
  have hdisj : Disjoint S D := Finset.disjoint_sdiff
  -- `c` = the mean of `S`; every quality in `D` is at least `c`
  set c := L.mean S
  have hD : ∀ t ∈ D, c ≤ L.q t := fun t ht => by
    rw [Finset.mem_sdiff] at ht
    exact mean_le hS (fun s hs => hhi s hs t ht.1 ht.2)
  have hWS := wsum_pos (L := L) hS
  have hWD : 0 ≤ ∑ i ∈ D, L.wt i := Finset.sum_nonneg (fun i _ => (L.wt_pos i).le)
  have hAD : c * ∑ i ∈ D, L.wt i ≤ ∑ i ∈ D, L.wt i * L.q i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by have := L.wt_pos i; nlinarith [hD i hi])
  have hAS : ∑ i ∈ S, L.wt i * L.q i = c * ∑ i ∈ S, L.wt i := by
    simp only [c, mean]; field_simp
  have hTpos : 0 < ∑ i ∈ T, L.wt i := wsum_pos (hS.mono hST)
  show c ≤ L.mean T
  unfold mean
  rw [le_div_iff₀ hTpos, hT, Finset.sum_union hdisj, Finset.sum_union hdisj, mul_add, hAS]
  linarith

lemma pool_q_mono {i j : Fin (n + 1)} (hij : i ≤ j) :
    L.mean (L.pool (L.q i)) ≤ L.mean (L.pool (L.q j)) := by
  apply mean_mono ⟨i, mem_pool.2 le_rfl⟩
  · intro x hx; rw [mem_pool] at hx ⊢; exact hx.trans (L.q_strictMono.monotone hij)
  · intro s hs t _ ht
    rw [mem_pool] at hs ht
    exact hs.trans (le_of_lt (not_le.1 ht))

/-- The pool at a price equals the pool at the quality of its best member. -/
lemma pool_eq_pool_max {p : ℝ} (hne : (L.pool p).Nonempty) :
    L.pool p = L.pool (L.q ((L.pool p).max' hne)) := by
  set j := (L.pool p).max' hne
  have hj : L.q j ≤ p := mem_pool.1 (Finset.max'_mem _ hne)
  ext i
  rw [mem_pool, mem_pool]
  constructor
  · intro hi
    exact L.q_strictMono.monotone (Finset.le_max' _ i (mem_pool.2 hi))
  · intro hi; exact hi.trans hj

/-- PROVED (unravelling; Akerlof 1970, discrete version). Under the unravelling condition,
at every competitive equilibrium price only the lowest type is offered, and the price is
buyers' value of the lowest quality. -/
theorem equilibrium_only_lowest (hU : L.Unravels) {p : ℝ} (hp : L.IsEquilibrium p) :
    (∀ i, L.q i ≤ p → i = 0) ∧ p = L.β * L.q 0 := by
  obtain ⟨hne, hpeq⟩ := hp
  set j := (L.pool p).max' hne
  have hj : L.q j ≤ p := mem_pool.1 (Finset.max'_mem _ hne)
  have hpool := pool_eq_pool_max hne
  have hj0 : j = 0 := by
    by_contra h0
    have := hU j h0
    rw [← hpool, ← hpeq] at this
    linarith
  have honly : ∀ i, L.q i ≤ p → i = 0 := by
    intro i hi
    have : i ≤ j := Finset.le_max' _ i (mem_pool.2 hi)
    rw [hj0] at this
    exact le_antisymm this (Fin.zero_le _)
  refine ⟨honly, ?_⟩
  have hpool0 : L.pool p = {0} := by
    ext i; rw [mem_pool, Finset.mem_singleton]
    exact ⟨honly i, fun h => h ▸ hj0 ▸ hj⟩
  rw [hpeq, hpool0]
  congr 1
  simp [mean, (L.wt_pos 0).ne']

/-- PROVED. If the lowest type is willing to sell at `β * q 0` (e.g. positive qualities and
`β ≥ 1`), under the unravelling condition the price `β * q 0` is a competitive equilibrium
(the lowest type trades). -/
theorem equilibrium_lowest_exists (hU : L.Unravels) (h0 : L.q 0 ≤ L.β * L.q 0) :
    L.IsEquilibrium (L.β * L.q 0) := by
  have hpool : L.pool (L.β * L.q 0) = {0} := by
    ext i
    rw [mem_pool, Finset.mem_singleton]
    constructor
    · intro hi
      by_contra hi0
      have hU' := hU i hi0
      have : L.q 0 ≤ L.mean (L.pool (L.q i)) :=
        le_mean ⟨i, mem_pool.2 le_rfl⟩ (fun x _ => L.q_strictMono.monotone (Fin.zero_le x))
      have := mul_le_mul_of_nonneg_left this L.β_pos.le
      linarith
    · rintro rfl; exact h0
  refine ⟨⟨0, mem_pool.2 h0⟩, ?_⟩
  rw [hpool]
  congr 1
  simp [mean, (L.wt_pos 0).ne']

/-- PROVED. If the unravelling condition fails, there is a competitive equilibrium price at
which a type above the lowest is offered. -/
theorem exists_equilibrium_above_lowest_of_not_unravels (hU : ¬ L.Unravels) :
    ∃ p, L.IsEquilibrium p ∧ ∃ i, i ≠ 0 ∧ L.q i ≤ p := by
  classical
  unfold Unravels at hU
  push Not at hU
  obtain ⟨j₀, hj₀, hj₀le⟩ := hU
  set G := univ.filter (fun j : Fin (n + 1) => L.q j ≤ L.β * L.mean (L.pool (L.q j)))
  have hG : G.Nonempty := ⟨j₀, by simp [G, hj₀le]⟩
  set j := G.max' hG
  have hjG : L.q j ≤ L.β * L.mean (L.pool (L.q j)) := by
    have := Finset.max'_mem G hG; simp only [G, Finset.mem_filter] at this; exact this.2
  have hj₀j : j₀ ≤ j := Finset.le_max' G j₀ (by simp [G, hj₀le])
  set p := L.β * L.mean (L.pool (L.q j))
  have hpool : L.pool p = L.pool (L.q j) := by
    ext i
    rw [mem_pool, mem_pool]
    constructor
    · intro hi
      by_contra hij
      have hji : j < i := L.q_strictMono.lt_iff_lt.1 (not_le.1 hij)
      have hmono := mul_le_mul_of_nonneg_left (pool_q_mono (L := L) hji.le) L.β_pos.le
      have hiG : i ∈ G := by simp only [G, Finset.mem_filter]; exact ⟨mem_univ _, by linarith⟩
      exact absurd (Finset.le_max' G i hiG) (not_le.2 hji)
    · intro hi; exact hi.trans hjG
  refine ⟨p, ⟨⟨j, ?_⟩, ?_⟩, j, ?_, ?_⟩
  · rw [hpool]; exact mem_pool.2 le_rfl
  · rw [hpool]
  · intro h; rw [h] at hj₀j; exact hj₀ (le_antisymm hj₀j (Fin.zero_le _))
  · exact hjG

/-- PROVED. The unravelling condition holds iff at every competitive equilibrium price only
the lowest type is offered. -/
theorem unravels_iff :
    L.Unravels ↔ ∀ p, L.IsEquilibrium p → ∀ i, L.q i ≤ p → i = 0 := by
  constructor
  · intro hU p hp; exact (equilibrium_only_lowest hU hp).1
  · intro h
    by_contra hU
    obtain ⟨p, hp, i, hi0, hip⟩ := exists_equilibrium_above_lowest_of_not_unravels hU
    exact hi0 (h p hp i hip)

/-- The mean of a set lies strictly below an upper bound that some member falls short of. -/
lemma mean_lt {S : Finset (Fin (n + 1))} {c : ℝ} (h : ∀ i ∈ S, L.q i ≤ c)
    {k : Fin (n + 1)} (hk : k ∈ S) (hkc : L.q k < c) : L.mean S < c := by
  have hS : S.Nonempty := ⟨k, hk⟩
  unfold mean
  rw [div_lt_iff₀ (wsum_pos hS), Finset.mul_sum]
  exact Finset.sum_lt_sum (fun i hi => by have := L.wt_pos i; nlinarith [h i hi])
    ⟨k, hk, by have := L.wt_pos k; nlinarith⟩

/-- PROVED. When buyers pay exactly the expected quality on offer (`β = 1`, Akerlof's
face-value case), the unravelling condition holds: the pool of types up to `j > 0` contains
the lowest type, whose quality is strictly below `q j`. -/
theorem unravels_of_beta_eq_one (hβ : L.β = 1) : L.Unravels := by
  intro j hj
  rw [hβ, one_mul]
  apply mean_lt (fun i hi => mem_pool.1 hi) (k := 0) (mem_pool.2
    (L.q_strictMono.monotone (Fin.zero_le j)))
  exact L.q_strictMono (lt_of_le_of_ne (Fin.zero_le j) (Ne.symm hj))

/-- PROVED (unravelling at face value; Akerlof 1970, discrete version). When buyers pay the
expected quality on offer (`β = 1`), `q 0` is a competitive equilibrium price, and at every
competitive equilibrium price only the lowest type is offered and the price is `q 0`. -/
theorem face_value_unravelling (hβ : L.β = 1) :
    L.IsEquilibrium (L.q 0) ∧
      ∀ p, L.IsEquilibrium p → (∀ i, L.q i ≤ p → i = 0) ∧ p = L.q 0 := by
  have hU := unravels_of_beta_eq_one hβ
  refine ⟨?_, fun p hp => ?_⟩
  · have := equilibrium_lowest_exists hU (by rw [hβ, one_mul])
    rwa [hβ, one_mul] at this
  · have := equilibrium_only_lowest hU hp
    rwa [hβ, one_mul] at this

end Market

end FortyTwo.Economics.Lemons
