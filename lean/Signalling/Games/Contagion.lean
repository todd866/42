/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

set_option linter.unusedSectionVars false

/-!
# Contagion of a convention: the thresholds of the line and the regular tree

Morris's model. Each individual plays a two-action coordination game with each neighbour; the
new action `A` is a best reply iff at least a fraction `q` of one's neighbours play it (`q` is
the size of the basin of the old action; `q < 1/2` iff `A` is risk dominant). Starting from a
finite set `X` of `A`-players, the set grows by one round of best replies at a time,
`step q S = S ∪ {i | at least a fraction q of i's neighbours are in S}`. `A` spreads
contagiously from `X` if every individual is eventually in the set (`Spreads`). The contagion
threshold of a network is the largest `q` for which some finite set spreads.

* `line_contagion` (BRIDGE, Morris 2000): on the line `ℤ` (two neighbours each), some finite set
  spreads iff `q ≤ 1/2`. The threshold is `1/2`.
* `tree_contagion` (BRIDGE, Morris 2000 [verify: the `1/k` value for the regular tree]): on the infinite `k`-regular tree (`k ≥ 2`), some
  finite set spreads iff `q ≤ 1/k`. The threshold is `1/k`. The tree is modelled as reduced
  words over `k` letters (`Valid`); `nbrs_card` checks every individual has `k` neighbours.

The mechanism is the same in both cases: outside a bounded region every individual has at
most one neighbour closer to the seed, so a fraction `1/(degree)` is all the seed can ever
offer there.

Relation to `LocalConventions`: on a cycle with simultaneous revision, the risk-dominant
convention (`q < 1/2`) spreads from two neighbours; `line_contagion` gives the exact threshold
for the line, with ties (`q = 1/2`) resolved towards `A`.

Scope. `step` is Morris's cumulative best-reply operator [verify]: an individual who has adopted `A`
keeps it. Morris shows the threshold is the same for the best-reply dynamics in which
individuals may switch back [verify: his Lemma on the equivalence]; that equivalence is not
formalised here.

## Reference
* S. Morris, *Contagion*, Review of Economic Studies 67 (2000), 57–78.
-/

namespace Unification.Signalling.GameTheory.Contagion

open Classical

noncomputable section

/-! ### The line -/

/-- DEFINITION. Number of `i`'s two neighbours on the line that are in `S`. -/
def lineCount (S : Set ℤ) (i : ℤ) : ℕ :=
  (if i - 1 ∈ S then 1 else 0) + (if i + 1 ∈ S then 1 else 0)

/-- DEFINITION. One round of best replies: join if at least a fraction `q` of the two
neighbours are in. -/
def lineStep (q : ℝ) (S : Set ℤ) : Set ℤ := S ∪ {i | 2 * q ≤ lineCount S i}

/-- DEFINITION. `A` spreads contagiously from `X` on the line. -/
def LineSpreads (q : ℝ) (X : Finset ℤ) : Prop :=
  ∀ i, ∃ n, i ∈ (lineStep q)^[n] (X : Set ℤ)

/-- PROVED. Auxiliary step. -/
theorem lineStep_mono (q : ℝ) (S : Set ℤ) : S ⊆ lineStep q S := Set.subset_union_left

/-- PROVED. Auxiliary step: from `{0}`, after `n` rounds all of `[-n, n]` has adopted. -/
theorem line_ball {q : ℝ} (hq : q ≤ 1 / 2) (n : ℕ) :
    ∀ i : ℤ, |i| ≤ n → i ∈ (lineStep q)^[n] ({0} : Set ℤ) := by
  induction n with
  | zero => intro i hi; simp at hi ⊢; exact hi
  | succ n ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    by_cases hin : |i| ≤ n
    · exact lineStep_mono q _ (ih i hin)
    · right
      simp only [Set.mem_ofPred_eq]
      have h1 : (1 : ℝ) ≤ lineCount ((lineStep q)^[n] {0}) i := by
        rcases le_or_gt 0 i with h | h
        · have : |i - 1| ≤ n := by
            rw [abs_of_nonneg h] at hi hin; rw [abs_le]; push_cast at hi; constructor <;> omega
          have hm := ih _ this
          unfold lineCount
          rw [ite_eq_left hm]
          push_cast
          split_ifs <;> norm_num
        · have : |i + 1| ≤ n := by
            rw [abs_of_neg h] at hi hin; rw [abs_le]; push_cast at hi; constructor <;> omega
          have hm := ih _ this
          unfold lineCount
          rw [ite_eq_left hm]
          push_cast
          split_ifs <;> norm_num
      linarith

/-- PROVED. Auxiliary step: if `q > 1/2`, the adopters never leave `[-D, D]`, where `X ⊆ [-D, D]`. -/
theorem line_bounded {q : ℝ} (hq : 1 / 2 < q) {D : ℤ} (X : Set ℤ) (hX : ∀ i ∈ X, |i| ≤ D)
    (n : ℕ) : ∀ i ∈ (lineStep q)^[n] X, |i| ≤ D := by
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    intro i hi
    rw [Function.iterate_succ_apply'] at hi
    rcases hi with hi | hi
    · exact ih i hi
    · by_contra hD
      push Not at hD
      simp only [Set.mem_ofPred_eq] at hi
      have hc : lineCount ((lineStep q)^[n] X) i ≤ 1 := by
        unfold lineCount
        rcases le_or_gt 0 i with h | h
        · have : i + 1 ∉ (lineStep q)^[n] X := by
            intro hm; have := ih _ hm
            rw [abs_of_nonneg h] at hD; rw [abs_le] at this; omega
          rw [ite_eq_right this]; split_ifs <;> simp
        · have : i - 1 ∉ (lineStep q)^[n] X := by
            intro hm; have := ih _ hm
            rw [abs_of_neg h] at hD; rw [abs_le] at this; omega
          rw [ite_eq_right this]; split_ifs <;> simp
      have : (lineCount ((lineStep q)^[n] X) i : ℝ) ≤ 1 := by exact_mod_cast hc
      linarith

/-- BRIDGE (Morris 2000). The contagion threshold of the line is `1/2`: some finite set of
adopters spreads to everyone iff `q ≤ 1/2`. -/
theorem line_contagion (q : ℝ) : (∃ X : Finset ℤ, LineSpreads q X) ↔ q ≤ 1 / 2 := by
  constructor
  · rintro ⟨X, hX⟩
    by_contra hq
    push Not at hq
    obtain ⟨D, hD⟩ : ∃ D : ℤ, ∀ i ∈ (X : Set ℤ), |i| ≤ D :=
      ⟨∑ i ∈ X, |i|, fun i hi => Finset.single_le_sum (f := fun i => |i|)
        (fun _ _ => abs_nonneg _) hi⟩
    obtain ⟨n, hn⟩ := hX (D + 1)
    have := line_bounded hq _ hD n _ hn
    have : D + 1 ≤ |D + 1| := le_abs_self _
    omega
  · intro hq
    refine ⟨{0}, fun i => ⟨i.natAbs, ?_⟩⟩
    have := line_ball hq i.natAbs i (by simp)
    simpa using this

/-! ### The `k`-regular tree -/

variable {k : ℕ}

/-- DEFINITION. Vertices of the `k`-regular tree: reduced words over `k` letters, written
last letter first. -/
def Valid (w : List (Fin k)) : Prop := List.IsChain (· ≠ ·) w

/-- DEFINITION. Neighbours of a word: drop its last letter, or append a different one. -/
def nbrs : List (Fin k) → Finset (List (Fin k))
  | [] => Finset.univ.image (fun b => [b])
  | a :: u => insert u ((Finset.univ.filter (· ≠ a)).image (fun b => b :: a :: u))

/-- PROVED. Every vertex of the tree has exactly `k` neighbours. -/
theorem nbrs_card (w : List (Fin k)) (hk : 1 ≤ k) : (nbrs w).card = k := by
  cases w with
  | nil =>
    rw [nbrs, Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
    simp
  | cons a u =>
    rw [nbrs, Finset.card_insert_of_notMem]
    · rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      rw [Finset.filter_ne' Finset.univ a, Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp; omega
    · simp only [Finset.mem_image, not_exists, not_and]
      intro b _ h
      have := congrArg List.length h
      simp at this
      omega

/-- DEFINITION. Number of `w`'s neighbours in `S`. -/
def treeCount (S : Set (List (Fin k))) (w : List (Fin k)) : ℕ :=
  ((nbrs w).filter (· ∈ S)).card

/-- DEFINITION. One round of best replies on the tree (degree `k`). -/
def treeStep (q : ℝ) (S : Set (List (Fin k))) : Set (List (Fin k)) :=
  S ∪ {w | q * k ≤ treeCount S w}

/-- DEFINITION. `A` spreads contagiously from `X` on the tree. -/
def TreeSpreads (q : ℝ) (X : Finset (List (Fin k))) : Prop :=
  ∀ w, Valid w → ∃ n, w ∈ (treeStep q)^[n] (X : Set (List (Fin k)))

/-- PROVED. Auxiliary step: from the root, after `n` rounds every word of length at most `n`
has adopted. -/
theorem tree_ball {q : ℝ} (hk : 1 ≤ k) (hq : q ≤ 1 / k) (n : ℕ) :
    ∀ w : List (Fin k), w.length ≤ n → w ∈ (treeStep q)^[n] ({[]} : Set (List (Fin k))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hqk : q * k ≤ 1 := by rw [le_div_iff₀ hk'] at hq; linarith
  induction n with
  | zero => intro w hw; simp at hw; simp [hw]
  | succ n ih =>
    intro w hw
    rw [Function.iterate_succ_apply']
    by_cases hin : w.length ≤ n
    · exact Set.subset_union_left (ih w hin)
    · right
      cases w with
      | nil => simp at hin
      | cons a u =>
        simp only [Set.mem_ofPred_eq]
        have hu : u ∈ (treeStep q)^[n] {[]} := ih u (by simp at hw; omega)
        have : 1 ≤ treeCount ((treeStep q)^[n] {[]}) (a :: u) := by
          unfold treeCount
          apply Finset.card_pos.mpr
          exact ⟨u, Finset.mem_filter.mpr ⟨by simp [nbrs], hu⟩⟩
        have : (1 : ℝ) ≤ treeCount ((treeStep q)^[n] {[]}) (a :: u) := by exact_mod_cast this
        linarith

/-- PROVED. Auxiliary step: if `q > 1/k`, adopters never have length above `D`, where every
word in `X` has length at most `D`. -/
theorem tree_bounded {q : ℝ} (hk : 1 ≤ k) (hq : 1 / k < q) {D : ℕ}
    (X : Set (List (Fin k))) (hX : ∀ w ∈ X, w.length ≤ D) (n : ℕ) :
    ∀ w ∈ (treeStep q)^[n] X, w.length ≤ D := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hqk : 1 < q * k := by rw [div_lt_iff₀ hk'] at hq; linarith
  induction n with
  | zero => simpa using hX
  | succ n ih =>
    intro w hw
    rw [Function.iterate_succ_apply'] at hw
    rcases hw with hw | hw
    · exact ih w hw
    · by_contra hD
      push Not at hD
      simp only [Set.mem_ofPred_eq] at hw
      cases w with
      | nil => simp at hD
      | cons a u =>
        have hc : treeCount ((treeStep q)^[n] X) (a :: u) ≤ 1 := by
          unfold treeCount
          apply Finset.card_le_one.mpr
          intro x hx y hy
          simp only [Finset.mem_filter, nbrs, Finset.mem_insert, Finset.mem_image] at hx hy
          have key : ∀ z, (z = u ∨ ∃ b, (b ∈ Finset.univ ∧ b ≠ a) ∧ b :: a :: u = z) →
              z ∈ (treeStep q)^[n] X → z = u := by
            rintro z (rfl | ⟨b, -, rfl⟩) hz
            · rfl
            · have := ih _ hz
              simp at this hD; omega
          rw [key x hx.1 hx.2, key y hy.1 hy.2]
        have : (treeCount ((treeStep q)^[n] X) (a :: u) : ℝ) ≤ 1 := by exact_mod_cast hc
        linarith

/-- PROVED. Auxiliary step: with at least two letters there are reduced words of every length. -/
theorem exists_valid (hk : 2 ≤ k) (n : ℕ) : ∃ w : List (Fin k), Valid w ∧ w.length = n := by
  induction n with
  | zero => exact ⟨[], List.IsChain.nil, rfl⟩
  | succ n ih =>
    obtain ⟨w, hw, hl⟩ := ih
    cases w with
    | nil => exact ⟨[⟨0, by omega⟩], List.IsChain.singleton _, by simp at hl ⊢; omega⟩
    | cons a t =>
      let b : Fin k := if a.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hb : b ≠ a := by
        intro h
        have := congrArg Fin.val h
        simp only [b] at this
        split_ifs at this with h0 <;> simp_all
      exact ⟨b :: a :: t, List.IsChain.cons_cons hb hw, by simp at hl ⊢; omega⟩

/-- BRIDGE (Morris 2000). The contagion threshold of the `k`-regular tree is `1/k`: some
finite set of adopters spreads to every vertex iff `q ≤ 1/k`. -/
theorem tree_contagion (hk : 2 ≤ k) (q : ℝ) :
    (∃ X : Finset (List (Fin k)), TreeSpreads q X) ↔ q ≤ 1 / k := by
  constructor
  · rintro ⟨X, hX⟩
    by_contra hq
    push Not at hq
    obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ w ∈ (X : Set (List (Fin k))), w.length ≤ D :=
      ⟨∑ w ∈ X, w.length, fun w hw => Finset.single_le_sum (f := fun w => w.length)
        (fun _ _ => Nat.zero_le _) hw⟩
    obtain ⟨w, hw, hl⟩ := exists_valid hk (D + 1)
    obtain ⟨n, hn⟩ := hX w hw
    have := tree_bounded (by omega) hq _ hD n w hn
    omega
  · intro hq
    refine ⟨{[]}, fun w _ => ⟨w.length, ?_⟩⟩
    simpa using tree_ball (by omega) hq w.length w le_rfl

end

end Unification.Signalling.GameTheory.Contagion

#print axioms Unification.Signalling.GameTheory.Contagion.line_contagion
#print axioms Unification.Signalling.GameTheory.Contagion.nbrs_card
#print axioms Unification.Signalling.GameTheory.Contagion.tree_contagion
