/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Auctions: second-price (Vickrey) and Groves / VCG truthfulness

Two classical incentive results for individuals with quasi-linear utility.

## Second-price sealed-bid auction (Vickrey 1961)

Finitely many bidders `ι` submit real bids. The winner is chosen by an arbitrary
tie-breaking rule among the highest bidders (`IsHighestBidRule`); the winner pays the
highest *other* bid. Bidder `i` with value `v` gets `v - price` if she wins and `0`
otherwise.

* `secondPrice_truthful_dominant`: for every tie-breaking rule, every profile of the
  other bids and every alternative bid, bidding one's value gives at least the utility
  of the alternative bid (truthful bidding is a dominant strategy).
* `secondPrice_truthful_strictly_better_somewhere`: with at least two bidders, for every
  bid `b ≠ v` there is a profile of the others' bids against which truthful bidding is
  strictly better. Together with the first result: bidding one's value is *weakly
  dominant* in the strict textbook sense.

## Groves mechanisms and VCG (Vickrey 1961, Clarke 1971, Groves 1973)

A finite nonempty set of outcomes `A`; each individual `i` reports a valuation
`A → ℝ`. An efficient choice rule picks a reported-welfare maximiser. A Groves payment
charges `i` an amount `h i (reports of the others)` minus the others' reported welfare at
the chosen outcome; `h i` cannot depend on `i`'s report *by construction* (its argument
is `i`'s complement only).

* `exists_efficient_rule`: an efficient choice rule exists.
* `groves_truthful_dominant`: every Groves mechanism with an efficient choice rule makes
  truthful reporting a dominant strategy.
* `vcg_truthful_dominant`: the Clarke-pivot (VCG) mechanism is a Groves mechanism, so
  truthful reporting is dominant.
* `vcg_payment_nonneg`: under the Clarke pivot, payments are non-negative.

## References

* W. Vickrey (1961), "Counterspeculation, auctions, and competitive sealed tenders",
  *Journal of Finance* 16(1), 8–37.
* E. H. Clarke (1971), "Multipart pricing of public goods", *Public Choice* 11, 17–33.
* T. Groves (1973), "Incentives in teams", *Econometrica* 41(4), 617–631.

Prior art: Isabelle/HOL (Archive of Formal Proofs, `Vickrey_Clarke_Groves`, Caminati,
Kerber, Lange and Rowat); Vickrey's theorem also in Theorema, Mizar and Hets/CASL/TPTP
(comparison study by Kerber, Lange and Rowat, 2013 [verify]); a Coq framework covers VCG
incentive properties [verify]. This module is an independent re-proof in Lean 4 / Mathlib;
no Lean formalisation was found in searches on 9 Dec 2026.
-/

namespace FortyTwo.Economics.Auctions

open Finset

/-! ## Second-price sealed-bid auction -/

section SecondPrice

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- DEFINITION. The highest bid among bidders other than `i` (`0` if `i` bids alone). -/
noncomputable def highestOther (b : ι → ℝ) (i : ι) : ℝ :=
  if h : (univ.erase i).Nonempty then (univ.erase i).sup' h b else 0

/-- DEFINITION. A tie-breaking rule `win b i` (is `i` the winner at bid profile `b`?) is
admissible if at every bid profile exactly one bidder wins and the winner has a highest
bid. Nothing else about how ties are broken is assumed. -/
structure IsHighestBidRule (win : (ι → ℝ) → ι → Prop) : Prop where
  exists_unique_winner : ∀ b, ∃! i, win b i
  winner_highest : ∀ b i, win b i → ∀ j, b j ≤ b i

/-- DEFINITION. Utility of bidder `i` with value `v` in the second-price auction under
tie-breaking rule `win`, at bid profile `b`: value minus highest other bid if she wins,
otherwise zero. -/
noncomputable def spUtility (win : (ι → ℝ) → ι → Prop) [∀ b i, Decidable (win b i)]
    (v : ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  if win b i then v - highestOther b i else 0

omit [Fintype ι] in
lemma highestOther_update (b : ι → ℝ) (i : ι) (x : ℝ) [Fintype ι] :
    highestOther (Function.update b i x) i = highestOther b i := by
  unfold highestOther
  split_ifs with h
  · apply le_antisymm
    · apply Finset.sup'_le
      intro j hj
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      exact Finset.le_sup' b hj
    · apply Finset.sup'_le
      intro j hj
      have := Finset.le_sup' (Function.update b i x) hj
      rwa [Function.update_of_ne (Finset.ne_of_mem_erase hj)] at this
  · rfl

lemma le_highestOther (b : ι → ℝ) {i j : ι} (hj : j ≠ i) : b j ≤ highestOther b i := by
  have hmem : j ∈ univ.erase i := Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩
  unfold highestOther
  rw [dif_pos ⟨j, hmem⟩]
  exact Finset.le_sup' b hmem

lemma exists_eq_highestOther (b : ι → ℝ) (i : ι) (h : (univ.erase i).Nonempty) :
    ∃ j, j ≠ i ∧ b j = highestOther b i := by
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' h b
  refine ⟨j, Finset.ne_of_mem_erase hj, ?_⟩
  unfold highestOther
  rw [dif_pos h, hjeq]

/-- PROVED (non-vacuity). With at least one bidder, an admissible tie-breaking rule exists. -/
theorem exists_highestBidRule [Nonempty ι] : ∃ win : (ι → ℝ) → ι → Prop, IsHighestBidRule win := by
  let top : (ι → ℝ) → ι := fun b =>
    Classical.choose (Finset.exists_max_image univ b univ_nonempty)
  refine ⟨fun b i => i = top b, ⟨fun b => ⟨top b, rfl, fun j hj => hj⟩, ?_⟩⟩
  rintro b i rfl j
  exact (Classical.choose_spec (Finset.exists_max_image univ b univ_nonempty)).2 j (mem_univ j)

/-- If `i` bids strictly above every other bid, `i` wins under an admissible rule. -/
lemma win_of_gt_highestOther {win : (ι → ℝ) → ι → Prop} (hwin : IsHighestBidRule win)
    (b : ι → ℝ) (i : ι) (h : highestOther b i < b i) : win b i := by
  obtain ⟨j, hj, -⟩ := hwin.exists_unique_winner b
  by_cases hji : j = i
  · exact hji ▸ hj
  · have h1 := hwin.winner_highest b j hj i
    have h2 := le_highestOther b hji
    linarith

/-- If some other bid is strictly above `i`'s bid, `i` does not win. -/
lemma not_win_of_lt {win : (ι → ℝ) → ι → Prop} (hwin : IsHighestBidRule win)
    (b : ι → ℝ) (i j : ι) (h : b i < b j) : ¬ win b i := fun hw =>
  (not_le.2 h) (hwin.winner_highest b i hw j)

/-- BRIDGE (Vickrey 1961). In a second-price sealed-bid auction, for every admissible
tie-breaking rule, every bidder `i` with value `v`, every profile of the other bids and
every alternative bid `x`, bidding `v` yields at least the utility of bidding `x`. -/
theorem secondPrice_truthful_dominant (win : (ι → ℝ) → ι → Prop)
    [∀ b i, Decidable (win b i)] (hwin : IsHighestBidRule win)
    (i : ι) (v : ℝ) (b : ι → ℝ) (x : ℝ) :
    spUtility win v (Function.update b i x) i ≤ spUtility win v (Function.update b i v) i := by
  unfold spUtility
  rw [highestOther_update, highestOther_update]
  by_cases hne : (univ.erase i).Nonempty
  · rcases lt_trichotomy v (highestOther b i) with hlt | heq | hgt
    · obtain ⟨j, hji, hj⟩ := exists_eq_highestOther b i hne
      have hl : ¬ win (Function.update b i v) i := by
        apply not_win_of_lt hwin _ i j
        rw [Function.update_of_ne hji, Function.update_self]; linarith
      rw [if_neg hl]
      split_ifs <;> linarith
    · split_ifs <;> linarith
    · have hw : win (Function.update b i v) i := by
        apply win_of_gt_highestOther hwin
        rw [highestOther_update, Function.update_self]; exact hgt
      rw [if_pos hw]
      split_ifs <;> linarith
  · -- `i` is the only bidder, so `i` wins whatever she bids
    have hall : ∀ j : ι, j = i := fun j => by
      by_contra hji; exact hne ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩⟩
    have hw : ∀ c : ι → ℝ, win c i := fun c => by
      obtain ⟨j, hj, -⟩ := hwin.exists_unique_winner c
      exact hall j ▸ hj
    rw [if_pos (hw _), if_pos (hw _)]

lemma highestOther_const (c : ℝ) (i j : ι) (hji : j ≠ i) :
    highestOther (fun _ : ι => c) i = c := by
  obtain ⟨k, -, hk⟩ := exists_eq_highestOther (fun _ : ι => c) i
    ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩⟩
  exact hk.symm

/-- BRIDGE (strict part of weak dominance; Vickrey 1961). With at least two bidders, for every bid
`x ≠ v` there is a profile of the other bids against which bidding `v` gives strictly
more utility than bidding `x`, under every admissible tie-breaking rule. -/
theorem secondPrice_truthful_strictly_better_somewhere (win : (ι → ℝ) → ι → Prop)
    [∀ b i, Decidable (win b i)] (hwin : IsHighestBidRule win)
    (i : ι) (hi : ∃ j, j ≠ i) (v x : ℝ) (hx : x ≠ v) :
    ∃ b : ι → ℝ, spUtility win v (Function.update b i x) i <
      spUtility win v (Function.update b i v) i := by
  obtain ⟨j, hji⟩ := hi
  -- the others all bid the midpoint of `x` and `v`
  refine ⟨fun _ => (x + v) / 2, ?_⟩
  have hP := highestOther_const ((x + v) / 2) i j hji
  unfold spUtility
  rw [highestOther_update, highestOther_update, hP]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · -- underbid: `x` loses, truthful wins with positive surplus
    have hl : ¬ win (Function.update (fun _ => (x + v) / 2) i x) i := by
      apply not_win_of_lt hwin _ i j
      rw [Function.update_of_ne hji, Function.update_self]; linarith
    have hw : win (Function.update (fun _ => (x + v) / 2) i v) i := by
      apply win_of_gt_highestOther hwin
      rw [highestOther_update, hP, Function.update_self]; linarith
    rw [if_neg hl, if_pos hw]; linarith
  · -- overbid: `x` wins at a loss, truthful loses
    have hl : ¬ win (Function.update (fun _ => (x + v) / 2) i v) i := by
      apply not_win_of_lt hwin _ i j
      rw [Function.update_of_ne hji, Function.update_self]; linarith
    have hw : win (Function.update (fun _ => (x + v) / 2) i x) i := by
      apply win_of_gt_highestOther hwin
      rw [highestOther_update, hP, Function.update_self]; linarith
    rw [if_neg hl, if_pos hw]; linarith

end SecondPrice

/-! ## Groves mechanisms and VCG -/

section Groves

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]

/-- DEFINITION. Reported welfare of outcome `a`: the sum of everyone's reported values. -/
def welfare (r : ι → A → ℝ) (a : A) : ℝ := ∑ j, r j a

/-- DEFINITION. Reported welfare of everyone except `i`. -/
def welfareOthers (r : ι → A → ℝ) (i : ι) (a : A) : ℝ := ∑ j ∈ univ.erase i, r j a

/-- DEFINITION. A choice rule is efficient if it always picks a maximiser of reported
welfare. -/
def IsEfficient (f : (ι → A → ℝ) → A) : Prop :=
  ∀ r a, welfare r a ≤ welfare r (f r)

/-- PROVED. An efficient choice rule exists for any finite nonempty outcome set. -/
theorem exists_efficient_rule : ∃ f : (ι → A → ℝ) → A, IsEfficient f := by
  refine ⟨fun r => Classical.choose (Finset.exists_max_image univ (welfare r) univ_nonempty), ?_⟩
  intro r a
  exact (Classical.choose_spec
    (Finset.exists_max_image univ (welfare r) univ_nonempty)).2 a (mem_univ a)

/-- DEFINITION. The reports of everyone except `i` (the argument a Groves term may use). -/
def others (r : ι → A → ℝ) (i : ι) : {j // j ≠ i} → A → ℝ := fun j => r j

/-- DEFINITION. Groves payment of `i`: an arbitrary term `h i` of the *others'* reports
only, minus the others' reported welfare at the chosen outcome. -/
def grovesPayment (f : (ι → A → ℝ) → A) (h : (i : ι) → ({j // j ≠ i} → A → ℝ) → ℝ)
    (r : ι → A → ℝ) (i : ι) : ℝ :=
  h i (others r i) - welfareOthers r i (f r)

/-- DEFINITION. Quasi-linear utility of `i` with true valuation `θ` at report profile `r`. -/
def grovesUtility (f : (ι → A → ℝ) → A) (h : (i : ι) → ({j // j ≠ i} → A → ℝ) → ℝ)
    (θ : A → ℝ) (r : ι → A → ℝ) (i : ι) : ℝ :=
  θ (f r) - grovesPayment f h r i

lemma others_update (r : ι → A → ℝ) (i : ι) (x : A → ℝ) :
    others (Function.update r i x) i = others r i := by
  funext j a
  simp [others, Function.update_of_ne j.2]

lemma welfareOthers_update (r : ι → A → ℝ) (i : ι) (x : A → ℝ) (a : A) :
    welfareOthers (Function.update r i x) i a = welfareOthers r i a := by
  unfold welfareOthers
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma welfare_eq (r : ι → A → ℝ) (i : ι) (a : A) :
    welfare r a = r i a + welfareOthers r i a := by
  unfold welfare welfareOthers
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]

/-- BRIDGE (Groves 1973). For every efficient choice rule and every Groves payment scheme,
truthful reporting is a dominant strategy: whatever the others report and whatever
valuation `x` individual `i` reports instead, reporting the true valuation `θ` gives at
least as much quasi-linear utility. -/
theorem groves_truthful_dominant (f : (ι → A → ℝ) → A) (hf : IsEfficient f)
    (h : (i : ι) → ({j // j ≠ i} → A → ℝ) → ℝ)
    (i : ι) (θ : A → ℝ) (r : ι → A → ℝ) (x : A → ℝ) :
    grovesUtility f h θ (Function.update r i x) i ≤
      grovesUtility f h θ (Function.update r i θ) i := by
  unfold grovesUtility grovesPayment
  rw [others_update, others_update, welfareOthers_update, welfareOthers_update]
  -- truthful utility = welfare at the truthful choice (minus `h`), which is maximal
  have key := hf (Function.update r i θ) (f (Function.update r i x))
  rw [welfare_eq _ i, welfare_eq _ i, welfareOthers_update, welfareOthers_update,
    Function.update_self] at key
  linarith

/-- DEFINITION. The Clarke pivot term: the others' best achievable reported welfare. -/
noncomputable def clarkePivot (i : ι) (s : {j // j ≠ i} → A → ℝ) : ℝ :=
  univ.sup' univ_nonempty (fun a => ∑ j : {j // j ≠ i}, s j a)

lemma sum_subtype_ne (r : ι → A → ℝ) (i : ι) (a : A) :
    ∑ j : {j // j ≠ i}, others r i j a = welfareOthers r i a := by
  unfold welfareOthers others
  exact (Finset.sum_subtype (univ.erase i) (p := fun j => j ≠ i) (fun j => by simp)
    (fun j => r j a)).symm

/-- DEFINITION. The VCG (Clarke-pivot) payment: the externality `i` imposes on the
others. -/
noncomputable def vcgPayment (f : (ι → A → ℝ) → A) (r : ι → A → ℝ) (i : ι) : ℝ :=
  grovesPayment f clarkePivot r i

/-- BRIDGE (Vickrey 1961; Clarke 1971; Groves 1973). The VCG mechanism (efficient choice,
Clarke-pivot payments) makes truthful reporting a dominant strategy. -/
theorem vcg_truthful_dominant (f : (ι → A → ℝ) → A) (hf : IsEfficient f)
    (i : ι) (θ : A → ℝ) (r : ι → A → ℝ) (x : A → ℝ) :
    grovesUtility f clarkePivot θ (Function.update r i x) i ≤
      grovesUtility f clarkePivot θ (Function.update r i θ) i :=
  groves_truthful_dominant f hf clarkePivot i θ r x

/-- BRIDGE (Clarke 1971). Under the Clarke pivot every individual's payment is
non-negative: nobody is paid to participate. -/
theorem vcg_payment_nonneg (f : (ι → A → ℝ) → A) (r : ι → A → ℝ) (i : ι) :
    0 ≤ vcgPayment f r i := by
  unfold vcgPayment grovesPayment clarkePivot
  have := Finset.le_sup' (fun a => ∑ j : {j // j ≠ i}, others r i j a) (mem_univ (f r))
  simp only [sum_subtype_ne] at this ⊢
  linarith

end Groves

end FortyTwo.Economics.Auctions
