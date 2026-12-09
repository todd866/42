/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.Enforcement.Dixit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Order without law: the welfare-maximising norm in a close-knit group

R. C. Ellickson (1991), *Order without Law: How Neighbors Settle Disputes*, Harvard University
Press. Ellickson's hypothesis: members of a close-knit group develop informal norms whose content
serves to maximise the members' aggregate welfare. The general hypothesis is a THESIS here. What is
proved is a stylised exact version.

## The model

* A finite group of members `i`. A *norm* `N` (from any type of candidate norms) gives member `i`
  a per-period payoff `b N i`, and `g N i ≥ 0` is the most `i` can gain in one period by breaking
  it. A member who is seen breaking the norm is shunned and gets `π i` per period thereafter.
* Members can make informal side payments `τ` with `∑ τ = 0` (budget balance). A member who breaks
  the norm may also withhold a payment due, so the gain from breaking is
  `g N i + max 0 (-τ i)`.
* A violation is seen by the group with probability `r` (close-knit: `r = 1`). In the engine of
  `Reputation` member `i` faces keep `(b N i + τ i - π i, δ)`,
  break `(b N i + τ i - π i + g N i + max 0 (-τ i), δ(1 - r))`; this is `Dixit.community`.

## Results

* `transfers_exist_iff`: budget-balanced side payments that leave every member strictly better off
  than being shunned exist for norm `N` iff `∑ π < ∑ b N` (and the group is nonempty).
* `welfare_max_norm_sustainable` (PROVED): let `N⋆` maximise aggregate welfare `∑ᵢ b N i`. If *any*
  norm can be supported in this sense (`∑ π < ∑ b N`), then there are side payments `τ` and a
  patience threshold `δ₀ < 1` such that, with violations seen (`r = 1`), keeping `N⋆` with `τ` is
  optimal among all plans for every member whenever `δ₀ ≤ δ < 1`.
* `inefficient_norm_sustainable` (ILLUSTRATION, witness): a norm that does not maximise welfare can
  also be sustainable, and by the same mechanism: breaking it pays one period, shunning deters
  that only for patient members and only when violations are seen. Where the inefficient norm is
  kept, so is the welfare-superior one. Repetition and observation make *a* norm sustainable, not
  only the best one; that is why the broad hypothesis stays THESIS.

With partial observation (`r < 1`) the threshold rises (`Dixit.community_sustainable_iff`): close
knit is what makes the welfare-maximising norm enforceable without law.
-/

namespace FortyTwo.Law.Enforcement.Ellickson

open Finset FortyTwo.Law.Enforcement.Reputation FortyTwo.Law.Enforcement.Dixit

noncomputable section

variable {ι Norm : Type*} [Fintype ι]

/-- DEFINITION. Member `i` keeps the norm `N` with side payments `τ` optimally among all plans,
when violations are seen with probability `r`. -/
def Keeps (b g : Norm → ι → ℝ) (π τ : ι → ℝ) (δ r : ℝ) (N : Norm) (i : ι) : Prop :=
  Sustainable (b N i + τ i - π i) (g N i + max 0 (-τ i)) δ r

/-- **PROVED. Side payments that beat shunning for everyone exist iff aggregate welfare exceeds
aggregate shunning payoffs.** (For a nonempty group.) -/
theorem transfers_exist_iff [Nonempty ι] (b : ι → ℝ) (π : ι → ℝ) :
    (∃ τ : ι → ℝ, ∑ i, τ i = 0 ∧ ∀ i, π i < b i + τ i) ↔ ∑ i, π i < ∑ i, b i := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    have := sum_lt_sum_of_nonempty univ_nonempty fun i _ => h i
    rw [sum_add_distrib, hτ, add_zero] at this
    exact this
  · intro h
    set S := ∑ i, b i - ∑ i, π i
    have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    refine ⟨fun i => π i - b i + S / Fintype.card ι, ?_, fun i => ?_⟩
    · rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
      field_simp
      ring
    · have : 0 < S / Fintype.card ι := div_pos (by simp only [S]; linarith) hn
      linarith

/-- **PROVED. In a close-knit group the welfare-maximising norm is sustainable for patient
members whenever any norm is supportable.** -/
theorem welfare_max_norm_sustainable {b g : Norm → ι → ℝ} {π : ι → ℝ} {Nstar : Norm}
    (hg : ∀ N i, 0 ≤ g N i)
    (hmax : ∀ N, ∑ i, b N i ≤ ∑ i, b Nstar i)
    (hsome : ∃ N, ∑ i, π i < ∑ i, b N i) :
    ∃ τ : ι → ℝ, ∑ i, τ i = 0 ∧ ∃ δ₀ < 1, ∀ δ, δ₀ ≤ δ → δ < 1 →
      ∀ i, Keeps b g π τ δ 1 Nstar i := by
  obtain ⟨N, hN⟩ := hsome
  have hstar : ∑ i, π i < ∑ i, b Nstar i := hN.trans_le (hmax N)
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hstar
  set S := ∑ i, b Nstar i - ∑ i, π i with hS
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set s := S / Fintype.card ι with hs
  have hspos : 0 < s := div_pos (by rw [hS]; linarith) hn
  set τ : ι → ℝ := fun i => π i - b Nstar i + s with hτ
  have hτsum : ∑ i, τ i = 0 := by
    rw [hτ]
    simp only
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, hs, hS]
    field_simp
    ring
  have hsurplus : ∀ i, b Nstar i + τ i - π i = s := fun i => by rw [hτ]; ring
  set G : ι → ℝ := fun i => g Nstar i + max 0 (-τ i) with hG
  have hG0 : ∀ i, 0 ≤ G i := fun i => add_nonneg (hg _ _) (le_max_left _ _)
  set Gt := ∑ i, G i with hGt
  have hGt0 : 0 ≤ Gt := sum_nonneg fun i _ => hG0 i
  refine ⟨τ, hτsum, Gt / (Gt + s), (div_lt_one (by linarith)).2 (by linarith),
    fun δ hδ hδ1 i => ?_⟩
  have hδ0 : 0 ≤ δ := le_trans (div_nonneg hGt0 (by linarith)) hδ
  unfold Keeps
  rw [hsurplus, community_sustainable_iff hspos.le hδ0 hδ1 zero_le_one le_rfl]
  have hGi : G i ≤ Gt := single_le_sum (fun j _ => hG0 j) (mem_univ i)
  rw [div_le_iff₀ (by linarith)] at hδ
  have : (1 - δ) * G i ≤ (1 - δ) * Gt := mul_le_mul_of_nonneg_left hGi (by linarith)
  show (1 - δ) * G i ≤ δ * 1 * s
  nlinarith

/-- **ILLUSTRATION (witness). A norm that does not maximise welfare can also be sustainable.**
Two members, two norms: under norm `false` each gets `1`, under norm `true` each gets `2`;
breaking either gains `1` for one period; shunning pays `0`; no side payments. Norm `false` has
lower welfare. With violations seen (`r = 1`) both members keep it optimally for every
`δ ∈ [1/2, 1)`, where the welfare-superior norm `true` is kept as well; for `δ < 1/2` they break
it; and if violations are never seen (`r = 0`) they break it at every patience. -/
theorem inefficient_norm_sustainable :
    let b : Bool → Fin 2 → ℝ := fun N _ => if N then 2 else 1
    let g : Bool → Fin 2 → ℝ := fun _ _ => 1
    (∑ i, b false i < ∑ i, b true i) ∧
      (∀ δ, 1 / 2 ≤ δ → δ < 1 → ∀ i, Keeps b g (fun _ => 0) (fun _ => 0) δ 1 false i ∧
        Keeps b g (fun _ => 0) (fun _ => 0) δ 1 true i) ∧
      (∀ δ, 0 ≤ δ → δ < 1 / 2 → ∀ i, ¬ Keeps b g (fun _ => 0) (fun _ => 0) δ 1 false i) ∧
      (∀ δ, 0 ≤ δ → δ < 1 → ∀ i, ¬ Keeps b g (fun _ => 0) (fun _ => 0) δ 0 false i) := by
  intro b g
  refine ⟨by simp [b], fun δ hδ hδ1 i => ⟨?_, ?_⟩, fun δ hδ0 hδ i => ?_, fun δ hδ0 hδ1 i => ?_⟩
  · unfold Keeps
    rw [community_sustainable_iff (by simp [b]) (by linarith) hδ1 zero_le_one le_rfl]
    simp [b, g]
    linarith
  · unfold Keeps
    rw [community_sustainable_iff (by simp [b]) (by linarith) hδ1 zero_le_one le_rfl]
    simp [b, g]
    linarith
  · unfold Keeps
    rw [community_sustainable_iff (by simp [b]) hδ0 (by linarith) zero_le_one le_rfl]
    simp [b, g]
    linarith
  · unfold Keeps
    rw [community_sustainable_iff (by simp [b]) hδ0 hδ1 le_rfl zero_le_one]
    simp [b, g]
    linarith

end

end FortyTwo.Law.Enforcement.Ellickson
