/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Consensus versus majority in councils (stylised)

A council of `n` members votes on proposals to change the status quo. Under a quota rule with
threshold `q` a proposal passes iff at least `q` members support it: unanimity is `q = n`, simple
majority is `q = n/2 + 1` (integer division). Members act on their own views; the council is not
an agent.

## Results

* `passes_antitone`, `unanimity_subset_majority`: any proposal that passes under a higher
  threshold passes under a lower one; in particular every change feasible under unanimity is
  feasible under majority (for `n ≥ 1`; with no members unanimity is vacuous and passes
  everything).
* `status_quo_gap_iff`: for `n ≥ 1`, some proposal passes under majority and fails under
  unanimity iff `n ≥ 3` (for one or two members the two rules coincide).
* `expected_passed_antitone`: for any non-negative weights on support profiles (any joint
  distribution of members' views over any list of proposals), the expected number of reforms
  passed is antitone in the threshold.
* `iidWeight`, `passProb_eq`: when each member supports independently with probability `π`
  (profile `t` has weight `∏ (π or 1-π)`), the expected number passed for one proposal equals
  the binomial tail `passProb`.
* `passProb_drop`, `passProb_strictAnti`: for `π ∈ (0, 1)`, raising the
  threshold from `q` to `q + 1` (for `q ≤ n`) lowers it by exactly
  `C(n, q)·π^q·(1-π)^(n-q) > 0`: strictly fewer reforms at every step up to unanimity.

Related: the Condorcet jury theorem computes the same binomial tail at the majority threshold.
It is formalised on the `economics3` branch (`FortyTwo.Economics.Condorcet`), not in this tree,
and is cited, not imported.
-/

namespace Unification.Anthro.Assemblies.Council

open Finset

variable {n : ℕ}

/-- A proposal supported by the members in `t` passes under threshold `q`. -/
def Passes (q : ℕ) (t : Finset (Fin n)) : Prop := q ≤ #t

instance (q : ℕ) (t : Finset (Fin n)) : Decidable (Passes q t) := by
  unfold Passes; infer_instance

theorem passes_antitone {q q' : ℕ} (hqq : q ≤ q') {t : Finset (Fin n)} (h : Passes q' t) :
    Passes q t :=
  le_trans hqq h

/-- **Unanimity's feasible changes are a subset of majority's.** -/
theorem unanimity_subset_majority (hn : 1 ≤ n) :
    {t : Finset (Fin n) | Passes n t} ⊆ {t | Passes (n / 2 + 1) t} :=
  fun _ ht => passes_antitone (by omega) ht

/-- **The status quo gap.** -/
theorem status_quo_gap_iff (hn : 1 ≤ n) :
    (∃ t : Finset (Fin n), Passes (n / 2 + 1) t ∧ ¬ Passes n t) ↔ 3 ≤ n := by
  constructor
  · rintro ⟨t, h1, h2⟩
    unfold Passes at h1 h2
    omega
  · intro h3
    let i : Fin n := ⟨0, by omega⟩
    refine ⟨univ.erase i, ?_, ?_⟩ <;> unfold Passes <;>
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin] <;> omega

/-- Expected number of proposals passed, with weight `μ j t` on proposal `j` drawing support `t`. -/
def expectedPassed {J : Type*} [Fintype J] (μ : J → Finset (Fin n) → ℝ) (q : ℕ) : ℝ :=
  ∑ j, ∑ t, if Passes q t then μ j t else 0

/-- **Expected reforms passed fall as the threshold rises.** -/
theorem expected_passed_antitone {J : Type*} [Fintype J] {μ : J → Finset (Fin n) → ℝ}
    (hμ : ∀ j t, 0 ≤ μ j t) : Antitone (expectedPassed μ) := by
  intro q q' hqq
  unfold expectedPassed
  apply sum_le_sum; intro j _
  apply sum_le_sum; intro t _
  by_cases h' : Passes q' t
  · simp only [h', passes_antitone hqq h', ↓reduceIte, le_refl]
  · simp only [h', ↓reduceIte]; split_ifs
    · exact hμ j t
    · exact le_rfl

/-- Pass probability when each member supports independently with probability `π`. -/
noncomputable def passProb (π : ℝ) (n q : ℕ) : ℝ :=
  ∑ k ∈ Ico q (n + 1), (n.choose k : ℝ) * π ^ k * (1 - π) ^ (n - k)

/-- Weight of a support profile when members support independently with probability `π`. -/
def iidWeight (π : ℝ) (t : Finset (Fin n)) : ℝ := ∏ i, if i ∈ t then π else 1 - π

theorem iidWeight_eq (π : ℝ) (t : Finset (Fin n)) :
    iidWeight π t = π ^ #t * (1 - π) ^ (n - #t) := by
  unfold iidWeight
  rw [prod_ite, prod_const, prod_const]
  have h1 : univ.filter (fun i => i ∈ t) = t := by ext i; simp
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i ∈ t)
  rw [h1, card_univ, Fintype.card_fin] at h2
  rw [h1, show #(univ.filter fun i => i ∉ t) = n - #t by omega]

/-- **The pass probability is the expected number passed for one proposal under independent
support**: summing the profile weights over the passing profiles gives the binomial tail. -/
theorem passProb_eq (π : ℝ) (q : ℕ) :
    expectedPassed (n := n) (J := Unit) (fun _ (t : Finset (Fin n)) => iidWeight π t) q =
      passProb π n q := by
  unfold expectedPassed passProb Passes
  simp only [Finset.univ_unique, Finset.sum_singleton, iidWeight_eq]
  have := sum_powerset_apply_card
    (fun k => if q ≤ k then π ^ k * (1 - π) ^ (n - k) else 0) (x := (univ : Finset (Fin n)))
  rw [powerset_univ, card_univ, Fintype.card_fin] at this
  rw [this, ← sum_filter_add_sum_filter_not (range (n + 1)) (fun k => q ≤ k)]
  rw [sum_eq_zero (s := (range (n + 1)).filter fun k => ¬ q ≤ k)
    (fun k hk => by simp only [mem_filter] at hk; simp [hk.2]), add_zero]
  have hf : (range (n + 1)).filter (fun k => q ≤ k) = Ico q (n + 1) := by
    ext k; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hf]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_Ico] at hk
  simp only [hk.1, ↓reduceIte, nsmul_eq_mul]
  ring

/-- **Raising the threshold by one removes exactly one binomial term.** -/
theorem passProb_drop (π : ℝ) {q : ℕ} (hq : q ≤ n) :
    passProb π n q - passProb π n (q + 1) = (n.choose q : ℝ) * π ^ q * (1 - π) ^ (n - q) := by
  unfold passProb
  rw [sum_eq_sum_Ico_succ_bot (by omega)]
  ring

/-- **Strictly fewer reforms at every step up to unanimity** (`0 < π < 1`). -/
theorem passProb_strictAnti {π : ℝ} (h0 : 0 < π) (h1 : π < 1) {q : ℕ} (hq : q ≤ n) :
    passProb π n (q + 1) < passProb π n q := by
  have := passProb_drop π hq
  have hpos : 0 < (n.choose q : ℝ) * π ^ q * (1 - π) ^ (n - q) := by
    have : 0 < n.choose q := Nat.choose_pos hq
    have : 0 < 1 - π := by linarith
    positivity
  linarith

/-- Witness: three members, `π = 1/2`: majority passes with probability `1/2`, unanimity `1/8`. -/
theorem witness : passProb (1 / 2) 3 2 = 1 / 2 ∧ passProb (1 / 2) 3 3 = 1 / 8 := by
  unfold passProb
  constructor <;> simp [sum_Ico_succ_top, Nat.choose] <;> norm_num

end Unification.Anthro.Assemblies.Council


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
