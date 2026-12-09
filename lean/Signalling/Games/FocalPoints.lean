/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.Coordination
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

set_option linter.unusedSectionVars false

/-!
# Focal points as shared codes

Two individuals play the `N`-action pure coordination game of `Coordination`. A *code* is a
labelling `ℓ` of the actions, shared by both; it partitions the actions into classes of equal
label. Without a shared way to tell the actions apart, a strategy can only depend on what the
code distinguishes: it must be unchanged by every relabelling of actions that preserves `ℓ`
(`Invariant ℓ p`). This is the symmetry condition of Crawford and Haller.

* `coord_le`: if every class of the code has at least `m` actions, any invariant strategy
  coordinates (against any strategy of the other individual) with probability at most `1/m`.
* `no_code_uniform`, `no_code_coord`: with no code (all actions alike) the only invariant
  strategy is uniform, and coordination has probability exactly `1/N`, the value
  `Coordination.coordination_prob` counts (`no_code_eq_coordination`).
* `focal_invariant`, `rule_coordinates`: if exactly one action carries a label no other action
  carries, "pick the uniquely labelled action" is an invariant rule; two individuals who follow
  it choose the same action, a strict equilibrium, with probability `1`.
* `code_value`: if the code has exactly one focal action, some invariant strategy
  self-coordinates with probability `1`; with the constant labelling, every invariant strategy
  coordinates with any strategy at `1/N`. A code whose classes all have at least `m ≥ 2`
  actions cannot reach `1` (`coord_le`).
* `same_strategy_counterexample`: invariance is needed. Merely using the same mixed strategy
  does not bound coordination by `1/N`: both picking action `0` coordinates with probability
  `1`.

Author's reading (THESIS): codes are what make selection possible in high-dimensional games;
the payoffs alone leave the actions interchangeable.

## References
* T. C. Schelling, *The Strategy of Conflict*, Harvard University Press (1960).
* R. Sugden, *A theory of focal points*, Economic Journal 105 (1995), 533–550. [verify]
* V. P. Crawford & H. Haller, *Learning how to cooperate: optimal play in repeated
  coordination games*, Econometrica 58 (1990), 571–595. [verify]
-/

open Finset

namespace Unification.Signalling.GameTheory.FocalPoints

noncomputable section

variable {N : ℕ} {β : Type*} [DecidableEq β]

/-- DEFINITION. A mixed strategy over `N` actions. -/
def IsDist (p : Fin N → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- DEFINITION. The strategy depends only on what the code distinguishes: it is unchanged by
every relabelling of the actions that preserves the code. -/
def Invariant (ℓ : Fin N → β) (p : Fin N → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), (∀ i, ℓ (σ i) = ℓ i) → ∀ i, p (σ i) = p i

/-- DEFINITION. Probability that two independent picks with laws `p` and `q` match. -/
def coord (p q : Fin N → ℝ) : ℝ := ∑ i, p i * q i

/-- DEFINITION. Number of actions sharing the label of `i`. -/
def cls (ℓ : Fin N → β) (i : Fin N) : ℕ := (univ.filter fun j => ℓ j = ℓ i).card

/-- DEFINITION. Action `i` is the only one with its label. -/
def Focal (ℓ : Fin N → β) (i : Fin N) : Prop := ∀ j, ℓ j = ℓ i → j = i

/-- DEFINITION. Point mass on action `i`. -/
def delta (i : Fin N) : Fin N → ℝ := fun j => if j = i then 1 else 0

/-- PROVED. An invariant strategy gives equal weight to actions with the same label. -/
theorem const_on_class {ℓ : Fin N → β} {p : Fin N → ℝ} (hp : Invariant ℓ p) {i j : Fin N}
    (hij : ℓ i = ℓ j) : p i = p j := by
  have hσ : ∀ k, ℓ (Equiv.swap i j k) = ℓ k := by
    intro k
    rcases eq_or_ne k i with rfl | hki
    · rw [Equiv.swap_apply_left, hij]
    rcases eq_or_ne k j with rfl | hkj
    · rw [Equiv.swap_apply_right, hij]
    · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have := hp _ hσ i
  rw [Equiv.swap_apply_left] at this
  exact this.symm

/-- PROVED. An invariant strategy puts at most `1/|class|` on each action. -/
theorem mul_cls_le {ℓ : Fin N → β} {p : Fin N → ℝ} (hp : Invariant ℓ p) (hd : IsDist p)
    (i : Fin N) : (cls ℓ i : ℝ) * p i ≤ 1 := by
  have h : ∑ j ∈ univ.filter (fun j => ℓ j = ℓ i), p j = (cls ℓ i : ℝ) * p i := by
    rw [Finset.sum_congr rfl fun j hj => const_on_class hp (Finset.mem_filter.mp hj).2,
      Finset.sum_const, nsmul_eq_mul, cls]
  rw [← h, ← hd.2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun j _ _ => hd.1 j)

/-- PROVED. If every class of the code has at least `m ≥ 1` actions, an invariant strategy
coordinates with any strategy of the other individual with probability at most `1/m`. -/
theorem coord_le {ℓ : Fin N → β} {p q : Fin N → ℝ} (hp : Invariant ℓ p) (hpd : IsDist p)
    (hqd : IsDist q) {m : ℕ} (hm : 0 < m) (hcls : ∀ i, m ≤ cls ℓ i) :
    coord p q ≤ 1 / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpi : ∀ i, p i ≤ 1 / m := by
    intro i
    rw [le_div_iff₀ hm']
    calc p i * m ≤ p i * cls ℓ i :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcls i) (hpd.1 i)
      _ = (cls ℓ i : ℝ) * p i := mul_comm _ _
      _ ≤ 1 := mul_cls_le hp hpd i
  calc coord p q = ∑ i, p i * q i := rfl
    _ ≤ ∑ i, 1 / (m : ℝ) * q i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hpi i) (hqd.1 i)
    _ = 1 / m := by rw [← Finset.mul_sum, hqd.2, mul_one]

/-! ### No code -/

/-- BRIDGE. With no code (every action carries the same label), the only invariant strategy is
uniform. -/
theorem no_code_uniform {p : Fin N → ℝ} (hp : Invariant (fun _ : Fin N => ()) p)
    (hd : IsDist p) (i : Fin N) : p i = 1 / N := by
  have hall : ∀ j, p j = p i := fun j => const_on_class hp rfl
  have hsum := hd.2
  rw [Finset.sum_congr rfl fun j _ => hall j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have hN : (N : ℝ) ≠ 0 := by
    rintro h; rw [h, zero_mul] at hsum; exact zero_ne_one hsum
  field_simp
  linarith

/-- BRIDGE. With no code, an invariant strategy coordinates with any strategy of the other
individual with probability exactly `1/N`. -/
theorem no_code_coord {p q : Fin N → ℝ} (hp : Invariant (fun _ : Fin N => ()) p)
    (hpd : IsDist p) (hqd : IsDist q) : coord p q = 1 / N := by
  unfold coord
  rw [Finset.sum_congr rfl fun i _ => by rw [no_code_uniform hp hpd i], ← Finset.mul_sum, hqd.2,
    mul_one]

/-- PROVED. That is the fraction of matched profiles counted in `Coordination.coordination_prob`. -/
theorem no_code_eq_coordination {d : Fin N → ℝ} (hdpos : ∀ i, 0 < d i) (hN : 0 < N)
    {p q : Fin N → ℝ} (hp : Invariant (fun _ : Fin N => ()) p) (hpd : IsDist p)
    (hqd : IsDist q) :
    coord p q = ((univ.filter fun x : Fin N × Fin N => Coordination.IsPureNE d x.1 x.2).card : ℝ) /
      Fintype.card (Fin N × Fin N) := by
  rw [no_code_coord hp hpd hqd, Coordination.coordination_prob hdpos hN]

/-! ### A focal action -/

/-- PROVED. A point mass is a mixed strategy. -/
theorem delta_dist (i : Fin N) : IsDist (delta i) := by
  refine ⟨fun j => by unfold delta; split_ifs <;> norm_num, ?_⟩
  simp [delta]

/-- PROVED. The point mass on a focal action is invariant: every relabelling that preserves the
code fixes the only action carrying its label. -/
theorem focal_invariant {ℓ : Fin N → β} {i : Fin N} (hi : Focal ℓ i) : Invariant ℓ (delta i) := by
  intro σ hσ j
  have hσi : σ i = i := hi _ (hσ i)
  have hiff : σ j = i ↔ j = i := by
    constructor
    · intro h; rw [← hσi] at h; exact σ.injective h
    · rintro rfl; exact hσi
  simp only [delta, hiff]

/-- PROVED. Two picks of the same point mass always match. -/
theorem coord_delta (i : Fin N) : coord (delta i) (delta i) = 1 := by
  simp [coord, delta]

/-- DEFINITION. The rule "pick the uniquely labelled action", defined when exactly one action
is focal. -/
def rule (ℓ : Fin N → β) (h : ∃! i, Focal ℓ i) : Fin N := Classical.choose h.exists

/-- PROVED. Following the rule is an invariant strategy; two individuals who follow it pick the
same action, with probability `1`, and that action pair is a strict equilibrium of the
coordination game. -/
theorem rule_coordinates (ℓ : Fin N → β) (h : ∃! i, Focal ℓ i) {d : Fin N → ℝ}
    (hdpos : ∀ i, 0 < d i) :
    Invariant ℓ (delta (rule ℓ h)) ∧ coord (delta (rule ℓ h)) (delta (rule ℓ h)) = 1 ∧
      Coordination.IsPureNE d (rule ℓ h) (rule ℓ h) ∧
      (∀ k, k ≠ rule ℓ h → Coordination.u d k (rule ℓ h) < Coordination.u d (rule ℓ h) (rule ℓ h)) ∧
      (∀ k, k ≠ rule ℓ h → Coordination.u d (rule ℓ h) k < Coordination.u d (rule ℓ h) (rule ℓ h)) :=
  ⟨focal_invariant (Classical.choose_spec h.exists), coord_delta _,
    (Coordination.pureNE_iff hdpos _ _).mpr rfl, (Coordination.diag_strict hdpos _).1,
    (Coordination.diag_strict hdpos _).2⟩

/-- PROVED. The value of a code with exactly one focal action: with it, some invariant strategy
self-coordinates with probability `1`; without it, every invariant strategy coordinates with probability `1/N`. -/
theorem code_value (ℓ : Fin N → β) (h : ∃! i, Focal ℓ i) :
    (∃ p, Invariant ℓ p ∧ IsDist p ∧ coord p p = 1) ∧
      ∀ p q : Fin N → ℝ, Invariant (fun _ : Fin N => ()) p → IsDist p → IsDist q →
        coord p q = 1 / N :=
  ⟨⟨_, focal_invariant (Classical.choose_spec h.exists), delta_dist _, coord_delta _⟩,
    fun _ _ hp hpd hqd => no_code_coord hp hpd hqd⟩

/-- ILLUSTRATION. A code with exactly one focal action: of three actions, action `0` is labelled
`0` and the other two are both labelled `1`. -/
theorem example_code : ∃! i, Focal (![0, 1, 1] : Fin 3 → ℕ) i := by
  refine ⟨0, ?_, ?_⟩
  · intro j hj
    fin_cases j <;> simp_all
  · intro y hy
    fin_cases y
    · rfl
    · exact absurd (hy 2 rfl) (by decide)
    · exact absurd (hy 1 rfl) (by decide)

/-- ILLUSTRATION. Invariance is needed: without it, the same strategy for both (both pick action
`0`) coordinates with probability `1`, above `1/N` once `N ≥ 2`. -/
theorem same_strategy_counterexample (hN : 2 ≤ N) :
    IsDist (delta (⟨0, by omega⟩ : Fin N)) ∧
      1 / (N : ℝ) < coord (delta (⟨0, by omega⟩ : Fin N)) (delta ⟨0, by omega⟩) := by
  refine ⟨delta_dist _, ?_⟩
  rw [coord_delta]
  have : (2 : ℝ) ≤ N := by exact_mod_cast hN
  rw [div_lt_one (by linarith)]
  linarith

end

end Unification.Signalling.GameTheory.FocalPoints

#print axioms Unification.Signalling.GameTheory.FocalPoints.coord_le
#print axioms Unification.Signalling.GameTheory.FocalPoints.no_code_coord
#print axioms Unification.Signalling.GameTheory.FocalPoints.no_code_eq_coordination
#print axioms Unification.Signalling.GameTheory.FocalPoints.rule_coordinates
#print axioms Unification.Signalling.GameTheory.FocalPoints.code_value
#print axioms Unification.Signalling.GameTheory.FocalPoints.example_code
#print axioms Unification.Signalling.GameTheory.FocalPoints.same_strategy_counterexample
