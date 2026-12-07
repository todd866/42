import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Unification.Signalling.Record
import Unification.Signalling.Resolution

set_option linter.unusedSectionVars false

/-!
# Signals aimed at a resolution

A signal in this file carries a target, `character` or `trajectory`, and a
chain.

A character signal publishes the stationary distribution and leaves every
action available. The i.i.d. uniform chain is the witness: the published law
is uniform, the entropy rate is `log` of the alphabet, and every kernel
entry is positive. The same published law is also the stationary
distribution of the deterministic cycle, whose entropy rate is zero
(`published_character_leaves_rate_free`). Publishing the character does not
fix the next action.

A trajectory signal is a commitment to a surviving set. The chain it carries
is i.i.d. uniform on that set, so inside the set the next action is still
as uncertain as the set allows, and outside the set the kernel is zero.
`commitment_lowers_rate_bound`: every chain supported on a set of `n - m`
survivors has entropy rate at most `log (n - m)`, the i.i.d. chain on the
survivors meets the bound, and the drop from the full-alphabet ceiling
`log n` is `log (n / (n - m))`. `commitment_price_eq_record` is that drop
beside `Record.commitment_record_nats`.

Ruling out every action but one forces the entropy rate to zero
(`singleton_commitment_rate_zero`). A surviving set of size at least two
still has positive entropy rate (`partial_commitment_rate_pos`). The
commitment prices the repertoire. It fixes the next action when one action
remains.
-/

namespace Unification.Signalling.ByResolution

open Finset Unification.Landauer Unification.Signalling.Resolution
open Unification.Signalling.Record
open scoped BigOperators

noncomputable section

/-- Which resolution a signal is aimed at. -/
inductive Resolution
  | character
  | trajectory
  deriving DecidableEq

/-- A signal names its resolution and the action chain it leaves in place. -/
structure SignalAt (A : Type*) [Fintype A] [DecidableEq A] where
  target : Resolution
  chain : ActionChain A

/-- I.i.d. uniform on a nonempty set. Every distribution of this form is stationary. -/
def supportedIid {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S.Nonempty) :
    ActionChain (Fin n) where
  kernel _ := ProbDist.uniformOn S hS
  stationary := ProbDist.uniformOn S hS
  isStationary y := by
    rw [← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]

theorem supportedIid_rate {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S.Nonempty) :
    entropyRate (supportedIid S hS) = Real.log (S.card : ℝ) := by
  unfold entropyRate supportedIid
  simp_rw [shannonEntropy_uniformOn S hS]
  rw [← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]

theorem supportedIid_rules_out {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S.Nonempty)
    {x y : Fin n} (hy : y ∉ S) :
    ((supportedIid S hS).kernel x).prob y = 0 := by
  simp [supportedIid, ProbDist.uniformOn, hy]

/-- The handicap shape: the signal's target is character, the chain is i.i.d.
uniform, and no action has been removed from the kernel. -/
def characterSignal (k : ℕ) : SignalAt (Fin (k + 2)) where
  target := .character
  chain := iidUniform k

theorem character_signal_leaves_trajectory_open (k : ℕ) :
    (characterSignal k).target = .character ∧
      hKnowledge (characterSignal k).chain = ProbDist.uniform ∧
        entropyRate (characterSignal k).chain = Real.log (k + 2 : ℝ) ∧
          ∀ x y : Fin (k + 2), ((characterSignal k).chain.kernel x).prob y ≠ 0 := by
  refine ⟨rfl, rfl, iidUniform_rate k, ?_⟩
  intro x y
  change (Fintype.card (Fin (k + 2)) : ℝ)⁻¹ ≠ 0
  exact inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The cycle and the i.i.d. chain publish one stationary law and two rates. -/
theorem published_character_leaves_rate_free (k : ℕ) :
    hKnowledge (detCycle k) = hKnowledge (characterSignal k).chain ∧
      entropyRate (detCycle k) = 0 ∧
        entropyRate (characterSignal k).chain = Real.log (k + 2 : ℝ) := by
  refine ⟨rfl, detCycle_rate k, iidUniform_rate k⟩

/-- A commitment names the surviving set and aims at the trajectory. -/
def commitmentSignal {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S.Nonempty) :
    SignalAt (Fin n) where
  target := .trajectory
  chain := supportedIid S hS

theorem commitment_rules_out {n : ℕ} [NeZero n] (S : Finset (Fin n)) (hS : S.Nonempty)
    {x y : Fin n} (hy : y ∉ S) :
    ((commitmentSignal S hS).chain.kernel x).prob y = 0 := by
  simpa [commitmentSignal] using supportedIid_rules_out S hS (x := x) hy

/-- Every chain on `Fin n` has entropy rate at most `log n`, and the i.i.d.
uniform chain on the whole alphabet meets it. -/
theorem alphabet_ceiling {n : ℕ} [NeZero n] (C : ActionChain (Fin n)) :
    entropyRate C ≤ Real.log (n : ℝ) := by
  simpa [Fintype.card_fin] using entropyRate_le_log_card C

theorem alphabet_ceiling_attained {n : ℕ} [NeZero n] :
    entropyRate (supportedIid (Finset.univ : Finset (Fin n)) Finset.univ_nonempty) =
      Real.log (n : ℝ) := by
  rw [supportedIid_rate]
  simp

/-- Ruling out `m` of `n` actions: the entropy-rate ceiling falls from
`log n` to `log (n - m)`, the i.i.d. chain on any surviving set of that
cardinality meets the new ceiling, and the drop in the ceiling is
`log (n / (n - m))`. -/
theorem commitment_lowers_rate_bound {n m : ℕ} [NeZero n] (hn : 0 < n) (hm : m < n)
    (S : Finset (Fin n)) (hcard : S.card = n - m) (hS : S.Nonempty)
    (C : ActionChain (Fin n)) (hsupp : ∀ x, C.stationary.prob x ≠ 0 → x ∈ S) :
    entropyRate C ≤ Real.log ((n - m : ℕ) : ℝ) ∧
      entropyRate (supportedIid S hS) = Real.log ((n - m : ℕ) : ℝ) ∧
        Real.log (n : ℝ) - Real.log ((n - m : ℕ) : ℝ) =
          Real.log ((n : ℝ) / ((n - m : ℕ) : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hle := entropyRate_le_log_support C S hsupp
    rw [hcard] at hle
    exact hle
  · rw [supportedIid_rate, hcard]
  · have hmpos : 0 < n - m := Nat.sub_pos_of_lt hm
    exact (Real.log_div (Nat.cast_ne_zero.mpr hn.ne')
      (Nat.cast_ne_zero.mpr hmpos.ne')).symm

/-- The drop in the entropy-rate ceiling is the record
`Record.commitment_record_nats`. -/
theorem commitment_price_eq_record {bath : ThermalBath} (R : CommitmentRecord bath) :
    Real.log (R.n : ℝ) - Real.log ((R.n - R.m : ℕ) : ℝ) =
      shannonEntropy R.proc.initial - shannonEntropy R.proc.final := by
  have hmpos : 0 < R.n - R.m := Nat.sub_pos_of_lt R.hm
  have hdrop : Real.log (R.n : ℝ) - Real.log ((R.n - R.m : ℕ) : ℝ) =
      Real.log ((R.n : ℝ) / ((R.n - R.m : ℕ) : ℝ)) :=
    (Real.log_div (Nat.cast_ne_zero.mpr R.hn.ne')
      (Nat.cast_ne_zero.mpr hmpos.ne')).symm
  rw [hdrop, commitment_record_nats]

/-- One survivor: every chain supported there has entropy rate zero. -/
theorem singleton_commitment_rate_zero {n : ℕ} [NeZero n] (C : ActionChain (Fin n))
    (S : Finset (Fin n)) (hcard : S.card = 1)
    (hsupp : ∀ x, C.stationary.prob x ≠ 0 → x ∈ S) :
    entropyRate C = 0 := by
  have hle := entropyRate_le_log_support C S hsupp
  rw [hcard] at hle
  have hlog : Real.log ((1 : ℕ) : ℝ) = 0 := Real.log_one
  rw [hlog] at hle
  exact le_antisymm hle (entropyRate_nonneg C)

/-- Two or more survivors: the committed i.i.d. chain still has positive
entropy rate. The ceiling has fallen and the next action is not fixed. -/
theorem partial_commitment_rate_pos {n : ℕ} [NeZero n] (S : Finset (Fin n))
    (hS : S.Nonempty) (hcard : 2 ≤ S.card) :
    0 < entropyRate (supportedIid S hS) := by
  rw [supportedIid_rate]
  have hlt : (1 : ℝ) < (S.card : ℝ) :=
    Nat.cast_lt.mpr (lt_of_lt_of_le one_lt_two hcard)
  exact Real.log_pos hlt

/-- Removing at least one action strictly lowers the attainable entropy rate
of the i.i.d. chain, which is the character's repertoire under that kernel. -/
theorem commitment_shrinks_repertoire {n m : ℕ} [NeZero n] (hm : 0 < m) (hmn : m < n)
    (S : Finset (Fin n)) (hcard : S.card = n - m) (hS : S.Nonempty) :
    entropyRate (supportedIid S hS) <
      entropyRate (supportedIid (Finset.univ : Finset (Fin n)) Finset.univ_nonempty) := by
  have hfull := alphabet_ceiling_attained (n := n)
  rw [supportedIid_rate, hcard, hfull]
  have hlt : (n - m : ℕ) < n := Nat.sub_lt (NeZero.pos n) hm
  have hpos : (0 : ℕ) < n - m := Nat.sub_pos_of_lt hmn
  exact Real.log_lt_log (Nat.cast_pos.mpr hpos) (Nat.cast_lt.mpr hlt)

end

end Unification.Signalling.ByResolution

#print axioms Unification.Signalling.ByResolution.supportedIid_rate
#print axioms Unification.Signalling.ByResolution.supportedIid_rules_out
#print axioms Unification.Signalling.ByResolution.character_signal_leaves_trajectory_open
#print axioms Unification.Signalling.ByResolution.published_character_leaves_rate_free
#print axioms Unification.Signalling.ByResolution.commitment_rules_out
#print axioms Unification.Signalling.ByResolution.alphabet_ceiling
#print axioms Unification.Signalling.ByResolution.alphabet_ceiling_attained
#print axioms Unification.Signalling.ByResolution.commitment_lowers_rate_bound
#print axioms Unification.Signalling.ByResolution.commitment_price_eq_record
#print axioms Unification.Signalling.ByResolution.singleton_commitment_rate_zero
#print axioms Unification.Signalling.ByResolution.partial_commitment_rate_pos
#print axioms Unification.Signalling.ByResolution.commitment_shrinks_repertoire
