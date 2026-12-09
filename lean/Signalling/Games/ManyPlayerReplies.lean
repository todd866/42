/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.ArgmaxUniform
import Signalling.Games.RandomGames
import Signalling.Games.IndependentReplies
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option linter.unusedSectionVars false

/-!
# Random games with any number of players, from i.i.d. payoffs

Finitely many players `k : ι`; player `k` has `n k ≥ 1` actions. For each player `k` and each
profile `o` of the others' actions, player `k`'s payoffs form a vector `ω k o ∈ ℝ^{n k}` (the
payoff to each of `k`'s actions against `o`). All entries of all these vectors are i.i.d. with
a law `ν` on `ℝ` that gives every single point probability `0` (`law ν`).

* `draw_prob`: for every draw `F` (a best reply for every player at every profile of the
  others, the objects of `RandomGames.BR`), the strict best replies equal `F` with probability
  `1/|BR|`: the best-reply draw is uniform, exactly the model `RandomGames` assumes, so best
  replies are independent and uniform across players and profiles.
* `ne_prob`: each profile is a pure Nash equilibrium (weak inequalities) with probability
  exactly `∏ₖ 1/n k`.
* `expected_numPureNE`: the expected number of pure Nash equilibria is exactly `1`.
* `isPureNE_iff_isNE`, `expected_eq_model`: when the strict best replies are a draw `F`, the
  payoff game's pure equilibria are exactly `F`'s; so the expected count equals the model
  average `(Σ_F numNE F)/|BR|`, and `expected_one_via_model` recovers `1` from
  `RandomGames.expected_one`, which is thereby derived from the payoffs.
* `draw_indep`: the probability of a draw is the product of the single best-reply
  probabilities.

## References
* M. Dresher, *Probability of a pure equilibrium point in n-person games*, J. Comb. Theory 8
  (1970), 134–145. [verify]
* I. Y. Powers, *Limiting distributions of the number of pure strategy Nash equilibria in
  N-person games*, Int. J. Game Theory 19 (1990), 277–286. [verify]
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Unification.Signalling.GameTheory.ManyPlayerReplies

open ArgmaxUniform RandomGames

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ)

/-- DEFINITION. Player `k`'s actions. -/
abbrev Act (k : ι) := Fin (n k)

/-- DEFINITION. Payoffs: for each player and each profile of the others, a payoff vector over
that player's actions. -/
abbrev Payoffs := ∀ k, Others (Act n) k → (Fin (n k) → ℝ)

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- DEFINITION. All payoff entries i.i.d. with law `ν`. -/
noncomputable def law : Measure (Payoffs n) :=
  Measure.pi fun k => Measure.pi fun _ : Others (Act n) k => Measure.pi fun _ : Fin (n k) => ν

instance : IsProbabilityMeasure (law n ν) := by unfold law; infer_instance

theorem law_eval (k : ι) (o : Others (Act n) k) {S : Set (Fin (n k) → ℝ)}
    (hS : MeasurableSet S) :
    law n ν {ω : Payoffs n | ω k o ∈ S} = (Measure.pi fun _ : Fin (n k) => ν) S := by
  have h1 : MeasurePreserving (Function.eval k) (law n ν)
      (Measure.pi fun _ : Others (Act n) k => Measure.pi fun _ : Fin (n k) => ν) :=
    measurePreserving_eval _ k
  have hmp := (measurePreserving_eval
    (fun _ : Others (Act n) k => Measure.pi fun _ : Fin (n k) => ν) o).comp h1
  exact hmp.measure_preimage hS.nullMeasurableSet

variable [NullSingletonClass ν]

/-! ### The draw of best replies is uniform -/

/-- DEFINITION. The strict best replies equal the draw `F` at every profile, for every player. -/
def DrawSet (F : BR (Act n)) : Set (Payoffs n) := {ω | ∀ k o, ω k o ∈ Wins (F k o)}

/-- BRIDGE. Each draw has probability `∏ₖ ∏ₒ 1/n k`. -/
theorem draw_prob_prod (hn : ∀ k, 0 < n k) (F : BR (Act n)) :
    law n ν (DrawSet n F) = ∏ k, ∏ _o : Others (Act n) k, ((n k : ℝ≥0∞))⁻¹ := by
  have : DrawSet n F = univ.pi fun k => univ.pi fun o => Wins (F k o) := by
    ext ω; simp [DrawSet]
  rw [this, law, Measure.pi_pi]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun o _ => iid_argmax_uniform ν (hn k) _

/-- BRIDGE. The best-reply draw is uniform over all `|BR|` draws: the model of
`RandomGames` is induced by i.i.d. payoffs. -/
theorem draw_prob (hn : ∀ k, 0 < n k) (F : BR (Act n)) :
    (Fintype.card (BR (Act n)) : ℝ≥0∞) * law n ν (DrawSet n F) = 1 := by
  rw [draw_prob_prod n ν hn, Fintype.card_pi]
  simp only [Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun o _ => ?_
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (hn k).ne') (ENNReal.natCast_ne_top _)

/-- BRIDGE. Independence: the probability of a draw is the product, over every player and every
profile of the others, of the probability of that one best reply. -/
theorem draw_indep (hn : ∀ k, 0 < n k) (F : BR (Act n)) :
    law n ν (DrawSet n F) = ∏ k, ∏ o, law n ν {ω : Payoffs n | ω k o ∈ Wins (F k o)} := by
  rw [draw_prob_prod n ν hn]
  refine Finset.prod_congr rfl fun k _ => Finset.prod_congr rfl fun o _ => ?_
  rw [law_eval n ν k o (measurableSet_wins _), iid_argmax_uniform ν (hn k)]

/-! ### Pure equilibria -/

/-- DEFINITION. `s` is a pure Nash equilibrium (weak inequalities). -/
def IsPureNE (ω : Payoffs n) (s : ∀ k, Act n k) : Prop :=
  ∀ k a, ω k (restrict (Act n) s k) a ≤ ω k (restrict (Act n) s k) (s k)

/-- DEFINITION. The event that `s` is a pure Nash equilibrium. -/
def NESet (s : ∀ k, Act n k) : Set (Payoffs n) := {ω | IsPureNE n ω s}

open Classical in
/-- DEFINITION. The number of pure Nash equilibria. -/
noncomputable def numPureNE (ω : Payoffs n) : ℕ :=
  (Finset.univ.filter fun s : (∀ k, Act n k) => IsPureNE n ω s).card

theorem measurableSet_NESet (s : ∀ k, Act n k) : MeasurableSet (NESet n s) := by
  have : NESet n s = ⋂ k, ⋂ a, {ω : Payoffs n |
      ω k (restrict (Act n) s k) a ≤ ω k (restrict (Act n) s k) (s k)} := by
    ext ω; simp [NESet, IsPureNE]
  rw [this]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun a => measurableSet_le ?_ ?_ <;>
    exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (measurable_pi_apply k))

/-- BRIDGE. Each profile is a pure Nash equilibrium with probability exactly `∏ₖ 1/n k`. -/
theorem ne_prob (hn : ∀ k, 0 < n k) (s : ∀ k, Act n k) :
    law n ν (NESet n s) = ∏ k, ((n k : ℝ≥0∞))⁻¹ := by
  set S : Set (Payoffs n) := {ω | ∀ k, ω k (restrict (Act n) s k) ∈ Wins (s k)}
  set T : Set (Payoffs n) := ⋃ k, {ω | ω k (restrict (Act n) s k) ∈ Ties}
  have hS : law n ν S = ∏ k, ((n k : ℝ≥0∞))⁻¹ := by
    have : S = univ.pi fun k => (Function.eval (restrict (Act n) s k)) ⁻¹' Wins (s k) := by
      ext ω; simp [S]
    rw [this, law, Measure.pi_pi]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [(measurePreserving_eval _ _).measure_preimage (measurableSet_wins _).nullMeasurableSet,
      iid_argmax_uniform ν (hn k)]
  have hT : law n ν T = 0 := by
    refine measure_iUnion_null fun k => ?_
    rw [law_eval n ν k _ IndependentReplies.measurableSet_ties, pi_no_ties]
  have hsub : S ⊆ NESet n s := by
    intro ω h k a
    by_cases ha : a = s k
    · rw [ha]
    · exact (h k a ha).le
  have hsup : NESet n s ⊆ S ∪ T := by
    intro ω h
    by_cases hw : ∀ k, ω k (restrict (Act n) s k) ∈ Wins (s k)
    · exact Or.inl hw
    · right
      push Not at hw
      obtain ⟨k, hk⟩ := hw
      simp only [Wins, Set.mem_ofPred_eq, not_forall] at hk
      obtain ⟨a, ha, hlt⟩ := hk
      exact Set.mem_iUnion.mpr ⟨k, a, s k, ha, le_antisymm (h k a) (not_lt.mp hlt)⟩
  refine le_antisymm ?_ ?_
  · calc law n ν (NESet n s) ≤ law n ν (S ∪ T) := measure_mono hsup
      _ ≤ law n ν S + law n ν T := measure_union_le _ _
      _ = _ := by rw [hT, add_zero, hS]
  · rw [← hS]; exact measure_mono hsub

/-- BRIDGE. With i.i.d. payoffs from a law giving every point probability `0`, the expected
number of pure Nash equilibria of a game with any finite number of players is exactly `1`. -/
theorem expected_numPureNE (hn : ∀ k, 0 < n k) :
    ∫⁻ ω, (numPureNE n ω : ℝ≥0∞) ∂(law n ν) = 1 := by
  classical
  have hcount : ∀ ω : Payoffs n, (numPureNE n ω : ℝ≥0∞) =
      ∑ s : (∀ k, Act n k), (NESet n s).indicator 1 ω := by
    intro ω
    unfold numPureNE
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : IsPureNE n ω s
    · have h' : ω ∈ NESet n s := h
      simp [h, Set.indicator_of_mem h']
    · have h' : ω ∉ NESet n s := h
      simp [h, Set.indicator_of_notMem h']
  simp_rw [hcount]
  rw [lintegral_finsetSum _ fun s _ => measurable_one.indicator (measurableSet_NESet n s)]
  simp only [lintegral_indicator_one (measurableSet_NESet n _), ne_prob n ν hn,
    Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun k _ =>
    ENNReal.mul_inv_cancel (by exact_mod_cast (hn k).ne') (ENNReal.natCast_ne_top _)

/-! ### The link to the best-reply model -/

/-- PROVED. When the strict best replies are the draw `F`, the pure Nash equilibria of the payoff
game are exactly the equilibria of `F` in the sense of `RandomGames.IsNE`. -/
theorem isPureNE_iff_isNE {F : BR (Act n)} {ω : Payoffs n} (hω : ω ∈ DrawSet n F)
    (s : ∀ k, Act n k) : IsPureNE n ω s ↔ IsNE (Act n) F s := by
  constructor
  · intro h k
    by_contra hne
    have hlt := hω k (restrict (Act n) s k) (s k) (Ne.symm hne)
    have hle := h k (F k (restrict (Act n) s k))
    linarith
  · intro h k a
    by_cases ha : a = s k
    · rw [ha]
    · have hw := hω k (restrict (Act n) s k)
      rw [h k] at hw
      exact (hw a ha).le

/-- PROVED. So on that event the two counts agree. -/
theorem numPureNE_eq {F : BR (Act n)} {ω : Payoffs n} (hω : ω ∈ DrawSet n F) :
    numPureNE n ω = numNE (Act n) F := by
  classical
  unfold numPureNE numNE
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact isPureNE_iff_isNE n hω s

theorem measurableSet_drawSet (F : BR (Act n)) : MeasurableSet (DrawSet n F) := by
  have : DrawSet n F = univ.pi fun k => univ.pi fun o => Wins (F k o) := by
    ext ω; simp [DrawSet]
  rw [this]
  exact MeasurableSet.univ_pi fun k => MeasurableSet.univ_pi fun o => measurableSet_wins _

theorem drawSet_disjoint : Pairwise (Function.onFun Disjoint (DrawSet n)) := by
  intro F G hFG
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hFG
  obtain ⟨o, ho⟩ := Function.ne_iff.mp hk
  rw [Function.onFun, Set.disjoint_left]
  intro ω hF hG
  exact Set.disjoint_left.mp (wins_disjoint ho) (hF k o) (hG k o)

/-- PROVED. Almost surely the strict best replies form some draw. -/
theorem ae_mem_drawSet (hn : ∀ k, 0 < n k) : ∀ᵐ ω ∂(law n ν), ω ∈ ⋃ F, DrawSet n F := by
  rw [ae_iff]
  refine measure_mono_null (t := ⋃ k, ⋃ o, {ω : Payoffs n | ω k o ∈ Ties}) ?_ ?_
  · intro ω hω
    by_contra hT
    simp only [Set.mem_iUnion, not_exists] at hT
    apply hω
    have hw : ∀ k o, ∃ i, ω k o ∈ Wins i := fun k o =>
      Set.mem_iUnion.mp (compl_ties_subset (hn k) (hT k o))
    exact Set.mem_iUnion.mpr ⟨fun k o => Classical.choose (hw k o),
      fun k o => Classical.choose_spec (hw k o)⟩
  · refine measure_iUnion_null fun k => measure_iUnion_null fun o => ?_
    rw [law_eval n ν k o IndependentReplies.measurableSet_ties, pi_no_ties]

/-- PROVED. The expected number of pure equilibria of the payoff game is the average, over
uniformly drawn best-reply functions, of the number of equilibria of the draw. Its numerator is
the sum that `RandomGames.expected_one` evaluates. -/
theorem expected_eq_model (hn : ∀ k, 0 < n k) :
    ∫⁻ ω, (numPureNE n ω : ℝ≥0∞) ∂(law n ν) =
      (∑ F : BR (Act n), (numNE (Act n) F : ℝ≥0∞)) * ((Fintype.card (BR (Act n)) : ℝ≥0∞))⁻¹ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_drawSet n ν hn),
    lintegral_iUnion (measurableSet_drawSet n) (drawSet_disjoint n), tsum_fintype,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [setLIntegral_congr_fun (g := fun _ => (numNE (Act n) F : ℝ≥0∞)) (measurableSet_drawSet n F)
      (fun ω hω => by simp only [numPureNE_eq n hω]),
    setLIntegral_const]
  congr 1
  have h := draw_prob n ν hn F
  have hc : (Fintype.card (BR (Act n)) : ℝ≥0∞) ≠ 0 := by
    have : ∀ k, Nonempty (Act n k) := fun k => ⟨⟨0, hn k⟩⟩
    exact_mod_cast Fintype.card_ne_zero
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h)

/-- BRIDGE. Hence, by `RandomGames.expected_one`, the expected number is `1` (agreeing with
`expected_numPureNE`, which computes it directly). -/
theorem expected_one_via_model (hn : ∀ k, 0 < n k) :
    ∫⁻ ω, (numPureNE n ω : ℝ≥0∞) ∂(law n ν) = 1 := by
  have : ∀ k, Nonempty (Act n k) := fun k => ⟨⟨0, hn k⟩⟩
  rw [expected_eq_model n ν hn]
  have h := expected_one (Act n)
  have hsum : (∑ F : BR (Act n), (numNE (Act n) F : ℝ≥0∞)) = Fintype.card (BR (Act n)) := by
    exact_mod_cast h
  rw [hsum]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

end Unification.Signalling.GameTheory.ManyPlayerReplies

#print axioms Unification.Signalling.GameTheory.ManyPlayerReplies.draw_prob
#print axioms Unification.Signalling.GameTheory.ManyPlayerReplies.draw_indep
#print axioms Unification.Signalling.GameTheory.ManyPlayerReplies.ne_prob
#print axioms Unification.Signalling.GameTheory.ManyPlayerReplies.expected_numPureNE
#print axioms Unification.Signalling.GameTheory.ManyPlayerReplies.expected_eq_model
#print axioms Unification.Signalling.GameTheory.ManyPlayerReplies.expected_one_via_model
