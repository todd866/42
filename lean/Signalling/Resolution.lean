import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Unification.Landauer
import Unification.TimeFromReversibleWhole

set_option linter.unusedSectionVars false

/-!
# Self-knowledge by resolution

Self-knowledge is a variably dimensional thing. One may know
oneself in the high-dimensional sense at the expense of low-dimensional
instability, or conversely.

The agent's own action is a finite Markov chain. Two resolutions:

* **H**, character. Exact knowledge of the stationary distribution, the
  invariant law of the agent's behaviour. Its Shannon entropy is the
  entropy of that character. `hKnowledge` is the stationary field; the
  invariance proof is part of the chain.
* **L**, trajectory. The stationary conditional entropy
  `H(Xₜ₊₁ | Xₜ) = ∑_x π(x) H(P(x, ·))`, which is the entropy rate of a
  stationary Markov chain. Zero is a next action determined by the
  present state. `log` of the alphabet is a next action that the present
  state does not help forecast.

What is proved about a trade-off:

* `entropyRate_le_log_support`. A stationary distribution supported on
  `n` states has entropy rate at most `log n`. The same ceiling bounds
  the character entropy, by
  `TimeFromReversibleWhole.shannonEntropy_le_log_support`.
* `zero_rate_structured`. Entropy rate zero means that every state in
  the support has a point-mass kernel.
* `unstructured_not_predictable`. The i.i.d. uniform kernel on an
  alphabet of size at least 2 has entropy rate `log` of that size, so
  the rate is positive.
* `resolutions_separate`. The i.i.d. uniform chain and the deterministic
  cycle have the same stationary distribution. The rates are `log` of
  the alphabet and `0`.
* `narrowed_cycle` and `absorbing_comes_apart`. A deterministic 2-cycle
  inside a larger alphabet, and a chain absorbed at one state, have
  entropy rate zero and a stationary distribution supported on a proper
  subset.

Exact knowledge of one stationary distribution is therefore compatible
with either extreme of the entropy rate, and entropy rate zero is
compatible with a stationary distribution of full support. The proved
ceiling is the support. No identity here makes a drop in one resolution
equal a rise in the other.
-/

namespace Unification.Signalling.Resolution

open Finset Unification.Landauer Unification.TimeFromReversibleWhole
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The agent's action dynamics: a kernel and a distribution proved invariant. -/
structure ActionChain (A : Type*) [Fintype A] [DecidableEq A] where
  kernel : A → ProbDist A
  stationary : ProbDist A
  isStationary : ∀ y, stationary.prob y =
    ∑ x : A, stationary.prob x * (kernel x).prob y

/-- H-knowledge: the stationary distribution, exhibited and proved invariant. -/
def hKnowledge (C : ActionChain A) : ProbDist A := C.stationary

/-- Entropy of character: Shannon entropy of the stationary distribution. -/
noncomputable def characterEntropy (C : ActionChain A) : ℝ :=
  shannonEntropy (hKnowledge C)

/-- L-uncertainty: the entropy rate `H(Xₜ₊₁ | Xₜ)` under the stationary law. -/
noncomputable def entropyRate (C : ActionChain A) : ℝ :=
  ∑ x : A, C.stationary.prob x * shannonEntropy (C.kernel x)

/-- States that carry positive stationary mass. -/
def supportFinset (p : ProbDist A) : Finset A :=
  Finset.univ.filter fun a => p.prob a ≠ 0

theorem shannonEntropy_eq_zero_iff (p : ProbDist A) :
    shannonEntropy p = 0 ↔ ∃ a, p = ProbDist.pointMass a := by
  constructor
  · intro hent
    have hterm : ∀ a, Real.negMulLog (p.prob a) = 0 := by
      have hnn : ∀ a ∈ Finset.univ, 0 ≤ Real.negMulLog (p.prob a) :=
        fun a _ => Real.negMulLog_nonneg (p.nonneg a) (p.prob_le_one a)
      have hsum : ∑ a : A, Real.negMulLog (p.prob a) = 0 := by
        simpa [shannonEntropy] using hent
      intro a
      exact ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum) a (Finset.mem_univ a)
    have h01 : ∀ a, p.prob a = 0 ∨ p.prob a = 1 := by
      intro a
      have hmul : p.prob a * Real.log (p.prob a) = 0 := by
        have hz := hterm a
        rw [Real.negMulLog, neg_mul, neg_eq_zero] at hz
        simpa using hz
      rcases mul_eq_zero.mp hmul with hp | hlog
      · exact Or.inl hp
      · rcases Real.log_eq_zero.mp hlog with hp | hp | hp
        · exact Or.inl hp
        · exact Or.inr hp
        · exact absurd hp (by
            intro hneg
            have := p.nonneg a
            linarith)
    have hex : ∃ a, p.prob a = 1 := by
      by_contra hnone
      push Not at hnone
      have hall : ∀ a, p.prob a = 0 := by
        intro a
        rcases h01 a with h0 | h1
        · exact h0
        · exact absurd h1 (hnone a)
      have hsum : ∑ a : A, p.prob a = 0 := by simp [hall]
      rw [p.sum_eq_one] at hsum
      exact zero_ne_one hsum.symm
    obtain ⟨a, ha⟩ := hex
    refine ⟨a, ?_⟩
    apply ProbDist.ext
    intro b
    by_cases hb : b = a
    · simp [ProbDist.pointMass, hb, ha]
    · have hsplit := Finset.add_sum_erase Finset.univ p.prob (Finset.mem_univ a)
      rw [ha, p.sum_eq_one] at hsplit
      have hrest : ∑ x ∈ Finset.univ.erase a, p.prob x = 0 := by linarith
      have hnn : ∀ x ∈ Finset.univ.erase a, 0 ≤ p.prob x := fun x _ => p.nonneg x
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hrest
      have hb0 := hzero b (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)
      simp [ProbDist.pointMass, hb, hb0]
  · rintro ⟨a, rfl⟩
    exact shannonEntropy_pointMass a

theorem entropyRate_nonneg (C : ActionChain A) : 0 ≤ entropyRate C := by
  unfold entropyRate
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (C.stationary.nonneg x) (shannonEntropy_nonneg (C.kernel x))

/-- On a finite alphabet the entropy rate is at most `log` of the alphabet. -/
theorem entropyRate_le_log_card (C : ActionChain A) :
    entropyRate C ≤ Real.log (Fintype.card A : ℝ) := by
  unfold entropyRate
  have hle : ∑ x : A, C.stationary.prob x * shannonEntropy (C.kernel x) ≤
      ∑ x : A, C.stationary.prob x * Real.log (Fintype.card A : ℝ) :=
    Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (shannonEntropy_le_log_card (C.kernel x))
        (C.stationary.nonneg x)
  calc
    ∑ x : A, C.stationary.prob x * shannonEntropy (C.kernel x)
        ≤ ∑ x : A, C.stationary.prob x * Real.log (Fintype.card A : ℝ) := hle
    _ = (∑ x : A, C.stationary.prob x) * Real.log (Fintype.card A : ℝ) := by
          rw [Finset.sum_mul]
    _ = Real.log (Fintype.card A : ℝ) := by
          rw [C.stationary.sum_eq_one, one_mul]

/-- Positive stationary mass at `x` and zero mass at `y` force the kernel at
`x` to give `y` probability zero. The chain does not leave its support. -/
theorem kernel_supported (C : ActionChain A) {x y : A}
    (hx : C.stationary.prob x ≠ 0) (hy : C.stationary.prob y = 0) :
    (C.kernel x).prob y = 0 := by
  have hsum : ∑ z : A, C.stationary.prob z * (C.kernel z).prob y = 0 := by
    have hstat := C.isStationary y
    rw [hy] at hstat
    exact hstat.symm
  have hnn : ∀ z ∈ Finset.univ, 0 ≤ C.stationary.prob z * (C.kernel z).prob y :=
    fun z _ => mul_nonneg (C.stationary.nonneg z) ((C.kernel z).nonneg y)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum x (Finset.mem_univ x)
  rcases mul_eq_zero.mp hz with hx0 | hy0
  · exact absurd hx0 hx
  · exact hy0

/-- Support of size `n` caps the entropy rate by `log n`. -/
theorem entropyRate_le_log_support (C : ActionChain A) (S : Finset A)
    (hS : ∀ x, C.stationary.prob x ≠ 0 → x ∈ S) :
    entropyRate C ≤ Real.log (S.card : ℝ) := by
  unfold entropyRate
  have hineq : ∀ x, C.stationary.prob x * shannonEntropy (C.kernel x) ≤
      C.stationary.prob x * Real.log (S.card : ℝ) := by
    intro x
    by_cases hx : C.stationary.prob x = 0
    · simp [hx]
    · have hent : shannonEntropy (C.kernel x) ≤ Real.log (S.card : ℝ) := by
        refine shannonEntropy_le_log_support (C.kernel x) S ?_
        intro y hy
        by_contra hyS
        have hyπ : C.stationary.prob y = 0 := by
          by_contra hyπ
          exact hyS (hS y hyπ)
        exact hy (kernel_supported C hx hyπ)
      exact mul_le_mul_of_nonneg_left hent (C.stationary.nonneg x)
  calc
    ∑ x : A, C.stationary.prob x * shannonEntropy (C.kernel x)
        ≤ ∑ x : A, C.stationary.prob x * Real.log (S.card : ℝ) :=
          Finset.sum_le_sum fun x _ => hineq x
    _ = Real.log (S.card : ℝ) := by
          rw [← Finset.sum_mul, C.stationary.sum_eq_one, one_mul]

theorem characterEntropy_le_log_support (C : ActionChain A) (S : Finset A)
    (hS : ∀ x, C.stationary.prob x ≠ 0 → x ∈ S) :
    characterEntropy C ≤ Real.log (S.card : ℝ) := by
  unfold characterEntropy hKnowledge
  exact shannonEntropy_le_log_support C.stationary S hS

/-- Entropy rate zero: on the support the next action is a function of the
present state. -/
theorem zero_rate_structured (C : ActionChain A) (h : entropyRate C = 0) (x : A)
    (hx : C.stationary.prob x ≠ 0) : ∃ y, C.kernel x = ProbDist.pointMass y := by
  have hnn : ∀ z ∈ Finset.univ,
      0 ≤ C.stationary.prob z * shannonEntropy (C.kernel z) :=
    fun z _ => mul_nonneg (C.stationary.nonneg z) (shannonEntropy_nonneg (C.kernel z))
  have hzero :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by simpa [entropyRate] using h)
  have hprod := hzero x (Finset.mem_univ x)
  have hent : shannonEntropy (C.kernel x) = 0 := by
    rcases mul_eq_zero.mp hprod with hp | he
    · exact absurd hp hx
    · exact he
  exact (shannonEntropy_eq_zero_iff (C.kernel x)).1 hent

/-! ### I.i.d. uniform and the deterministic cycle -/

/-- Successor on a nonempty finite alphabet. -/
def cycleStep {n : ℕ} [NeZero n] (x : Fin n) : Fin n := x + 1

lemma iid_isStationary {n : ℕ} [NeZero n] (y : Fin n) :
    (ProbDist.uniform (Ω := Fin n)).prob y =
      ∑ x : Fin n, (ProbDist.uniform (Ω := Fin n)).prob x *
        (ProbDist.uniform (Ω := Fin n)).prob y := by
  simp only [ProbDist.uniform]
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
  simp [nsmul_eq_mul, Fintype.card_fin]

lemma cycle_isStationary {n : ℕ} [NeZero n] (y : Fin n) :
    (ProbDist.uniform (Ω := Fin n)).prob y =
      ∑ x : Fin n, (ProbDist.uniform (Ω := Fin n)).prob x *
        (ProbDist.pointMass (cycleStep x)).prob y := by
  simp only [ProbDist.uniform, ProbDist.pointMass, cycleStep]
  symm
  refine (Finset.sum_eq_single (s := Finset.univ) (a := y - 1) ?_ ?_).trans ?_
  · intro x _ hx
    have hxy : y ≠ x + 1 := by
      intro h
      apply hx
      rw [← add_sub_cancel_right x (1 : Fin n), h]
    simp [hxy]
  · intro h
    exact absurd (Finset.mem_univ (y - 1)) h
  · have hpre : (y - 1) + 1 = y := sub_add_cancel y 1
    simp [hpre, Fintype.card_fin]

/-- Draws independent of the present state, uniform on `Fin (k + 2)`. -/
def iidUniform (k : ℕ) : ActionChain (Fin (k + 2)) where
  kernel _ := ProbDist.uniform
  stationary := ProbDist.uniform
  isStationary := iid_isStationary

/-- The cycle `x ↦ x + 1` on `Fin (k + 2)`, with the uniform stationary law. -/
def detCycle (k : ℕ) : ActionChain (Fin (k + 2)) where
  kernel x := ProbDist.pointMass (cycleStep x)
  stationary := ProbDist.uniform
  isStationary := cycle_isStationary

theorem iidUniform_character (k : ℕ) :
    characterEntropy (iidUniform k) = Real.log (k + 2 : ℝ) := by
  unfold characterEntropy hKnowledge iidUniform
  rw [shannonEntropy_uniform]
  simp

theorem iidUniform_rate (k : ℕ) :
    entropyRate (iidUniform k) = Real.log (k + 2 : ℝ) := by
  unfold entropyRate iidUniform
  simp_rw [shannonEntropy_uniform]
  rw [← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]
  simp

theorem detCycle_character (k : ℕ) :
    characterEntropy (detCycle k) = Real.log (k + 2 : ℝ) := by
  unfold characterEntropy hKnowledge detCycle
  rw [shannonEntropy_uniform]
  simp

theorem detCycle_rate (k : ℕ) : entropyRate (detCycle k) = 0 := by
  unfold entropyRate detCycle
  simp [shannonEntropy_pointMass]

theorem detCycle_stationary_eq_iid (k : ℕ) :
    (detCycle k).stationary = (iidUniform k).stationary := by
  rfl

/-- The i.i.d. uniform chain on at least two actions has positive entropy rate.
State-independent transitions and perfect one-step prediction do not meet. -/
theorem unstructured_not_predictable (k : ℕ) : 0 < entropyRate (iidUniform k) := by
  rw [iidUniform_rate]
  have hcard : (1 : ℝ) < ↑k + 2 := by
    have h2 : (2 : ℝ) ≤ ↑(k + 2) := Nat.cast_le.mpr (Nat.le_add_left 2 k)
    rw [Nat.cast_add] at h2
    linarith
  exact Real.log_pos hcard

theorem supportFinset_uniform {n : ℕ} [NeZero n] :
    supportFinset (ProbDist.uniform (Ω := Fin n)) = Finset.univ := by
  ext i
  refine ⟨fun _ => Finset.mem_univ i, fun _ => ?_⟩
  rw [supportFinset, Finset.mem_filter]
  refine ⟨Finset.mem_univ i, ?_⟩
  rw [ProbDist.uniform]
  exact inv_ne_zero (Nat.cast_ne_zero.mpr (by
    simp [Fintype.card_fin]
    exact NeZero.ne n))

theorem detCycle_full_support (k : ℕ) :
    supportFinset (detCycle k).stationary = Finset.univ := by
  simpa [detCycle] using supportFinset_uniform (n := k + 2)

/-- Same character, both extremes of the entropy rate.
The cycle meets rate zero with the full alphabet still in the support, so
predictability has not narrowed the stationary distribution. -/
theorem resolutions_separate (k : ℕ) :
    (detCycle k).stationary = (iidUniform k).stationary ∧
      characterEntropy (iidUniform k) = Real.log (k + 2 : ℝ) ∧
        entropyRate (iidUniform k) = Real.log (k + 2 : ℝ) ∧
          characterEntropy (detCycle k) = Real.log (k + 2 : ℝ) ∧
            entropyRate (detCycle k) = 0 ∧
              entropyRate (detCycle k) < entropyRate (iidUniform k) ∧
                supportFinset (detCycle k).stationary = Finset.univ := by
  refine ⟨detCycle_stationary_eq_iid k, iidUniform_character k, iidUniform_rate k,
    detCycle_character k, detCycle_rate k, ?_, detCycle_full_support k⟩
  simpa [detCycle_rate, iidUniform_rate] using unstructured_not_predictable k

/-! ### A narrowed support: a 2-cycle, and absorption -/

/-- Send `0` to `1` and every other state to `0`. -/
def twoStep {n : ℕ} [NeZero n] (x : Fin n) : Fin n :=
  if x = 0 then 1 else 0

lemma fin_one_ne_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have hv : ((1 : Fin n) : ℕ) = ((0 : Fin n) : ℕ) := congrArg Fin.val h
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (lt_of_lt_of_le one_lt_two hn)] at hv
  exact Nat.one_ne_zero hv

lemma fin_zero_ne_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (0 : Fin n) ≠ 1 :=
  (fin_one_ne_zero hn).symm

lemma twoStep_zero {n : ℕ} [NeZero n] : twoStep (0 : Fin n) = 1 := by
  simp [twoStep]

lemma twoStep_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : twoStep (1 : Fin n) = 0 := by
  have hne := fin_one_ne_zero hn
  simp [twoStep, hne]

lemma pairCard {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ({0, 1} : Finset (Fin n)).card = 2 :=
  (Finset.card_pair_eq_two_iff).2 (fin_zero_ne_one hn)

lemma pair_nonempty {n : ℕ} [NeZero n] (_hn : 2 ≤ n) :
    ({0, 1} : Finset (Fin n)).Nonempty :=
  ⟨0, by simp⟩

lemma two_le_add_three (k : ℕ) : 2 ≤ k + 3 :=
  Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 k)

lemma two_lt_add_three (k : ℕ) : 2 < k + 3 :=
  Nat.lt_add_one_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))

lemma one_lt_add_two (k : ℕ) : 1 < k + 2 :=
  Nat.lt_add_one_of_le (Nat.succ_le_succ (Nat.zero_le k))

/-- Uniform on `{0, 1}` inside `Fin (k + 3)`. -/
def twoLaw (k : ℕ) : ProbDist (Fin (k + 3)) :=
  ProbDist.uniformOn {0, 1} (pair_nonempty (n := k + 3) (two_le_add_three k))

lemma twoLaw_prob (k : ℕ) (x : Fin (k + 3)) :
    (twoLaw k).prob x = if x = 0 ∨ x = 1 then (2 : ℝ)⁻¹ else 0 := by
  simp only [twoLaw, ProbDist.uniformOn]
  by_cases h0 : x = 0
  · simp [h0]
  · by_cases h1 : x = 1
    · simp [h1]
    · have hx : x ∉ ({0, 1} : Finset (Fin (k + 3))) := by simp [h0, h1]
      simp [hx, h0, h1]

lemma two_isStationary (k : ℕ) (y : Fin (k + 3)) :
    (twoLaw k).prob y =
      ∑ x : Fin (k + 3), (twoLaw k).prob x *
        (ProbDist.pointMass (twoStep x)).prob y := by
  have hn : 2 ≤ k + 3 := two_le_add_three k
  have h0not : (0 : Fin (k + 3)) ∉ ({1} : Finset (Fin (k + 3))) := by
    simp [fin_zero_ne_one hn]
  have hsum : ∑ x : Fin (k + 3), (twoLaw k).prob x *
      (ProbDist.pointMass (twoStep x)).prob y =
      ∑ x ∈ ({0, 1} : Finset (Fin (k + 3))), (twoLaw k).prob x *
        (ProbDist.pointMass (twoStep x)).prob y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x _ hx
    have hx0 : (twoLaw k).prob x = 0 := by
      rw [twoLaw_prob]
      have : ¬ (x = 0 ∨ x = 1) := by
        intro h
        exact hx (by
          rcases h with rfl | rfl
          · simp
          · simp)
      simp [this]
    simp [hx0]
  rw [hsum]
  have hpair : ∑ x ∈ ({0, 1} : Finset (Fin (k + 3))),
      (twoLaw k).prob x * (ProbDist.pointMass (twoStep x)).prob y =
      (twoLaw k).prob 0 * (ProbDist.pointMass (twoStep 0)).prob y +
        (twoLaw k).prob 1 * (ProbDist.pointMass (twoStep 1)).prob y := by
    rw [show ({0, 1} : Finset (Fin (k + 3))) = insert 0 {1} by
      ext z; simp [Finset.mem_insert]]
    rw [Finset.sum_insert h0not]
    simp
  rw [hpair, twoStep_zero, twoStep_one hn, twoLaw_prob, twoLaw_prob, twoLaw_prob]
  simp only [ProbDist.pointMass]
  by_cases hy0 : y = 0
  · simp [hy0]
  · by_cases hy1 : y = 1
    · simp [hy1]
    · simp [hy0, hy1]

/-- Deterministic dynamics whose stationary mass sits on a 2-cycle.
States outside `{0, 1}` are transient. -/
def embeddedCycle (k : ℕ) : ActionChain (Fin (k + 3)) where
  kernel x := ProbDist.pointMass (twoStep x)
  stationary := twoLaw k
  isStationary := two_isStationary k

theorem embeddedCycle_rate (k : ℕ) : entropyRate (embeddedCycle k) = 0 := by
  unfold entropyRate embeddedCycle
  simp [shannonEntropy_pointMass]

theorem embeddedCycle_character (k : ℕ) :
    characterEntropy (embeddedCycle k) = Real.log 2 := by
  unfold characterEntropy hKnowledge embeddedCycle twoLaw
  rw [shannonEntropy_uniformOn, pairCard (n := k + 3) (two_le_add_three k)]
  simp

theorem twoLaw_support (k : ℕ) : supportFinset (twoLaw k) = {0, 1} := by
  ext x
  simp only [supportFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  rw [twoLaw_prob]
  by_cases hx : x = 0 ∨ x = 1
  · simp [hx]
  · simp [hx]

theorem embeddedCycle_support (k : ℕ) :
    supportFinset (embeddedCycle k).stationary = {0, 1} := by
  simpa [embeddedCycle] using twoLaw_support k

theorem embeddedCycle_support_card (k : ℕ) :
    (supportFinset (embeddedCycle k).stationary).card = 2 := by
  rw [embeddedCycle_support, pairCard (n := k + 3) (two_le_add_three k)]

/-- Entropy rate zero, stationary support of size 2, alphabet strictly larger.
The self has narrowed. Trajectory knowledge is exact on that support. -/
theorem narrowed_cycle (k : ℕ) :
    entropyRate (embeddedCycle k) = 0 ∧
      (supportFinset (embeddedCycle k).stationary).card = 2 ∧
        (supportFinset (embeddedCycle k).stationary).card <
          Fintype.card (Fin (k + 3)) := by
  refine ⟨embeddedCycle_rate k, embeddedCycle_support_card k, ?_⟩
  rw [embeddedCycle_support_card, Fintype.card_fin]
  exact two_lt_add_three k

lemma absorbing_isStationary {n : ℕ} [NeZero n] (y : Fin n) :
    (ProbDist.pointMass (0 : Fin n)).prob y =
      ∑ x : Fin n, (ProbDist.pointMass (0 : Fin n)).prob x *
        (ProbDist.pointMass (0 : Fin n)).prob y := by
  simp only [ProbDist.pointMass]
  by_cases hy : y = 0
  · simp [hy]
  · simp [hy]

/-- Every state moves to `0`, and the chain is already there. -/
def absorbing (k : ℕ) : ActionChain (Fin (k + 2)) where
  kernel _ := ProbDist.pointMass 0
  stationary := ProbDist.pointMass 0
  isStationary := absorbing_isStationary

theorem absorbing_rate (k : ℕ) : entropyRate (absorbing k) = 0 := by
  unfold entropyRate absorbing
  simp [shannonEntropy_pointMass]

theorem absorbing_character (k : ℕ) : characterEntropy (absorbing k) = 0 := by
  unfold characterEntropy hKnowledge absorbing
  exact shannonEntropy_pointMass 0

theorem absorbing_support (k : ℕ) :
    supportFinset (absorbing k).stationary = {0} := by
  ext x
  simp [supportFinset, absorbing, ProbDist.pointMass]

theorem absorbing_support_card (k : ℕ) :
    (supportFinset (absorbing k).stationary).card = 1 := by
  rw [absorbing_support]
  simp

/-- Absorption: entropy rate zero, character entropy zero, support of size 1
inside an alphabet of size at least 2. -/
theorem absorbing_comes_apart (k : ℕ) :
    entropyRate (absorbing k) = 0 ∧
      characterEntropy (absorbing k) = 0 ∧
        (supportFinset (absorbing k).stationary).card = 1 ∧
          (supportFinset (absorbing k).stationary).card <
            Fintype.card (Fin (k + 2)) := by
  refine ⟨absorbing_rate k, absorbing_character k, absorbing_support_card k, ?_⟩
  rw [absorbing_support_card, Fintype.card_fin]
  exact one_lt_add_two k

end

end Unification.Signalling.Resolution

#print axioms Unification.Signalling.Resolution.shannonEntropy_eq_zero_iff
#print axioms Unification.Signalling.Resolution.entropyRate_nonneg
#print axioms Unification.Signalling.Resolution.entropyRate_le_log_card
#print axioms Unification.Signalling.Resolution.kernel_supported
#print axioms Unification.Signalling.Resolution.entropyRate_le_log_support
#print axioms Unification.Signalling.Resolution.characterEntropy_le_log_support
#print axioms Unification.Signalling.Resolution.zero_rate_structured
#print axioms Unification.Signalling.Resolution.iidUniform_character
#print axioms Unification.Signalling.Resolution.iidUniform_rate
#print axioms Unification.Signalling.Resolution.detCycle_character
#print axioms Unification.Signalling.Resolution.detCycle_rate
#print axioms Unification.Signalling.Resolution.detCycle_stationary_eq_iid
#print axioms Unification.Signalling.Resolution.unstructured_not_predictable
#print axioms Unification.Signalling.Resolution.detCycle_full_support
#print axioms Unification.Signalling.Resolution.resolutions_separate
#print axioms Unification.Signalling.Resolution.embeddedCycle_rate
#print axioms Unification.Signalling.Resolution.embeddedCycle_character
#print axioms Unification.Signalling.Resolution.embeddedCycle_support_card
#print axioms Unification.Signalling.Resolution.narrowed_cycle
#print axioms Unification.Signalling.Resolution.absorbing_rate
#print axioms Unification.Signalling.Resolution.absorbing_character
#print axioms Unification.Signalling.Resolution.absorbing_support_card
#print axioms Unification.Signalling.Resolution.absorbing_comes_apart
