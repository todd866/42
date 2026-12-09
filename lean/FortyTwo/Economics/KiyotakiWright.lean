/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Money as a convention: Kiyotaki and Wright (1989), model A

Three types of trader (individuals), three goods, equal numbers of each type. A trader of type
`i` consumes only good `i` and, on consuming, produces one unit of good `i + 1` (indices mod 3);
she always holds exactly one unit of some good other than `i`. Storing good `j` costs `c j`
per period, with `c 0 < c 1 < c 2`; consuming yields utility `u > 0`. Each period traders meet
in random pairs and swap holdings when both agree.

A *strategy profile* says, for each type and held good, which goods a trader accepts. Two are
studied:

* *fundamental* (`fund`): accept your consumption good or a good cheaper to store;
* *speculative* (`spec`): as fundamental, except that type `0` trades good `1` for the
  costlier good `2`, because good `2` is easier to pass on to the type-`2` traders who hold
  good `0`. Good `2` is then accepted not for consumption but to trade on: a medium of
  exchange chosen against its storage cost.

The steady-state distribution of holdings for each profile is *derived* here from the random
matching dynamics (`next`, `stationary_fund_iff`, `stationary_spec_iff`), not assumed.

## The decision rule (a named premise)

Kiyotaki and Wright derive, from the traders' dynamic programming problem in the limit of no
discounting [verify: their exact limiting argument], that a trader of type `i` holding `j`
should accept `j'` exactly when the extra storage cost is below the gain in *marketability*:
`c j' - c j < (m i j' - m i j) u`, where `m i j` is the probability that next period she meets
a holder of her consumption good who accepts `j`. This rule is taken here as the definition of
a best response (`BestResponse`, a NAMED PREMISE); the Bellman equations are not formalised.

## Main results

* `stationary_fund_iff`, `stationary_spec_iff`: the unique steady states. Under fundamental
  strategies, all type-`0` traders hold good `1`, half of type `1` hold good `2`, all type `2`
  hold good `0`. Under speculative strategies, the shares are `√2/2`, `√2 - 1` and `1`.
* `fundamental_iff` (conditional on the rule): the fundamental profile is an equilibrium iff
  `c 2 - c 1 > u/6`.
* `speculative_iff` (conditional on the rule): the speculative profile is an equilibrium iff
  `c 2 - c 1 < (√2 - 1) u / 3`.
* `medium_of_exchange_iff` (conditional on the rule): among the two profiles, type `0` accepts
  good `2` as a medium of exchange in some equilibrium iff `c 2 - c 1 < (√2 - 1) u / 3`.

Since `(√2 - 1)/3 < 1/6`, for `c 2 - c 1` between `(√2 - 1) u/3` and `u/6` neither profile is
an equilibrium (Kiyotaki and Wright then turn to mixed strategies, not formalised here).

## References

* N. Kiyotaki and R. Wright (1989), "On money as a medium of exchange", *Journal of Political
  Economy* 97(4), 927–954 (model A; the thresholds `u/6 = (1/2) u/3` and `(√2 - 1) u/3`
  [verify: against their Propositions for model A with common storage costs]).
-/

namespace FortyTwo.Economics.KiyotakiWright

/-- DEFINITION. A trading strategy profile: `acc i j j'` says a trader of type `i` holding
good `j` accepts good `j'` in exchange. -/
abbrev Profile := Fin 3 → Fin 3 → Fin 3 → Bool

/-- DEFINITION. Fundamental strategies: accept your consumption good, or a good that is
cheaper to store than the one you hold. -/
def fund : Profile := fun i j j' => decide (j' = i ∨ j' < j)

/-- DEFINITION. Speculative strategies: as `fund`, except that type `0` holding good `1`
also accepts good `2` (the costliest to store), and holding `2` refuses `1`. -/
def spec : Profile := fun i j j' =>
  if i = 0 then decide (j' = 0 ∨ (j = 1 ∧ j' = 2)) else decide (j' = i ∨ j' < j)

/-- DEFINITION. Holding of a trader of type `i` with good `j` after meeting a trader of type
`i'` with good `j'`: they swap if both accept; a trader who receives her consumption good
consumes it and produces good `i + 1`. -/
def after (acc : Profile) (i j i' j' : Fin 3) : Fin 3 :=
  if j ≠ j' ∧ acc i j j' = true ∧ acc i' j' j = true then (if j' = i then i + 1 else j') else j

/-- DEFINITION. One period of random pairwise meetings (each type is a third of the
population): the next distribution of holdings, `p i j` being the share of type `i` holding
good `j`. -/
noncomputable def next (acc : Profile) (p : Fin 3 → Fin 3 → ℝ) (i k : Fin 3) : ℝ :=
  ∑ j, ∑ i', ∑ j', p i j * (1 / 3 * p i' j') * (if after acc i j i' j' = k then 1 else 0)

/-- DEFINITION. A distribution of holdings: shares are nonnegative, nobody holds her own
consumption good, each type's shares sum to one. -/
def Admissible (p : Fin 3 → Fin 3 → ℝ) : Prop :=
  (∀ i j, 0 ≤ p i j) ∧ (∀ i, p i i = 0) ∧ ∀ i, ∑ j, p i j = 1

/-- DEFINITION. A steady state of the matching dynamics. -/
def Stationary (acc : Profile) (p : Fin 3 → Fin 3 → ℝ) : Prop := ∀ i k, next acc p i k = p i k

/-- DEFINITION. Marketability: the probability that a trader of type `i` holding `j` meets,
next period, a holder of good `i` who accepts `j`. -/
noncomputable def mkt (acc : Profile) (p : Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  1 / 3 * ∑ i', p i' i * (if acc i' i j = true then 1 else 0)

/-- NAMED PREMISE (Kiyotaki and Wright 1989, the undiscounted decision rule [verify]). A
profile is a best response to the steady state `p` when each trader accepts a good other than
her consumption good exactly when its extra storage cost is below its marketability gain. -/
def BestResponse (acc : Profile) (p : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (u : ℝ) : Prop :=
  ∀ i j j', j ≠ i → j' ≠ i → j' ≠ j →
    (acc i j j' = true ↔ c j' - c j < (mkt acc p i j' - mkt acc p i j) * u)

/-- DEFINITION. A steady-state equilibrium: some admissible steady state to which the profile
is a best response. -/
def Equilibrium (acc : Profile) (c : Fin 3 → ℝ) (u : ℝ) : Prop :=
  ∃ p, Admissible p ∧ Stationary acc p ∧ BestResponse acc p c u

/-- DEFINITION. The distribution with `x` = share of type `0` holding good `1`, `y` = share of
type `1` holding good `2`, `z` = share of type `2` holding good `0`. -/
def mk (x y z : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, x, 1 - x], ![1 - y, 0, y], ![z, 1 - z, 0]]

/-- PROVED (helper). Every admissible distribution is of the form `mk x y z`. -/
lemma eq_mk {p : Fin 3 → Fin 3 → ℝ} (hp : Admissible p) : p = mk (p 0 1) (p 1 2) (p 2 0) := by
  obtain ⟨-, hd, hs⟩ := hp
  have s0 := hs 0; have s1 := hs 1; have s2 := hs 2
  simp only [Fin.sum_univ_three] at s0 s1 s2
  have d0 := hd 0; have d1 := hd 1; have d2 := hd 2
  funext i j
  fin_cases i <;> fin_cases j <;> simp [mk] <;> linarith

/-- PROVED (helper). `mk x y z` is admissible when `x, y, z ∈ [0, 1]`. -/
lemma mk_admissible {x y z : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) : Admissible (mk x y z) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [mk] <;> linarith
  · fin_cases i <;> simp [mk]
  · fin_cases i <;> simp [mk, Fin.sum_univ_three]

/-- PROVED (helper). Steady states of the fundamental profile, in coordinates. -/
lemma stationary_fund_mk (x y z : ℝ) :
    Stationary fund (mk x y z) ↔
      (1 - x = 0 ∧ (1 - y) * (1 + x) - z = 0 ∧ (2 - x) * (1 - z) = 0) := by
  constructor
  · intro h
    have h1 := h 0 1; have h2 := h 1 2; have h3 := h 2 0
    simp only [next, Fin.sum_univ_three] at h1 h2 h3
    simp (config := {decide := true}) only [ite_true, ite_false, mul_one, mul_zero, add_zero,
      zero_add] at h1 h2 h3
    simp [mk] at h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨e1, e2, e3⟩ i k
    fin_cases i <;> fin_cases k <;>
    · simp only [next, Fin.sum_univ_three]
      simp (config := {decide := true}) only [ite_true, ite_false, mul_one, mul_zero, add_zero,
        zero_add]
      simp [mk] <;> linarith

/-- PROVED (helper). Steady states of the speculative profile, in coordinates. -/
lemma stationary_spec_mk (x y z : ℝ) :
    Stationary spec (mk x y z) ↔
      (z - x * y - x * z = 0 ∧ (1 - y) * (1 + x) - z = 0 ∧ 1 - z = 0) := by
  constructor
  · intro h
    have h1 := h 0 1; have h2 := h 1 2; have h3 := h 2 0
    simp only [next, Fin.sum_univ_three] at h1 h2 h3
    simp (config := {decide := true}) only [ite_true, ite_false, mul_one, mul_zero, add_zero,
      zero_add] at h1 h2 h3
    simp [mk] at h1 h2 h3
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨e1, e2, e3⟩ i k
    fin_cases i <;> fin_cases k <;>
    · simp only [next, Fin.sum_univ_three]
      simp (config := {decide := true}) only [ite_true, ite_false, mul_one, mul_zero, add_zero,
        zero_add]
      simp [mk] <;> linarith

/-- PROVED. Under fundamental strategies the steady state is unique: all of type `0` hold good
`1`, half of type `1` hold good `2`, all of type `2` hold good `0`. -/
theorem stationary_fund_iff {p : Fin 3 → Fin 3 → ℝ} (hp : Admissible p) :
    Stationary fund p ↔ p = mk 1 (1 / 2) 1 := by
  have hx : p 0 1 ≤ 1 := by
    have := hp.2.2 0; simp only [Fin.sum_univ_three] at this; linarith [hp.1 0 0, hp.1 0 2]
  rw [eq_mk hp, stationary_fund_mk]
  constructor
  · rintro ⟨e1, e2, e3⟩
    have x1 : p 0 1 = 1 := by linarith
    rw [x1] at e2 e3
    have z1 : p 2 0 = 1 := by nlinarith
    rw [x1, z1]; congr 1; linarith
  · intro h
    have := congrFun (congrFun h 0) 1; have h' := congrFun (congrFun h 1) 2
    have h'' := congrFun (congrFun h 2) 0
    simp [mk] at this h' h''
    rw [this, h', h'']; norm_num

/-- PROVED. Under speculative strategies the steady state is unique: shares `√2/2` (type `0`
holding good `1`), `√2 - 1` (type `1` holding good `2`) and `1` (type `2` holding good `0`). -/
theorem stationary_spec_iff {p : Fin 3 → Fin 3 → ℝ} (hp : Admissible p) :
    Stationary spec p ↔ p = mk (Real.sqrt 2 / 2) (Real.sqrt 2 - 1) 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hx0 : 0 ≤ p 0 1 := hp.1 0 1
  rw [eq_mk hp, stationary_spec_mk]
  constructor
  · rintro ⟨e1, e2, e3⟩
    have z1 : p 2 0 = 1 := by linarith
    rw [z1] at e1 e2
    have y1 : p 1 2 = 2 * p 0 1 - 1 := by nlinarith
    rw [y1] at e1
    have hx : p 0 1 = Real.sqrt 2 / 2 := by
      have hsq : (p 0 1 - Real.sqrt 2 / 2) * (p 0 1 + Real.sqrt 2 / 2) = 0 := by nlinarith
      rcases mul_eq_zero.1 hsq with h | h
      · linarith
      · nlinarith
    rw [z1, y1, hx]; congr 1; ring
  · intro h
    have a := congrFun (congrFun h 0) 1; have b := congrFun (congrFun h 1) 2
    have c := congrFun (congrFun h 2) 0
    simp [mk] at a b c
    rw [a, b, c]
    refine ⟨by nlinarith, by nlinarith, by ring⟩

/-- PROVED (helper). The best-response conditions reduce to the six choices between the two
goods a type does not consume. -/
lemma bestResponse_iff (acc : Profile) (p : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (u : ℝ) :
    BestResponse acc p c u ↔
      ∀ ijk ∈ ({(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)} :
        Finset (Fin 3 × Fin 3 × Fin 3)),
        (acc ijk.1 ijk.2.1 ijk.2.2 = true ↔
          c ijk.2.2 - c ijk.2.1 < (mkt acc p ijk.1 ijk.2.2 - mkt acc p ijk.1 ijk.2.1) * u) := by
  constructor
  · intro h ijk hijk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hijk
    rcases hijk with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h _ _ _ (by decide) (by decide)
      (by decide)
  · intro h i j j' h1 h2 h3
    fin_cases i <;> fin_cases j <;> fin_cases j' <;> simp at h1 h2 h3 <;>
      first
        | exact h (0, 1, 2) (by simp)
        | exact h (0, 2, 1) (by simp)
        | exact h (1, 0, 2) (by simp)
        | exact h (1, 2, 0) (by simp)
        | exact h (2, 0, 1) (by simp)
        | exact h (2, 1, 0) (by simp)

/-- CONDITIONAL on the named decision rule `BestResponse` (Kiyotaki and Wright 1989, model A,
fundamental equilibrium). With `c 0 < c 1 < c 2` and `u > 0`, the fundamental profile is a
steady-state equilibrium iff `c 2 - c 1 > u / 6`. -/
theorem fundamental_iff {c : Fin 3 → ℝ} {u : ℝ} (h01 : c 0 < c 1) (h12 : c 1 < c 2)
    (hu : 0 < u) :
    Equilibrium fund c u ↔ u / 6 < c 2 - c 1 := by
  constructor
  · rintro ⟨p, hp, hst, hbr⟩
    rw [stationary_fund_iff hp] at hst
    subst hst
    have := (bestResponse_iff _ _ _ _).1 hbr (0, 2, 1) (by simp)
    simp only [mkt, Fin.sum_univ_three] at this
    simp (config := {decide := true}) only [ite_true, ite_false, mul_one, mul_zero, add_zero,
      zero_add, true_iff] at this
    simp [mk] at this
    linarith
  · intro hc
    refine ⟨mk 1 (1 / 2) 1, mk_admissible (by norm_num) (by norm_num) (by norm_num),
      (stationary_fund_mk _ _ _).2 (by norm_num), ?_⟩
    rw [bestResponse_iff]
    intro ijk hijk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hijk
    rcases hijk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [mkt, Fin.sum_univ_three]
      simp (config := {decide := true}) only [ite_true, ite_false, mul_one, mul_zero, add_zero,
        zero_add, true_iff, false_iff]
      simp [mk]
      first | linarith | (push Not; linarith) | nlinarith

/-- CONDITIONAL on the named decision rule `BestResponse` (Kiyotaki and Wright 1989, model A,
speculative equilibrium). With `c 0 < c 1 < c 2` and `u > 0`, the speculative profile is a
steady-state equilibrium iff `c 2 - c 1 < (√2 - 1) u / 3`. -/
theorem speculative_iff {c : Fin 3 → ℝ} {u : ℝ} (h01 : c 0 < c 1) (h12 : c 1 < c 2)
    (hu : 0 < u) :
    Equilibrium spec c u ↔ c 2 - c 1 < (Real.sqrt 2 - 1) * u / 3 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hs2 : Real.sqrt 2 < 2 := by nlinarith
  constructor
  · rintro ⟨p, hp, hst, hbr⟩
    rw [stationary_spec_iff hp] at hst
    subst hst
    have := (bestResponse_iff _ _ _ _).1 hbr (0, 1, 2) (by simp)
    simp only [mkt, Fin.sum_univ_three] at this
    simp (config := {decide := true}) only [ite_true, ite_false, mul_one, mul_zero, add_zero,
      zero_add, true_iff] at this
    simp [mk] at this
    nlinarith
  · intro hc
    refine ⟨mk (Real.sqrt 2 / 2) (Real.sqrt 2 - 1) 1,
      mk_admissible ⟨by positivity, by nlinarith⟩ ⟨by linarith, by linarith⟩ (by norm_num),
      (stationary_spec_mk _ _ _).2 ⟨by nlinarith, by nlinarith, by ring⟩, ?_⟩
    rw [bestResponse_iff]
    intro ijk hijk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hijk
    rcases hijk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [mkt, Fin.sum_univ_three]
      simp (config := {decide := true}) only [ite_true, ite_false, mul_one, mul_zero, add_zero,
        zero_add, true_iff, false_iff]
      simp [mk]
      nlinarith

/-- CONDITIONAL on `BestResponse`. Among the two profiles studied, an equilibrium in which
type-`0` traders accept good `2` (which they do not consume, and which is the costliest to
store) in exchange for good `1` exists iff `c 2 - c 1 < (√2 - 1) u / 3`: good `2` becomes a
medium of exchange exactly under this storage-cost inequality. -/
theorem medium_of_exchange_iff {c : Fin 3 → ℝ} {u : ℝ} (h01 : c 0 < c 1) (h12 : c 1 < c 2)
    (hu : 0 < u) :
    (∃ acc, (acc = fund ∨ acc = spec) ∧ acc 0 1 2 = true ∧ Equilibrium acc c u) ↔
      c 2 - c 1 < (Real.sqrt 2 - 1) * u / 3 := by
  rw [← speculative_iff h01 h12 hu]
  constructor
  · rintro ⟨acc, rfl | rfl, hacc, heq⟩
    · exact absurd hacc (by decide)
    · exact heq
  · exact fun h => ⟨spec, Or.inr rfl, by decide, h⟩

end FortyTwo.Economics.KiyotakiWright
