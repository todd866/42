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

## The decision rule, derived from the Bellman equations

A trader of type `i` holding `j` should accept `j'` exactly when the extra storage cost is
below the gain in *marketability*: `c j' - c j < β (m i j' - m i j) u`, where `m i j` is the
probability that next period she meets a holder of her consumption good who accepts `j` and
`β` is the discount factor. `bellman_rule` derives this from the two Bellman equations of a
trader choosing between the two goods she can hold, whatever her production good and her
chance of being offered a swap; `bestResponse_iff_bellman` shows that the marketability rule
`BestResponse` at utility `β u` is exactly strict Bellman optimality. That a policy satisfying
the Bellman optimality condition is optimal (the one-shot deviation principle for discounted
problems) is standard and not re-proved here.

## Main results

* `stationary_fund_iff`, `stationary_spec_iff`: the unique steady states. Under fundamental
  strategies, all type-`0` traders hold good `1`, half of type `1` hold good `2`, all type `2`
  hold good `0`. Under speculative strategies, the shares are `√2/2`, `√2 - 1` and `1`.
* `fundamental_iff`, `speculative_iff`, `medium_of_exchange_iff` (CONDITIONAL on the
  undiscounted marketability rule): the thresholds are `u/6` and `(√2 - 1) u / 3`.
* `fundamental_iff_bellman`, `speculative_iff_bellman`, `medium_of_exchange_iff_bellman`: with
  decisions derived from the Bellman equations and discount factor `β ∈ (0, 1)`, the
  fundamental profile is an equilibrium iff `c 2 - c 1 > β u / 6`, the speculative one iff
  `c 2 - c 1 < (√2 - 1) β u / 3`, and good `2` serves as a medium of exchange iff the latter
  holds.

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

/-- NAMED PREMISE at undiscounted utility `u` (the marketability rule of Kiyotaki and Wright
1989). A profile is a best response to the steady state `p` when each trader accepts a good
other than her consumption good exactly when its extra storage cost is below its marketability
gain. At utility `β u` with `β < 1` it is derived: it is equivalent to strict Bellman
optimality (`bestResponse_iff_bellman`). -/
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

/-- CONDITIONAL on the marketability rule `BestResponse` at utility `u` (Kiyotaki and Wright 1989,
model A, fundamental equilibrium; the Bellman version is `fundamental_iff_bellman`). With `c 0 < c 1
< c 2` and `u > 0`, the fundamental profile is a steady-state equilibrium iff `c 2 - c 1 > u / 6`.
-/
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

/-- CONDITIONAL on the marketability rule `BestResponse` at utility `u` (Kiyotaki and Wright 1989,
model A, speculative equilibrium; the Bellman version is `speculative_iff_bellman`). With `c 0 < c 1
< c 2` and `u > 0`, the speculative profile is a steady-state equilibrium iff `c 2 - c 1 < (√2 - 1)
u / 3`. -/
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

/-- CONDITIONAL on `BestResponse` at utility `u`. Among the two profiles studied, an equilibrium in
which type-`0` traders accept good `2` (which they do not consume, and which is the costliest to
store) in exchange for good `1` exists iff `c 2 - c 1 < (√2 - 1) u / 3`: good `2` becomes a medium
of exchange exactly under this storage-cost inequality. -/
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

/-! ### Deriving the decision rule from the Bellman equations

A trader of type `i` always holds one of the two goods she does not consume; call them `g` and
`h`. Each period she pays the storage cost of what she holds and is then matched. With
probability `m_s` (the marketability of her holding `s`) she meets a holder of her consumption
good who accepts `s`: she consumes (utility `u`) and produces her production good `π`, which is
`g` or `h`. With probability `q` she holds `g` and meets a holder of `h` who would swap. The
discount factor is `β ∈ (0, 1)`. Under the policy "swap `g` for `h` when offered, keep `h`",
the values `V_g`, `V_h` of holding each good solve the two Bellman equations below. The policy
satisfies the Bellman optimality condition strictly exactly when `V_g < V_h`. -/

/-- DEFINITION. The Bellman (policy-evaluation) equations of a trader who swaps `g` for `h`
when offered and keeps `h`; `prodH` says whether her production good is `h`. -/
def Bellman (cg ch mg mh q u β : ℝ) (prodH : Bool) (Vg Vh : ℝ) : Prop :=
  Vg = -cg + β * (mg * (u + (if prodH then Vh else Vg)) + q * Vh + (1 - mg - q) * Vg) ∧
    Vh = -ch + β * (mh * (u + (if prodH then Vh else Vg)) + (1 - mh) * Vh)

/-- PROVED. The Bellman equations have a solution (so the statements below are not vacuous). -/
theorem bellman_exists {cg ch mg mh q u β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (hmg : 0 ≤ mg)
    (hq : 0 ≤ q) (hmq : mg + q ≤ 1) (hmh0 : 0 ≤ mh) (hmh1 : mh ≤ 1) (prodH : Bool) :
    ∃ Vg Vh, Bellman cg ch mg mh q u β prodH Vg Vh := by
  have h1b : 0 < 1 - β := by linarith
  cases prodH
  · -- production good `g`
    set rg := -cg + β * mg * u
    set rh := -ch + β * mh * u
    set det := (1 - β + β * q) * (1 - β + β * mh) - β ^ 2 * q * mh
    have hdet : 0 < det := by
      have : det = (1 - β) ^ 2 + (1 - β) * β * (q + mh) := by simp only [det]; ring
      rw [this]; positivity
    refine ⟨(rg * (1 - β + β * mh) + β * q * rh) / det,
      ((1 - β + β * q) * rh + β * mh * rg) / det, ?_, ?_⟩ <;>
    · simp only [Bool.false_eq_true, ite_false, rg, rh]
      field_simp
      simp only [det]; ring
  · -- production good `h`
    set Vh := (-ch + β * mh * u) / (1 - β)
    have hk : 0 < 1 - β * (1 - mg - q) := by nlinarith
    refine ⟨(-cg + β * mg * u + β * (mg + q) * Vh) / (1 - β * (1 - mg - q)), Vh, ?_, ?_⟩
    · simp only [ite_true]
      field_simp; ring
    · simp only [ite_true, Vh]
      field_simp; ring

/-- PROVED. For any solution of the Bellman equations, holding `h` is strictly better than
holding `g` iff the extra storage cost is below the discounted marketability gain:
`V_g < V_h ↔ c_h - c_g < β (m_h - m_g) u`. With `β → 1` this is the rule of Kiyotaki and
Wright. -/
theorem bellman_rule {cg ch mg mh q u β Vg Vh : ℝ} {prodH : Bool} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hmg : 0 ≤ mg) (hq : 0 ≤ q) (hmq : mg + q ≤ 1) (hmh0 : 0 ≤ mh) (hmh1 : mh ≤ 1)
    (hB : Bellman cg ch mg mh q u β prodH Vg Vh) :
    Vg < Vh ↔ ch - cg < β * (mh - mg) * u := by
  obtain ⟨e1, e2⟩ := hB
  -- `(V_h - V_g) k = β (m_h - m_g) u - (c_h - c_g)` with `k > 0`
  obtain ⟨k, hk, hD⟩ : ∃ k, 0 < k ∧ (Vh - Vg) * k = β * (mh - mg) * u - (ch - cg) := by
    cases prodH
    · simp only [Bool.false_eq_true, ite_false] at e1 e2
      refine ⟨1 - β * (1 - q - mh), by nlinarith, ?_⟩
      linear_combination e2 - e1
    · simp only [ite_true] at e1 e2
      refine ⟨1 - β * (1 - mg - q), by nlinarith, ?_⟩
      linear_combination e2 - e1
  constructor
  · intro h
    have : 0 < (Vh - Vg) * k := mul_pos (by linarith) hk
    linarith
  · intro h
    have : 0 < (Vh - Vg) * k := by linarith
    have := (pos_iff_pos_of_mul_pos this).2 hk
    linarith

/-- DEFINITION. Swapping `j` for `j'` is strictly Bellman-optimal for a trader of type `i`
facing the steady state `p`: for every chance `q` of the offer, every solution of the Bellman
equations (marketabilities `mkt acc p i ·`; production good `i + 1`, which is `j'` or `j`)
values `j'` strictly above `j`. The refusing side is the same statement with `j`, `j'`
exchanged. -/
def SwapOptimal (acc : Profile) (p : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) (u β : ℝ)
    (i j j' : Fin 3) : Prop :=
  ∀ q Vj Vj', 0 ≤ q → mkt acc p i j + q ≤ 1 →
    Bellman (c j) (c j') (mkt acc p i j) (mkt acc p i j') q u β (decide (j' = i + 1)) Vj Vj' →
      Vj < Vj'

/-- PROVED (helper). Marketabilities are probabilities. -/
lemma mkt_mem {acc : Profile} {p : Fin 3 → Fin 3 → ℝ} (hp : Admissible p) (i j : Fin 3) :
    0 ≤ mkt acc p i j ∧ mkt acc p i j ≤ 1 := by
  obtain ⟨h0, _, h1⟩ := hp
  have hle : ∀ i' k, p i' k ≤ 1 := by
    intro i' k
    have hs := h1 i'
    rw [Fin.sum_univ_three] at hs
    fin_cases k <;> simp <;> linarith [h0 i' 0, h0 i' 1, h0 i' 2]
  unfold mkt
  rw [Fin.sum_univ_three]
  have b : ∀ i', 0 ≤ p i' i * (if acc i' i j = true then 1 else 0) ∧
      p i' i * (if acc i' i j = true then 1 else 0) ≤ 1 := by
    intro i'
    split_ifs
    · simp [h0 i' i, hle i' i]
    · simp
  constructor
  · linarith [(b 0).1, (b 1).1, (b 2).1]
  · linarith [(b 0).2, (b 1).2, (b 2).2]

/-- PROVED. Under an admissible steady state, the Kiyotaki–Wright decision rule at the
discounted utility `β u` is exactly strict Bellman optimality: `BestResponse acc p c (β u)`
holds iff every accepted swap, and no refused one, is strictly Bellman-optimal. -/
theorem bestResponse_iff_bellman {acc : Profile} {p : Fin 3 → Fin 3 → ℝ} (hp : Admissible p)
    {c : Fin 3 → ℝ} {u β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    BestResponse acc p c (β * u) ↔
      ∀ i j j', j ≠ i → j' ≠ i → j' ≠ j → (acc i j j' = true ↔ SwapOptimal acc p c u β i j j') := by
  have key : ∀ i j j', (SwapOptimal acc p c u β i j j' ↔
      c j' - c j < (mkt acc p i j' - mkt acc p i j) * (β * u)) := by
    intro i j j'
    obtain ⟨m0, m1⟩ := mkt_mem (acc := acc) hp i j
    obtain ⟨m0', m1'⟩ := mkt_mem (acc := acc) hp i j'
    rw [show (mkt acc p i j' - mkt acc p i j) * (β * u) =
      β * (mkt acc p i j' - mkt acc p i j) * u by ring]
    constructor
    · intro h
      obtain ⟨Vj, Vj', hB⟩ := bellman_exists (cg := c j) (ch := c j') (u := u) hβ0 hβ1 m0
        le_rfl (by linarith) m0' m1' (decide (j' = i + 1))
      exact (bellman_rule hβ0 hβ1 m0 le_rfl (by linarith) m0' m1' hB).1
        (h 0 Vj Vj' le_rfl (by linarith) hB)
    · intro h q Vj Vj' hq hmq hB
      exact (bellman_rule hβ0 hβ1 m0 hq hmq m0' m1' hB).2 h
  unfold BestResponse
  simp only [key]

/-- DEFINITION. A steady-state equilibrium with Bellman-derived decisions: an admissible steady
state at which each type accepts exactly the swaps that are strictly Bellman-optimal. -/
def EquilibriumBellman (acc : Profile) (c : Fin 3 → ℝ) (u β : ℝ) : Prop :=
  ∃ p, Admissible p ∧ Stationary acc p ∧
    ∀ i j j', j ≠ i → j' ≠ i → j' ≠ j → (acc i j j' = true ↔ SwapOptimal acc p c u β i j j')

/-- PROVED (decision rule derived from the Bellman equations). With discount factor
`β ∈ (0, 1)`, `c 0 < c 1 < c 2` and `u > 0`, the fundamental profile is a steady-state
equilibrium iff `c 2 - c 1 > β u / 6` [verify: threshold against Kiyotaki and Wright 1989]. -/
theorem fundamental_iff_bellman {c : Fin 3 → ℝ} {u β : ℝ} (h01 : c 0 < c 1) (h12 : c 1 < c 2)
    (hu : 0 < u) (hβ0 : 0 < β) (hβ1 : β < 1) :
    EquilibriumBellman fund c u β ↔ β * u / 6 < c 2 - c 1 := by
  rw [← fundamental_iff h01 h12 (mul_pos hβ0 hu)]
  constructor
  · rintro ⟨p, hp, hst, h⟩
    exact ⟨p, hp, hst, (bestResponse_iff_bellman hp hβ0 hβ1).2 h⟩
  · rintro ⟨p, hp, hst, h⟩
    exact ⟨p, hp, hst, (bestResponse_iff_bellman hp hβ0 hβ1).1 h⟩

/-- PROVED (decision rule derived from the Bellman equations). With discount factor
`β ∈ (0, 1)`, `c 0 < c 1 < c 2` and `u > 0`, the speculative profile is a steady-state
equilibrium iff `c 2 - c 1 < (√2 - 1) β u / 3` [verify: threshold against Kiyotaki and Wright
1989]. -/
theorem speculative_iff_bellman {c : Fin 3 → ℝ} {u β : ℝ} (h01 : c 0 < c 1) (h12 : c 1 < c 2)
    (hu : 0 < u) (hβ0 : 0 < β) (hβ1 : β < 1) :
    EquilibriumBellman spec c u β ↔ c 2 - c 1 < (Real.sqrt 2 - 1) * (β * u) / 3 := by
  rw [← speculative_iff h01 h12 (mul_pos hβ0 hu)]
  constructor
  · rintro ⟨p, hp, hst, h⟩
    exact ⟨p, hp, hst, (bestResponse_iff_bellman hp hβ0 hβ1).2 h⟩
  · rintro ⟨p, hp, hst, h⟩
    exact ⟨p, hp, hst, (bestResponse_iff_bellman hp hβ0 hβ1).1 h⟩

/-- PROVED (decision rule derived from the Bellman equations). Among the two profiles, type-`0`
traders accept the costliest good `2` as a medium of exchange in some Bellman equilibrium iff
`c 2 - c 1 < (√2 - 1) β u / 3`. -/
theorem medium_of_exchange_iff_bellman {c : Fin 3 → ℝ} {u β : ℝ} (h01 : c 0 < c 1)
    (h12 : c 1 < c 2) (hu : 0 < u) (hβ0 : 0 < β) (hβ1 : β < 1) :
    (∃ acc, (acc = fund ∨ acc = spec) ∧ acc 0 1 2 = true ∧ EquilibriumBellman acc c u β) ↔
      c 2 - c 1 < (Real.sqrt 2 - 1) * (β * u) / 3 := by
  rw [← speculative_iff_bellman h01 h12 hu hβ0 hβ1]
  constructor
  · rintro ⟨acc, rfl | rfl, hacc, heq⟩
    · exact absurd hacc (by decide)
    · exact heq
  · exact fun h => ⟨spec, Or.inr rfl, by decide, h⟩

end FortyTwo.Economics.KiyotakiWright
