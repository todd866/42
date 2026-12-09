/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# The first fundamental theorem of welfare economics (finite exchange economy)

Finitely many individuals `ι` and goods `G`. Individual `i` has a consumption set
`X i ⊆ ℝ^G`, a utility function `u i` and an endowment `e i`. Prices `p : G → ℝ` are
arbitrary (no sign restriction is needed).

* A *competitive equilibrium* `(p, x)`: the allocation `x` is feasible (each bundle in its
  consumption set; total consumption equals total endowment), each `x i` is affordable at
  `p` and maximises `u i` over the affordable part of `X i`.
* *Local non-satiation* of `u i` on `X i`: arbitrarily close (coordinatewise) to any bundle
  in `X i` there is a strictly better bundle in `X i`.
* *Pareto efficiency*: no feasible allocation makes everyone at least as well off and someone
  strictly better off.

## Main results

* `cost_ge_of_weakly_preferred`: under local non-satiation, any bundle in `X i` that `i`
  weakly prefers to her equilibrium bundle costs at least her wealth. This is proved from
  local non-satiation, not assumed.
* `cost_gt_of_strictly_preferred`: any strictly preferred bundle costs strictly more than her
  wealth.
* `first_welfare_theorem`: if every individual's utility is locally non-satiated, every
  competitive-equilibrium allocation is Pareto efficient.

Preferences are represented by utility functions; the theorem is usually stated for
rational preference relations, of which this is the utility-representable case.

## References

* K. J. Arrow (1951), "An extension of the basic theorems of classical welfare economics",
  *Proc. Second Berkeley Symposium*, 507–532 [verify].
* G. Debreu (1959), *Theory of Value*, Ch. 6 [verify].
* A. Mas-Colell, M. D. Whinston and J. R. Green (1995), *Microeconomic Theory*,
  Proposition 16.C.1 [verify].

Prior art: Isabelle/HOL, Archive of Formal Proofs entry `First_Welfare_Theorem` (Parsert and
Kaliszyk, 2017) [verify]. No Lean formalisation was found in searches on 9 Dec 2026. This
module is an independent re-proof.
-/

namespace FortyTwo.Economics.Welfare

open Finset

variable {ι G : Type*} [Fintype ι] [Fintype G]

/-- DEFINITION. A finite exchange economy. -/
structure Economy (ι G : Type*) where
  X : ι → Set (G → ℝ)
  u : ι → (G → ℝ) → ℝ
  e : ι → G → ℝ

/-- DEFINITION. Value of a bundle at prices `p`. -/
def value (p x : G → ℝ) : ℝ := ∑ g, p g * x g

variable (E : Economy ι G)

namespace Economy

/-- DEFINITION. A feasible allocation: each bundle in its consumption set, and total
consumption equals total endowment. -/
def Feasible (x : ι → G → ℝ) : Prop := (∀ i, x i ∈ E.X i) ∧ ∑ i, x i = ∑ i, E.e i

/-- DEFINITION. Local non-satiation of individual `i`'s utility on her consumption set. -/
def LocallyNonsatiated (i : ι) : Prop :=
  ∀ x ∈ E.X i, ∀ ε > 0, ∃ y ∈ E.X i, (∀ g, |y g - x g| < ε) ∧ E.u i x < E.u i y

/-- DEFINITION. `(p, x)` is a competitive (Walrasian) equilibrium. -/
def IsCompetitiveEquilibrium (p : G → ℝ) (x : ι → G → ℝ) : Prop :=
  E.Feasible x ∧ ∀ i, value p (x i) ≤ value p (E.e i) ∧
    ∀ y ∈ E.X i, value p y ≤ value p (E.e i) → E.u i y ≤ E.u i (x i)

/-- DEFINITION. Pareto efficiency of a feasible allocation. -/
def ParetoEfficient (x : ι → G → ℝ) : Prop :=
  E.Feasible x ∧ ¬ ∃ y, E.Feasible y ∧ (∀ i, E.u i (x i) ≤ E.u i (y i)) ∧
    ∃ i, E.u i (x i) < E.u i (y i)

variable {E}

lemma value_sub_le (p y z : G → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ g, |z g - y g| < ε) :
    value p z - value p y ≤ (∑ g, |p g|) * ε := by
  unfold value
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro g _
  calc p g * z g - p g * y g = p g * (z g - y g) := by ring
    _ ≤ |p g * (z g - y g)| := le_abs_self _
    _ = |p g| * |z g - y g| := abs_mul _ _
    _ ≤ |p g| * ε := mul_le_mul_of_nonneg_left (h g).le (abs_nonneg _)

/-- PROVED. Under local non-satiation, every bundle in `X i` that `i` weakly prefers to her
equilibrium bundle costs at least her wealth. -/
theorem cost_ge_of_weakly_preferred {p : G → ℝ} {x : ι → G → ℝ}
    (hce : E.IsCompetitiveEquilibrium p x) {i : ι} (hlns : E.LocallyNonsatiated i)
    {y : G → ℝ} (hy : y ∈ E.X i) (hpref : E.u i (x i) ≤ E.u i y) :
    value p (E.e i) ≤ value p y := by
  by_contra hlt
  push Not at hlt
  set δ := value p (E.e i) - value p y
  have hδ : 0 < δ := by simp only [δ]; linarith
  set S := ∑ g, |p g|
  have hS : 0 ≤ S := Finset.sum_nonneg (fun g _ => abs_nonneg _)
  set ε := δ / (S + 1)
  have hε : 0 < ε := div_pos hδ (by linarith)
  obtain ⟨z, hz, hclose, hbetter⟩ := hlns y hy ε hε
  have hcost := value_sub_le p y z hε.le hclose
  have hSε : S * ε < δ := by
    have : S * ε = δ * (S / (S + 1)) := by simp only [ε]; field_simp
    rw [this]
    have : S / (S + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith
  have hafford : value p z ≤ value p (E.e i) := by simp only [δ] at hSε; linarith
  have := (hce.2 i).2 z hz hafford
  linarith

/-- PROVED. Every bundle in `X i` that `i` strictly prefers to her equilibrium bundle costs
strictly more than her wealth. -/
theorem cost_gt_of_strictly_preferred {p : G → ℝ} {x : ι → G → ℝ}
    (hce : E.IsCompetitiveEquilibrium p x) {i : ι} {y : G → ℝ} (hy : y ∈ E.X i)
    (hpref : E.u i (x i) < E.u i y) : value p (E.e i) < value p y := by
  by_contra hle
  push Not at hle
  exact absurd ((hce.2 i).2 y hy hle) (not_le.2 hpref)

lemma sum_value (p : G → ℝ) (y : ι → G → ℝ) : ∑ i, value p (y i) = value p (∑ i, y i) := by
  unfold value
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_apply, Finset.mul_sum]

/-- BRIDGE (first fundamental theorem of welfare economics; Arrow 1951, Debreu 1959). If every
individual's utility is locally non-satiated on her consumption set, every competitive
equilibrium allocation is Pareto efficient. -/
theorem first_welfare_theorem {p : G → ℝ} {x : ι → G → ℝ}
    (hlns : ∀ i, E.LocallyNonsatiated i) (hce : E.IsCompetitiveEquilibrium p x) :
    E.ParetoEfficient x := by
  refine ⟨hce.1, ?_⟩
  rintro ⟨y, hyF, hweak, j, hj⟩
  have hge : ∀ i, value p (E.e i) ≤ value p (y i) := fun i =>
    cost_ge_of_weakly_preferred hce (hlns i) (hyF.1 i) (hweak i)
  have hgt : value p (E.e j) < value p (y j) := cost_gt_of_strictly_preferred hce (hyF.1 j) hj
  have hsum : ∑ i, value p (E.e i) < ∑ i, value p (y i) :=
    Finset.sum_lt_sum (fun i _ => hge i) ⟨j, mem_univ _, hgt⟩
  rw [sum_value, sum_value, hyF.2] at hsum
  exact lt_irrefl _ hsum

end Economy

end FortyTwo.Economics.Welfare
