/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.ArgmaxUniform
import Signalling.Games.Coordination

set_option linter.unusedSectionVars false

/-!
# Payoff dominance against risk dominance

Harsanyi and Selten's two selection criteria for a coordination game with two strict
equilibria: payoff dominance (the equilibrium both prefer) and risk dominance (the equilibrium
with the larger product of deviation losses).

* `riskDom_iff_payoff` (pure coordination, `N` actions): with zero payoff off the diagonal, the
  two criteria always agree; the larger diagonal payoff is also risk dominant. In that model
  payoffs alone select, so it cannot show a conflict.
* The general symmetric `2 × 2` game: payoffs `a = u(A,A)`, `b = u(A,B)`, `c = u(B,A)`,
  `d = u(B,B)`, a coordination game when `c < a` and `b < d`. `example_conflict` is a stag hunt
  in which the payoff-dominant equilibrium is not risk dominant.
* `agree_prob`: if `a, b, c, d` are i.i.d. from a law with no point masses and symmetric about
  some centre (`ν.map (s − ·) = ν` for some `s`; the uniform law on an interval, the normal
  law), the game is a coordination game with probability `1/4`
  (`coord_prob`), and the payoff-dominant equilibrium is also risk dominant with probability
  `1/6`, so with probability exactly `2/3` given a coordination game (`agree_ratio`).

The `2/3` depends on the law: risk dominance compares sums of payoffs, not their order. Skewed laws do not: a simulation gives about `5/6`
for the exponential law and `1/2` for its mirror image (not formalised).

## References
* J. C. Harsanyi & R. Selten, *A General Theory of Equilibrium Selection in Games*, MIT Press
  (1988).
-/

open MeasureTheory Set
open scoped ENNReal

namespace Unification.Signalling.GameTheory.Selection

open ArgmaxUniform

/-! ### Pure coordination: the criteria agree -/

section Pure

variable {N : ℕ}

/-- DEFINITION. In the `2 × 2` restriction of a two-player game with common payoff `v` to
actions `i, j`, `(i, i)` risk-dominates `(j, j)`: its product of deviation losses is larger. -/
def RiskDom2 (v : Fin N → Fin N → ℝ) (i j : Fin N) : Prop :=
  (v j j - v i j) * (v j j - v j i) < (v i i - v j i) * (v i i - v i j)

/-- PROVED. In pure coordination, `(i, i)` risk-dominates `(j, j)` exactly when it
payoff-dominates it. -/
theorem riskDom_iff_payoff {d : Fin N → ℝ} (hd : ∀ i, 0 < d i) {i j : Fin N} (hij : i ≠ j) :
    RiskDom2 (Coordination.u d) i j ↔ d j < d i := by
  simp only [RiskDom2, Coordination.u, ↓reduceIte, hij, Ne.symm hij, sub_zero]
  have hi := hd i
  have hj := hd j
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

end Pure

/-! ### The symmetric `2 × 2` game -/

/-- DEFINITION. `x = (a, b, c, d)`: `a = u(A,A)`, `b = u(A,B)`, `c = u(B,A)`, `d = u(B,B)`;
both matched profiles are strict equilibria. -/
def CoordGame : Set (Fin 4 → ℝ) := {x | x 2 < x 0 ∧ x 1 < x 3}

/-- DEFINITION. `(A, A)` risk-dominates `(B, B)` (Harsanyi–Selten deviation-loss products). -/
def RiskA (x : Fin 4 → ℝ) : Prop := (x 3 - x 1) * (x 3 - x 1) < (x 0 - x 2) * (x 0 - x 2)

/-- DEFINITION. `(B, B)` risk-dominates `(A, A)`. -/
def RiskB (x : Fin 4 → ℝ) : Prop := (x 0 - x 2) * (x 0 - x 2) < (x 3 - x 1) * (x 3 - x 1)

/-- DEFINITION. The payoff-dominant equilibrium is also risk dominant. -/
def Agree : Set (Fin 4 → ℝ) := {x | (x 3 < x 0 ∧ RiskA x) ∨ (x 0 < x 3 ∧ RiskB x)}

/-- ILLUSTRATION. A stag hunt, `(a, b, c, d) = (10, 0, 9, 5)`: `(A, A)` pays more, but `(B, B)`
risk-dominates. -/
theorem example_conflict : ![10, 0, 9, 5] ∈ CoordGame ∧ ![(10 : ℝ), 0, 9, 5] ∉ Agree := by
  refine ⟨by norm_num [CoordGame], ?_⟩
  simp only [Agree, RiskA, RiskB, Set.mem_ofPred_eq]
  norm_num

/-- DEFINITION. Risk dominance of `A` on a coordination game, linearised. -/
def L : Set (Fin 4 → ℝ) := {x | x 3 - x 1 < x 0 - x 2}

/-- DEFINITION. Risk dominance of `B`, linearised. -/
def R : Set (Fin 4 → ℝ) := {x | x 0 - x 2 < x 3 - x 1}

/-- DEFINITION. The coordination games in which `A` is payoff dominant. -/
def H : Set (Fin 4 → ℝ) := {x | x 2 < x 0 ∧ x 1 < x 3 ∧ x 3 < x 0}

/-- DEFINITION. Those in which `B` is payoff dominant. -/
def H' : Set (Fin 4 → ℝ) := {x | x 2 < x 0 ∧ x 1 < x 3 ∧ x 0 < x 3}

/-- DEFINITION. The first of three orderings making up `H`: `c < b < d < a`. -/
def O1 : Set (Fin 4 → ℝ) := {x | x 2 < x 1 ∧ x 1 < x 3 ∧ x 3 < x 0}
/-- DEFINITION. `b < c < d < a`. -/
def O2 : Set (Fin 4 → ℝ) := {x | x 1 < x 2 ∧ x 2 < x 3 ∧ x 3 < x 0}
/-- DEFINITION. `b < d < c < a`. -/
def O3 : Set (Fin 4 → ℝ) := {x | x 1 < x 3 ∧ x 3 < x 2 ∧ x 2 < x 0}

theorem coord_agree_eq : CoordGame ∩ Agree = (H ∩ L) ∪ (H' ∩ R) := by
  ext x
  simp only [CoordGame, Agree, RiskA, RiskB, H, H', L, R, Set.mem_inter_iff, Set.mem_union,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩
    · left; refine ⟨⟨h1, h2, h3⟩, ?_⟩; nlinarith
    · right; refine ⟨⟨h1, h2, h3⟩, ?_⟩; nlinarith
  · rintro (⟨⟨h1, h2, h3⟩, h4⟩ | ⟨⟨h1, h2, h3⟩, h4⟩)
    · exact ⟨⟨h1, h2⟩, Or.inl ⟨h3, by nlinarith⟩⟩
    · exact ⟨⟨h1, h2⟩, Or.inr ⟨h3, by nlinarith⟩⟩

/-! ### Measure -/

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν]

local notation "μ" => Measure.pi fun _ : Fin 4 => ν

theorem le_of_sub_null {A B N : Set (Fin 4 → ℝ)} (h : A ⊆ B ∪ N) (hN : (μ) N = 0) :
    (μ) A ≤ (μ) B :=
  calc (μ) A ≤ (μ) (B ∪ N) := measure_mono h
    _ ≤ (μ) B + (μ) N := measure_union_le _ _
    _ = (μ) B := by rw [hN, add_zero]

theorem perm_pre (σ : Equiv.Perm (Fin 4)) {S : Set (Fin 4 → ℝ)} (hS : MeasurableSet S) :
    (μ) ((fun x => x ∘ σ) ⁻¹' S) = (μ) S := by
  rw [← Measure.map_apply (measurable_perm σ) hS, pi_exchangeable ν σ]

theorem ms_lt' (i j : Fin 4) : MeasurableSet {x : Fin 4 → ℝ | x i < x j} :=
  measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem ms_L : MeasurableSet L :=
  measurableSet_lt ((measurable_pi_apply 3).sub (measurable_pi_apply 1))
    ((measurable_pi_apply 0).sub (measurable_pi_apply 2))

theorem ms_R : MeasurableSet R :=
  measurableSet_lt ((measurable_pi_apply 0).sub (measurable_pi_apply 2))
    ((measurable_pi_apply 3).sub (measurable_pi_apply 1))

theorem ms3 (i j k l p q : Fin 4) :
    MeasurableSet {x : Fin 4 → ℝ | x i < x j ∧ x k < x l ∧ x p < x q} :=
  (ms_lt' i j).inter ((ms_lt' k l).inter (ms_lt' p q))

theorem ms2 (i j k l : Fin 4) : MeasurableSet {x : Fin 4 → ℝ | x i < x j ∧ x k < x l} :=
  (ms_lt' i j).inter (ms_lt' k l)

theorem ties_null : (μ) Ties = 0 := pi_no_ties ν

theorem mem_ties {x : Fin 4 → ℝ} {i j : Fin 4} (hij : i ≠ j) (h : x i = x j) : x ∈ Ties :=
  ⟨i, j, hij, h⟩

/-- BRIDGE. A coordination game arises with probability `1/4`. -/
theorem coord_prob : (μ) CoordGame = 4⁻¹ := by
  set P2 : Set (Fin 4 → ℝ) := {x | x 0 < x 2 ∧ x 1 < x 3}
  set P3 : Set (Fin 4 → ℝ) := {x | x 2 < x 0 ∧ x 3 < x 1}
  set P4 : Set (Fin 4 → ℝ) := {x | x 0 < x 2 ∧ x 3 < x 1}
  have e2 : (fun x => x ∘ Equiv.swap (0 : Fin 4) 2) ⁻¹' CoordGame = P2 := by
    ext x; simp [CoordGame, P2, Equiv.swap_apply_def]
  have e3 : (fun x => x ∘ Equiv.swap (1 : Fin 4) 3) ⁻¹' CoordGame = P3 := by
    ext x; simp [CoordGame, P3, Equiv.swap_apply_def]
  have e4 : (fun x => x ∘ Equiv.swap (1 : Fin 4) 3) ⁻¹' P2 = P4 := by
    ext x; simp [P2, P4, Equiv.swap_apply_def]
  have hC : MeasurableSet CoordGame := ms2 2 0 1 3
  have h2 : (μ) P2 = (μ) CoordGame := by rw [← e2, perm_pre ν _ hC]
  have h3 : (μ) P3 = (μ) CoordGame := by rw [← e3, perm_pre ν _ hC]
  have h4 : (μ) P4 = (μ) CoordGame := by rw [← e4, perm_pre ν _ (ms2 0 2 1 3), h2]
  have hsum : (μ) CoordGame + (μ) P2 + (μ) P3 + (μ) P4 = (μ) (CoordGame ∪ P2 ∪ P3 ∪ P4) := by
    rw [measure_union _ (ms2 0 2 3 1), measure_union _ (ms2 2 0 3 1), measure_union _ (ms2 0 2 1 3)]
    · rw [Set.disjoint_left]; rintro x ⟨h, _⟩ ⟨h', _⟩; linarith
    · rw [Set.disjoint_left]
      rintro x (⟨_, h⟩ | ⟨_, h⟩) ⟨_, h'⟩ <;> linarith
    · rw [Set.disjoint_left]
      rintro x ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) ⟨h', h''⟩
      · linarith
      · linarith
      · linarith
  have hcover : (univ : Set (Fin 4 → ℝ)) ⊆ (CoordGame ∪ P2 ∪ P3 ∪ P4) ∪ Ties := by
    intro x _
    rcases lt_trichotomy (x 2) (x 0) with h1 | h1 | h1
    · rcases lt_trichotomy (x 1) (x 3) with h2 | h2 | h2
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, h2⟩)))
      · exact Or.inr (mem_ties (by decide) h2)
      · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))
    · exact Or.inr (mem_ties (by decide) h1)
    · rcases lt_trichotomy (x 1) (x 3) with h2 | h2 | h2
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h1, h2⟩)))
      · exact Or.inr (mem_ties (by decide) h2)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
  have hle : (1 : ℝ≥0∞) ≤ 4 * (μ) CoordGame := by
    calc (1 : ℝ≥0∞) = (μ) univ := measure_univ.symm
      _ ≤ (μ) (CoordGame ∪ P2 ∪ P3 ∪ P4) := le_of_sub_null ν hcover (ties_null ν)
      _ = 4 * (μ) CoordGame := by rw [← hsum, h2, h3, h4]; ring
  have hge : 4 * (μ) CoordGame ≤ 1 := by
    calc 4 * (μ) CoordGame = (μ) (CoordGame ∪ P2 ∪ P3 ∪ P4) := by
          rw [← hsum, h2, h3, h4]; ring
      _ ≤ 1 := prob_le_one
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact le_antisymm hge hle)

/-! ### The boundary and the symmetries -/

/-- DEFINITION. The coordinate permutation `(a, b, c, d) ↦ (b, a, d, c)`. -/
def flipP : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3

/-- DEFINITION. The coordinate permutation `(a, b, c, d) ↦ (d, c, b, a)`. -/
def mirrorP : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

@[simp] theorem flipP_0 : flipP 0 = 1 := by decide
@[simp] theorem flipP_1 : flipP 1 = 0 := by decide
@[simp] theorem flipP_2 : flipP 2 = 3 := by decide
@[simp] theorem flipP_3 : flipP 3 = 2 := by decide
@[simp] theorem mirrorP_0 : mirrorP 0 = 3 := by decide
@[simp] theorem mirrorP_1 : mirrorP 1 = 2 := by decide
@[simp] theorem mirrorP_2 : mirrorP 2 = 1 := by decide
@[simp] theorem mirrorP_3 : mirrorP 3 = 0 := by decide

theorem bd_null : (μ) {x : Fin 4 → ℝ | x 0 = x 2 + x 3 - x 1} = 0 := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => ν) 0
  set S : Set (ℝ × (Fin 3 → ℝ)) := {p | p.1 = p.2 1 + p.2 2 - p.2 0}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_fst
    ((((measurable_pi_apply 1).comp measurable_snd).add
      ((measurable_pi_apply 2).comp measurable_snd)).sub ((measurable_pi_apply 0).comp measurable_snd))
  have hpre : {x : Fin 4 → ℝ | x 0 = x 2 + x 3 - x 1} =
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0 ⁻¹' S := by
    ext x
    simp [S, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
    rfl
  rw [hpre, hmp.measure_preimage hS.nullMeasurableSet, Measure.prod_apply_symm hS]
  have : ∀ y : Fin 3 → ℝ, ν ((fun a => (a, y)) ⁻¹' S) = 0 := by
    intro y
    have : (fun a => (a, y)) ⁻¹' S = {y 1 + y 2 - y 0} := by ext a; simp [S]
    rw [this, measure_singleton]
  simp [this]

theorem L_R_cover (A : Set (Fin 4 → ℝ)) :
    A ⊆ ((A ∩ L) ∪ (A ∩ R)) ∪ {x : Fin 4 → ℝ | x 0 = x 2 + x 3 - x 1} := by
  intro x hx
  rcases lt_trichotomy (x 3 - x 1) (x 0 - x 2) with h | h | h
  · exact Or.inl (Or.inl ⟨hx, h⟩)
  · right; show x 0 = x 2 + x 3 - x 1; linarith
  · exact Or.inl (Or.inr ⟨hx, h⟩)

theorem L_R_disjoint (A : Set (Fin 4 → ℝ)) : Disjoint (A ∩ L) (A ∩ R) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, h⟩ ⟨_, h'⟩
  simp only [L, R, Set.mem_ofPred_eq] at h h'
  linarith

/-- PROVED. For a law symmetric about `s/2`, the map `(a, b, c, d) ↦ (s−b, s−a, s−d, s−c)` preserves
probability; it preserves the orderings `O2`, `O3` and swaps the
two risk-dominance regions. -/
theorem reflect_pre (s : ℝ) (hsym : ν.map (fun t => s - t) = ν) {S : Set (Fin 4 → ℝ)} (hS : MeasurableSet S) :
    (μ) ((fun x => x ∘ flipP) ⁻¹'
      ((fun x : Fin 4 → ℝ => fun i => s - x i) ⁻¹' S)) = (μ) S := by
  have hneg : MeasurePreserving (fun x : Fin 4 → ℝ => fun i => s - x i) (μ) (μ) :=
    measurePreserving_pi _ _ (fun _ => ⟨measurable_const.sub measurable_id, hsym⟩)
  rw [perm_pre ν _ (hneg.measurable hS), hneg.measure_preimage hS.nullMeasurableSet]

theorem half (s : ℝ) (hsym : ν.map (fun t => s - t) = ν) {O : Set (Fin 4 → ℝ)} (hO : MeasurableSet O)
    (hflip : (fun x => x ∘ flipP) ⁻¹'
      ((fun x : Fin 4 → ℝ => fun i => s - x i) ⁻¹' (O ∩ L)) = O ∩ R) :
    (μ) (O ∩ L) + (μ) (O ∩ L) = (μ) O := by
  have hR : (μ) (O ∩ R) = (μ) (O ∩ L) := by rw [← hflip, reflect_pre ν s hsym (hO.inter ms_L)]
  have hunion : (μ) ((O ∩ L) ∪ (O ∩ R)) = (μ) (O ∩ L) + (μ) (O ∩ L) := by
    rw [measure_union (L_R_disjoint O) (hO.inter ms_R), hR]
  rw [← hunion]
  refine le_antisymm (measure_mono ?_) (le_of_sub_null ν (L_R_cover O) (bd_null ν))
  rintro x (⟨h, _⟩ | ⟨h, _⟩) <;> exact h

/-! ### The probability of agreement -/

/-- PROVED (not checked against the literature). For
i.i.d. payoffs from a law with no point masses and symmetric about a centre, the payoff-dominant
equilibrium of a symmetric `2 × 2` coordination game is also risk dominant with probability
exactly `2/3` of the probability of a coordination game. -/
theorem agree_ratio (s : ℝ) (hsym : ν.map (fun t => s - t) = ν) :
    3 * (μ) (CoordGame ∩ Agree) = 2 * (μ) CoordGame := by
  have hO1 : MeasurableSet O1 := ms3 2 1 1 3 3 0
  have hO2 : MeasurableSet O2 := ms3 1 2 2 3 3 0
  have hO3 : MeasurableSet O3 := ms3 1 3 3 2 2 0
  have hH : MeasurableSet H := ms3 2 0 1 3 3 0
  have hH' : MeasurableSet H' := ms3 2 0 1 3 0 3
  -- the three orderings have equal probability
  have e12 : (fun x => x ∘ Equiv.swap (1 : Fin 4) 2) ⁻¹' O1 = O2 := by
    ext x; simp [O1, O2, Equiv.swap_apply_def]
  have e23 : (fun x => x ∘ Equiv.swap (2 : Fin 4) 3) ⁻¹' O2 = O3 := by
    ext x; simp [O2, O3, Equiv.swap_apply_def]
  have m2 : (μ) O2 = (μ) O1 := by rw [← e12, perm_pre ν _ hO1]
  have m3 : (μ) O3 = (μ) O1 := by rw [← e23, perm_pre ν _ hO2, m2]
  -- `H` is the union of the three orderings, up to ties
  have d12 : Disjoint O1 O2 := by
    rw [Set.disjoint_left]; rintro x ⟨h, _, _⟩ ⟨h', _, _⟩; linarith
  have d123 : Disjoint (O1 ∪ O2) O3 := by
    rw [Set.disjoint_left]; rintro x (⟨_, h, _⟩ | ⟨_, h, _⟩) ⟨_, h', h''⟩ <;> linarith
  have hsubH : O1 ∪ O2 ∪ O3 ⊆ H := by
    rintro x ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  have hHsub : H ⊆ (O1 ∪ O2 ∪ O3) ∪ Ties := by
    rintro x ⟨h1, h2, h3⟩
    rcases lt_trichotomy (x 2) (x 1) with h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨h, h2, h3⟩))
    · exact Or.inr (mem_ties (by decide) h)
    · rcases lt_trichotomy (x 2) (x 3) with h' | h' | h'
      · exact Or.inl (Or.inl (Or.inr ⟨h, h', h3⟩))
      · exact Or.inr (mem_ties (by decide) h')
      · exact Or.inl (Or.inr ⟨h2, h', h1⟩)
  have mH : (μ) H = (μ) O1 + (μ) O2 + (μ) O3 := by
    rw [← measure_union d12 hO2, ← measure_union d123 hO3]
    exact le_antisymm (le_of_sub_null ν hHsub (ties_null ν)) (measure_mono hsubH)
  -- `H ∩ L` splits the same way; the first ordering lies inside `L`
  have hO1L : O1 ⊆ L := by
    rintro x ⟨h1, h2, h3⟩; show x 3 - x 1 < x 0 - x 2; linarith
  have d12L : Disjoint O1 (O2 ∩ L) := d12.mono_right Set.inter_subset_left
  have d123L : Disjoint (O1 ∪ (O2 ∩ L)) (O3 ∩ L) :=
    (d123.mono_left (Set.union_subset_union_right _ Set.inter_subset_left)).mono_right
      Set.inter_subset_left
  have mHL : (μ) (H ∩ L) = (μ) O1 + (μ) (O2 ∩ L) + (μ) (O3 ∩ L) := by
    rw [← measure_union d12L (hO2.inter ms_L), ← measure_union d123L (hO3.inter ms_L)]
    refine le_antisymm (le_of_sub_null ν ?_ (ties_null ν)) (measure_mono ?_)
    · rintro x ⟨hx, hL⟩
      rcases hHsub hx with ((h | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr ⟨h, hL⟩))
      · exact Or.inl (Or.inr ⟨h, hL⟩)
      · exact Or.inr h
    · rintro x ((h | ⟨h, hL⟩) | ⟨h, hL⟩)
      · exact ⟨hsubH (Or.inl (Or.inl h)), hO1L h⟩
      · exact ⟨hsubH (Or.inl (Or.inr h)), hL⟩
      · exact ⟨hsubH (Or.inr h), hL⟩
  -- on the other two orderings, the reflection halves the probability
  have f2 : (fun x => x ∘ flipP) ⁻¹'
      ((fun x : Fin 4 → ℝ => fun i => s - x i) ⁻¹' (O2 ∩ L)) = O2 ∩ R := by
    ext x
    simp only [O2, L, R, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Function.comp_apply, flipP_0, flipP_1, flipP_2, flipP_3]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  have f3 : (fun x => x ∘ flipP) ⁻¹'
      ((fun x : Fin 4 → ℝ => fun i => s - x i) ⁻¹' (O3 ∩ L)) = O3 ∩ R := by
    ext x
    simp only [O3, L, R, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Function.comp_apply, flipP_0, flipP_1, flipP_2, flipP_3]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  have q2 := half ν s hsym hO2 f2
  have q3 := half ν s hsym hO3 f3
  -- `H'` mirrors `H` under `(a, b, c, d) ↦ (d, c, b, a)`
  have eHH : (fun x => x ∘ mirrorP) ⁻¹' H = H' := by
    ext x; simp [H, H']; tauto
  have eHHL : (fun x => x ∘ mirrorP) ⁻¹' (H ∩ L) = H' ∩ R := by
    ext x
    simp only [H, H', L, R, Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Function.comp_apply, mirrorP_0, mirrorP_1, mirrorP_2, mirrorP_3]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  have mH' : (μ) H' = (μ) H := by rw [← eHH, perm_pre ν _ hH]
  have mH'R : (μ) (H' ∩ R) = (μ) (H ∩ L) := by rw [← eHHL, perm_pre ν _ (hH.inter ms_L)]
  -- assemble
  have dHH : Disjoint H H' := by
    rw [Set.disjoint_left]; rintro x ⟨_, _, h⟩ ⟨_, _, h'⟩; linarith
  have mC : (μ) CoordGame = (μ) H + (μ) H := by
    rw [← mH']
    nth_rewrite 1 [mH']
    rw [← measure_union dHH hH']
    refine le_antisymm (le_of_sub_null ν ?_ (ties_null ν)) (measure_mono ?_)
    · rintro x ⟨h1, h2⟩
      rcases lt_trichotomy (x 3) (x 0) with h | h | h
      · exact Or.inl (Or.inl ⟨h1, h2, h⟩)
      · exact Or.inr (mem_ties (by decide) h)
      · exact Or.inl (Or.inr ⟨h1, h2, h⟩)
    · rintro x (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  have mCA : (μ) (CoordGame ∩ Agree) = (μ) (H ∩ L) + (μ) (H ∩ L) := by
    rw [coord_agree_eq, measure_union ((dHH.mono Set.inter_subset_left Set.inter_subset_left))
      (hH'.inter ms_R), mH'R]
  rw [mCA, mC, mHL, mH, m2, m3]
  rw [m2] at q2
  rw [m3] at q3
  calc 3 * ((μ) O1 + (μ) (O2 ∩ L) + (μ) (O3 ∩ L) + ((μ) O1 + (μ) (O2 ∩ L) + (μ) (O3 ∩ L)))
      = 6 * (μ) O1 + 3 * ((μ) (O2 ∩ L) + (μ) (O2 ∩ L)) + 3 * ((μ) (O3 ∩ L) + (μ) (O3 ∩ L)) := by
        ring
    _ = 2 * ((μ) O1 + (μ) O1 + (μ) O1 + ((μ) O1 + (μ) O1 + (μ) O1)) := by rw [q2, q3]; ring

/-- PROVED. The payoff-dominant equilibrium of a random
symmetric `2 × 2` coordination game is also risk dominant with probability `1/6` overall. -/
theorem agree_prob (s : ℝ) (hsym : ν.map (fun t => s - t) = ν) : (μ) (CoordGame ∩ Agree) = 6⁻¹ := by
  have h := agree_ratio ν s hsym
  rw [coord_prob ν] at h
  have h6 : 6 * (μ) (CoordGame ∩ Agree) = 1 := by
    calc 6 * (μ) (CoordGame ∩ Agree) = 2 * (3 * (μ) (CoordGame ∩ Agree)) := by ring
      _ = 4 * 4⁻¹ := by rw [h]; ring
      _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h6)

/-- PROVED. Conditional on a coordination game, the payoff-dominant equilibrium is risk dominant
with probability exactly `2/3`. -/
theorem agree_cond (s : ℝ) (hsym : ν.map (fun t => s - t) = ν) :
    ((μ) (CoordGame ∩ Agree)).toReal / ((μ) CoordGame).toReal = 2 / 3 := by
  rw [agree_prob ν s hsym, coord_prob ν, ENNReal.toReal_inv, ENNReal.toReal_inv]
  norm_num

end Unification.Signalling.GameTheory.Selection

#print axioms Unification.Signalling.GameTheory.Selection.riskDom_iff_payoff
#print axioms Unification.Signalling.GameTheory.Selection.example_conflict
#print axioms Unification.Signalling.GameTheory.Selection.coord_prob
#print axioms Unification.Signalling.GameTheory.Selection.agree_ratio
#print axioms Unification.Signalling.GameTheory.Selection.agree_prob
#print axioms Unification.Signalling.GameTheory.Selection.agree_cond
