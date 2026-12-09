/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# The Nash bargaining solution (two bargainers)

Two individuals bargain over a compact convex set `U ⊆ ℝ²` of utility pairs they could agree on;
if they fail to agree they get the disagreement point `d ∈ U`. Some agreement makes both
strictly better off than `d`. A *bargaining solution* `f` picks an agreement for every such
problem.

## Main results

* `exists_nash`, `nash_unique`: the Nash product `(u₁ - d₁)(u₂ - d₂)` has exactly one maximiser
  over the agreements at least as good as `d` for both.
* `nash_support`: at the maximiser `z`, every agreement satisfies
  `(u₁ - d₁)/(z₁ - d₁) + (u₂ - d₂)/(z₂ - d₂) ≤ 2` (a supporting line).
* `nash_characterization` (BRIDGE, Nash 1950): any solution that is Pareto efficient,
  symmetric, invariant under positive affine rescaling of either bargainer's utility, and
  independent of irrelevant alternatives, picks the maximiser of the Nash product.
* `solution_unique`: hence any two such solutions agree on every problem.
* `nashSol_axioms` (BRIDGE, existence): the Nash product maximiser satisfies the axioms, so
  they are satisfiable and the characterization is not vacuous.

## References

* J. F. Nash (1950), "The bargaining problem", *Econometrica* 18(2), 155–162.
* M. J. Osborne and A. Rubinstein (1994), *A Course in Game Theory*, MIT Press, ch. 15 [verify]
  (the proof followed).
-/

namespace FortyTwo.Economics.NashBargaining

/-- DEFINITION. A two-person bargaining problem: a compact convex set of feasible utility
pairs, a disagreement point in it, and an agreement strictly better for both. -/
structure Problem where
  /-- Feasible utility pairs. -/
  U : Set (ℝ × ℝ)
  /-- Disagreement point. -/
  d : ℝ × ℝ
  convex : Convex ℝ U
  compact : IsCompact U
  d_mem : d ∈ U
  strict : ∃ u ∈ U, d.1 < u.1 ∧ d.2 < u.2

namespace Problem

/-- DEFINITION. The Nash product. -/
def gain (P : Problem) (u : ℝ × ℝ) : ℝ := (u.1 - P.d.1) * (u.2 - P.d.2)

/-- DEFINITION. `z` maximises the Nash product among feasible agreements weakly better than
`d` for both bargainers. -/
def IsNash (P : Problem) (z : ℝ × ℝ) : Prop :=
  z ∈ P.U ∧ P.d.1 ≤ z.1 ∧ P.d.2 ≤ z.2 ∧
    ∀ u ∈ P.U, P.d.1 ≤ u.1 → P.d.2 ≤ u.2 → P.gain u ≤ P.gain z

/-- PROVED. A maximiser of the Nash product exists. -/
theorem exists_nash (P : Problem) : ∃ z, P.IsNash z := by
  set K := P.U ∩ ({u : ℝ × ℝ | P.d.1 ≤ u.1} ∩ {u | P.d.2 ≤ u.2})
  have hK : IsCompact K := P.compact.inter_right
    ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))
  have hcont : Continuous P.gain := by unfold gain; fun_prop
  obtain ⟨z, hzK, hmax⟩ := hK.exists_isMaxOn
    ⟨P.d, P.d_mem, show P.d.1 ≤ P.d.1 from le_rfl, show P.d.2 ≤ P.d.2 from le_rfl⟩
    hcont.continuousOn
  refine ⟨z, hzK.1, hzK.2.1, hzK.2.2, fun u hu h1 h2 => ?_⟩
  exact isMaxOn_iff.1 hmax u ⟨hu, h1, h2⟩

/-- PROVED (helper). At a maximiser both bargainers gain strictly. -/
lemma nash_pos {P : Problem} {z : ℝ × ℝ} (hz : P.IsNash z) :
    P.d.1 < z.1 ∧ P.d.2 < z.2 := by
  obtain ⟨u, hu, h1, h2⟩ := P.strict
  have hgu : 0 < P.gain u := mul_pos (by linarith) (by linarith)
  have := hz.2.2.2 u hu h1.le h2.le
  unfold gain at hgu this
  obtain ⟨_, hz1, hz2, _⟩ := hz
  constructor
  · by_contra h; push Not at h
    have : z.1 - P.d.1 = 0 := by linarith
    nlinarith
  · by_contra h; push Not at h
    have : z.2 - P.d.2 = 0 := by linarith
    nlinarith

/-- PROVED. The maximiser of the Nash product is unique. -/
theorem nash_unique {P : Problem} {z z' : ℝ × ℝ} (hz : P.IsNash z) (hz' : P.IsNash z') :
    z = z' := by
  obtain ⟨ha1, ha2⟩ := nash_pos hz
  obtain ⟨hb1, hb2⟩ := nash_pos hz'
  have hm : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z' ∈ P.U :=
    P.convex hz.1 hz'.1 (by norm_num) (by norm_num) (by norm_num)
  have e1 := hz.2.2.2 z' hz'.1 hz'.2.1 hz'.2.2.1
  have e2 := hz'.2.2.2 z hz.1 hz.2.1 hz.2.2.1
  have e3 := hz.2.2.2 _ hm (by simp; linarith) (by simp; linarith)
  unfold gain at e1 e2 e3
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e3
  set a1 := z.1 - P.d.1; set a2 := z.2 - P.d.2
  set b1 := z'.1 - P.d.1; set b2 := z'.2 - P.d.2
  have hp : a1 * a2 = b1 * b2 := le_antisymm e2 e1
  have hmid : (a1 + b1) * (a2 + b2) ≤ 4 * (a1 * a2) := by
    have : (1 / 2 * z.1 + 1 / 2 * z'.1 - P.d.1) = (a1 + b1) / 2 := by
      simp only [a1, b1]; ring
    have h' : (1 / 2 * z.2 + 1 / 2 * z'.2 - P.d.2) = (a2 + b2) / 2 := by
      simp only [a2, b2]; ring
    rw [this, h'] at e3; nlinarith
  have hcross : 0 ≤ (a1 - b1) * (a2 - b2) := by nlinarith
  have h1 : a1 = b1 := by
    rcases lt_trichotomy a1 b1 with h | h | h
    · have : a2 > b2 := by
        by_contra h2; push Not at h2
        have := mul_lt_mul_of_pos_right h (show 0 < a2 by linarith)
        nlinarith
      nlinarith
    · exact h
    · have : a2 < b2 := by
        by_contra h2; push Not at h2
        have := mul_lt_mul_of_pos_right h (show 0 < a2 by linarith)
        nlinarith
      nlinarith
  have h2 : a2 = b2 := by
    rw [h1] at hp
    exact mul_left_cancel₀ (show b1 ≠ 0 by linarith) hp
  exact Prod.ext (by simp only [a1, b1] at h1; linarith) (by simp only [a2, b2] at h2; linarith)

/-- PROVED. Supporting line at the maximiser: every feasible agreement satisfies
`(u₁ - d₁)/(z₁ - d₁) + (u₂ - d₂)/(z₂ - d₂) ≤ 2`. -/
theorem nash_support {P : Problem} {z : ℝ × ℝ} (hz : P.IsNash z) {u : ℝ × ℝ} (hu : u ∈ P.U) :
    (u.1 - P.d.1) / (z.1 - P.d.1) + (u.2 - P.d.2) / (z.2 - P.d.2) ≤ 2 := by
  obtain ⟨ha, hb⟩ := nash_pos hz
  have ha' : 0 < z.1 - P.d.1 := by linarith
  have hb' : 0 < z.2 - P.d.2 := by linarith
  set a := z.1 - P.d.1 with ha_def
  set b := z.2 - P.d.2 with hb_def
  set x := (u.1 - P.d.1) / a with hx_def
  set y := (u.2 - P.d.2) / b with hy_def
  have hxa : u.1 - P.d.1 = a * x := by rw [hx_def]; field_simp
  have hyb : u.2 - P.d.2 = b * y := by rw [hy_def]; field_simp
  by_contra hcon
  push Not at hcon
  set s := x + y - 2 with hs_def
  have hs : 0 < s := by linarith
  set M := (x - 1) ^ 2 + (y - 1) ^ 2 + 1 with hM_def
  have hM : 1 ≤ M := by
    have := sq_nonneg (x - 1); have := sq_nonneg (y - 1); linarith
  set t := min 1 s / (2 * M) with ht_def
  have hmin0 : 0 < min 1 s := lt_min one_pos hs
  have ht0 : 0 < t := div_pos hmin0 (by linarith)
  have htM : t * M = min 1 s / 2 := by rw [ht_def]; field_simp
  have htM1 : t * M ≤ 1 / 2 := by rw [htM]; linarith [min_le_left 1 s]
  have htMs : t * M ≤ s / 2 := by rw [htM]; linarith [min_le_right 1 s]
  have ht1 : t ≤ 1 := by
    have : t ≤ t * M := le_mul_of_one_le_right ht0.le hM
    linarith
  have hxM : -M ≤ x - 1 := by
    have := sq_nonneg (x - 1 + 1 / 2); have := sq_nonneg (y - 1)
    nlinarith
  have hyM : -M ≤ y - 1 := by
    have := sq_nonneg (y - 1 + 1 / 2); have := sq_nonneg (x - 1)
    nlinarith
  have hxyM : -M ≤ (x - 1) * (y - 1) := by
    have := sq_nonneg (x - 1 + (y - 1))
    nlinarith
  have hX : 1 / 2 ≤ 1 + t * (x - 1) := by
    have := mul_le_mul_of_nonneg_left hxM ht0.le
    rw [mul_neg] at this; linarith
  have hY : 1 / 2 ≤ 1 + t * (y - 1) := by
    have := mul_le_mul_of_nonneg_left hyM ht0.le
    rw [mul_neg] at this; linarith
  have hprod : 1 < (1 + t * (x - 1)) * (1 + t * (y - 1)) := by
    have key : (1 + t * (x - 1)) * (1 + t * (y - 1)) =
        1 + t * s + t * t * ((x - 1) * (y - 1)) := by rw [hs_def]; ring
    have h1 := mul_le_mul_of_nonneg_left hxyM (mul_nonneg ht0.le ht0.le)
    rw [mul_neg] at h1
    have h2 : t * t * M ≤ t * s / 2 := by
      have := mul_le_mul_of_nonneg_left htMs ht0.le
      calc t * t * M = t * (t * M) := by ring
        _ ≤ t * (s / 2) := this
        _ = t * s / 2 := by ring
    have h3 : 0 < t * s := mul_pos ht0 hs
    rw [key]; linarith
  -- the point `w = (1 - t) z + t u` is feasible and beats `z`
  have hw : (1 - t) • z + t • u ∈ P.U := P.convex hz.1 hu (by linarith) ht0.le (by ring)
  have hw1 : ((1 - t) • z + t • u).1 - P.d.1 = a * (1 + t * (x - 1)) := by
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have : u.1 = P.d.1 + a * x := by linarith
    rw [this, ha_def]; ring
  have hw2 : ((1 - t) • z + t • u).2 - P.d.2 = b * (1 + t * (y - 1)) := by
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have : u.2 = P.d.2 + b * y := by linarith
    rw [this, hb_def]; ring
  have hp1 : 0 < a * (1 + t * (x - 1)) := mul_pos ha' (by linarith)
  have hp2 : 0 < b * (1 + t * (y - 1)) := mul_pos hb' (by linarith)
  have hle := hz.2.2.2 _ hw (by linarith) (by linarith)
  unfold gain at hle
  rw [hw1, hw2] at hle
  have hab : 0 < a * b := mul_pos ha' hb'
  have e : a * (1 + t * (x - 1)) * (b * (1 + t * (y - 1))) =
      (a * b) * ((1 + t * (x - 1)) * (1 + t * (y - 1))) := by ring
  have := mul_lt_mul_of_pos_left hprod hab
  rw [mul_one] at this
  have hzg : (z.1 - P.d.1) * (z.2 - P.d.2) = a * b := rfl
  linarith

/-! ### Rescaling -/

/-- DEFINITION. A positive affine rescaling of each bargainer's utility. -/
def aff (α β : ℝ × ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (α.1 * u.1 + β.1, α.2 * u.2 + β.2)

/-- DEFINITION. The rescaled problem. -/
def map (P : Problem) (α β : ℝ × ℝ) (hα : 0 < α.1 ∧ 0 < α.2) : Problem where
  U := aff α β '' P.U
  d := aff α β P.d
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, P.convex hx hy ha hb hab, ?_⟩
    have hb' : b = 1 - a := by linarith
    subst hb'
    simp only [aff, Prod.smul_mk, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]
    ext <;> simp <;> ring
  compact := P.compact.image (by unfold aff; fun_prop)
  d_mem := Set.mem_image_of_mem _ P.d_mem
  strict := by
    obtain ⟨u, hu, h1, h2⟩ := P.strict
    refine ⟨aff α β u, Set.mem_image_of_mem _ hu, ?_, ?_⟩ <;> simp only [aff]
    · nlinarith [hα.1]
    · nlinarith [hα.2]

end Problem

open Problem

/-- DEFINITION. Nash's four axioms for a bargaining solution `f` (with feasibility). Pareto
efficiency: no feasible agreement is weakly better for both and different. Symmetry: in a
problem symmetric under exchanging the bargainers, both get the same. Scale invariance:
rescaling either bargainer's utility by a positive affine map rescales the outcome. IIA:
shrinking the feasible set while keeping `d` and the chosen point leaves the choice
unchanged. -/
structure Axioms (f : Problem → ℝ × ℝ) : Prop where
  feasible : ∀ P, f P ∈ P.U
  pareto : ∀ P, ∀ u ∈ P.U, (f P).1 ≤ u.1 → (f P).2 ≤ u.2 → u = f P
  symmetric : ∀ P : Problem, (∀ u ∈ P.U, u.swap ∈ P.U) → P.d.1 = P.d.2 → (f P).1 = (f P).2
  scale : ∀ P α β (hα : 0 < α.1 ∧ 0 < α.2), f (P.map α β hα) = aff α β (f P)
  iia : ∀ P Q : Problem, Q.U ⊆ P.U → Q.d = P.d → f P ∈ Q.U → f Q = f P

/-- DEFINITION. The symmetric comparison problem: `v₁ + v₂ ≤ 2`, `v ≥ (-C, -C)`, `d = 0`. -/
def triangle (C : ℝ) (hC : 0 ≤ C) : Problem where
  U := {v | v.1 + v.2 ≤ 2 ∧ -C ≤ v.1 ∧ -C ≤ v.2}
  d := (0, 0)
  convex := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx.2.1 ha, mul_le_mul_of_nonneg_left hy.2.1 hb]
    · nlinarith [mul_le_mul_of_nonneg_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2 hb]
  compact := by
    refine (isCompact_Icc (a := ((-C, -C) : ℝ × ℝ)) (b := (2 + C, 2 + C))).of_isClosed_subset
      ?_ ?_
    · refine (isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter
        ((isClosed_le continuous_const continuous_fst).inter
          (isClosed_le continuous_const continuous_snd))
    · rintro v ⟨h1, h2, h3⟩
      exact ⟨⟨h2, h3⟩, ⟨by show v.1 ≤ 2 + C; linarith, by show v.2 ≤ 2 + C; linarith⟩⟩
  d_mem := ⟨by norm_num, by simp [hC], by simp [hC]⟩
  strict := ⟨(1, 1), ⟨by norm_num, by simp; linarith, by simp; linarith⟩, by simp, by simp⟩

/-- BRIDGE (Nash 1950), proved here for two bargainers. A bargaining solution that is Pareto
efficient, symmetric, scale invariant and independent of irrelevant alternatives picks, in
every problem, the maximiser of the Nash product. -/
theorem nash_characterization {f : Problem → ℝ × ℝ} (hf : Axioms f) (P : Problem) :
    P.IsNash (f P) := by
  obtain ⟨z, hz⟩ := P.exists_nash
  obtain ⟨hza, hzb⟩ := nash_pos hz
  set a := z.1 - P.d.1 with ha_def
  set b := z.2 - P.d.2 with hb_def
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  set α : ℝ × ℝ := (1 / a, 1 / b)
  set β : ℝ × ℝ := (-P.d.1 / a, -P.d.2 / b)
  have hα : 0 < α.1 ∧ 0 < α.2 := ⟨by simp [α, ha], by simp [α, hb]⟩
  set P' := P.map α β hα
  have hT : ∀ u : ℝ × ℝ, aff α β u = ((u.1 - P.d.1) / a, (u.2 - P.d.2) / b) := by
    intro u
    refine Prod.ext ?_ ?_
    · show 1 / a * u.1 + -P.d.1 / a = (u.1 - P.d.1) / a; ring
    · show 1 / b * u.2 + -P.d.2 / b = (u.2 - P.d.2) / b; ring
  have hd' : P'.d = (0, 0) := by
    show aff α β P.d = (0, 0); rw [hT]; simp
  have hz' : aff α β z = (1, 1) := by
    rw [hT]; ext
    · show (z.1 - P.d.1) / a = 1; exact div_self ha.ne'
    · show (z.2 - P.d.2) / b = 1; exact div_self hb.ne'
  obtain ⟨C, hC⟩ := P'.compact.isBounded.exists_norm_le
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC _ P'.d_mem)
  have hlow : ∀ v ∈ P'.U, -C ≤ v.1 ∧ -C ≤ v.2 := by
    intro v hv
    have h := hC v hv
    have h1 : |v.1| ≤ C := le_trans (by simpa using norm_fst_le v) h
    have h2 : |v.2| ≤ C := le_trans (by simpa using norm_snd_le v) h
    exact ⟨(abs_le.1 h1).1, (abs_le.1 h2).1⟩
  set Q := triangle C hC0
  have hsub : P'.U ⊆ Q.U := by
    rintro v hv
    refine ⟨?_, hlow v hv⟩
    obtain ⟨u, hu, rfl⟩ := hv
    rw [hT]
    exact nash_support hz hu
  have hfQ : f Q = (1, 1) := by
    have hsw : ∀ u ∈ Q.U, u.swap ∈ Q.U := by
      intro u hu
      obtain ⟨h1, h2, h3⟩ := hu
      exact ⟨by simp only [Prod.fst_swap, Prod.snd_swap]; linarith, h3, h2⟩
    have hs := hf.symmetric Q hsw rfl
    have hmem := hf.feasible Q
    have hle : (f Q).1 ≤ 1 := by have := hmem.1; linarith
    have hle2 : (f Q).2 ≤ 1 := by have := hmem.1; linarith
    exact (hf.pareto Q (1, 1) ⟨by norm_num, by simp; linarith, by simp; linarith⟩ hle hle2).symm
  have hmemP' : f Q ∈ P'.U := by rw [hfQ, ← hz']; exact Set.mem_image_of_mem _ hz.1
  have hP' : f P' = f Q := hf.iia Q P' hsub (by rw [hd']; rfl) hmemP'
  have hscale := hf.scale P α β hα
  rw [hP', hfQ, hT] at hscale
  have e1 : (f P).1 = z.1 := by
    have := congrArg Prod.fst hscale
    simp only at this
    field_simp at this
    linarith
  have e2 : (f P).2 = z.2 := by
    have := congrArg Prod.snd hscale
    simp only at this
    field_simp at this
    linarith
  have : f P = z := Prod.ext e1 e2
  rw [this]; exact hz

/-- BRIDGE (Nash 1950, uniqueness). Any two solutions satisfying Nash's axioms agree on every
two-person bargaining problem. -/
theorem solution_unique {f g : Problem → ℝ × ℝ} (hf : Axioms f) (hg : Axioms g) (P : Problem) :
    f P = g P :=
  nash_unique (nash_characterization hf P) (nash_characterization hg P)


/-! ### Existence: the Nash solution satisfies the axioms -/

/-- DEFINITION. The Nash solution: the maximiser of the Nash product. -/
noncomputable def nashSol (P : Problem) : ℝ × ℝ := Classical.choose P.exists_nash

/-- PROVED (helper). The Nash solution maximises the Nash product. -/
lemma nashSol_spec (P : Problem) : P.IsNash (nashSol P) := Classical.choose_spec P.exists_nash

/-- BRIDGE (Nash 1950, existence). The Nash solution is feasible, Pareto efficient, symmetric,
scale invariant and independent of irrelevant alternatives; so `Axioms` is satisfiable and
`nash_characterization` is not vacuous. -/
theorem nashSol_axioms : Axioms nashSol where
  feasible P := (nashSol_spec P).1
  pareto P u hu h1 h2 := by
    have hz := nashSol_spec P
    obtain ⟨hz1, hz2⟩ := nash_pos hz
    set z := nashSol P
    have hu1 : P.d.1 ≤ u.1 := by linarith
    have hu2 : P.d.2 ≤ u.2 := by linarith
    have hge : P.gain z ≤ P.gain u := by
      unfold gain
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hnu : P.IsNash u := ⟨hu, hu1, hu2, fun w hw hw1 hw2 =>
      le_trans (hz.2.2.2 w hw hw1 hw2) hge⟩
    exact nash_unique hnu hz
  symmetric P hsym hd := by
    have hz := nashSol_spec P
    set z := nashSol P
    have hg : P.gain z.swap = P.gain z := by
      unfold gain; simp only [Prod.fst_swap, Prod.snd_swap]; rw [hd]; ring
    have hns : P.IsNash z.swap := ⟨hsym z hz.1, by simp only [Prod.fst_swap]; linarith [hz.2.2.1],
      by simp only [Prod.snd_swap]; linarith [hz.2.1], fun w hw hw1 hw2 => by
        rw [hg]; exact hz.2.2.2 w hw hw1 hw2⟩
    have := congrArg Prod.fst (nash_unique hns hz)
    simp only [Prod.fst_swap] at this
    exact this.symm
  scale P α β hα := by
    have hz := nashSol_spec P
    set z := nashSol P
    have hgain : ∀ u, (P.map α β hα).gain (aff α β u) = α.1 * α.2 * P.gain u := by
      intro u; simp only [gain, map, aff]; ring
    have hn : (P.map α β hα).IsNash (aff α β z) := by
      refine ⟨Set.mem_image_of_mem _ hz.1, ?_, ?_, ?_⟩
      · show α.1 * P.d.1 + β.1 ≤ α.1 * z.1 + β.1
        nlinarith [hz.2.1, hα.1]
      · show α.2 * P.d.2 + β.2 ≤ α.2 * z.2 + β.2
        nlinarith [hz.2.2.1, hα.2]
      · rintro _ ⟨u, hu, rfl⟩ h1 h2
        have h1' : P.d.1 ≤ u.1 := by
          have : α.1 * P.d.1 + β.1 ≤ α.1 * u.1 + β.1 := h1
          exact le_of_mul_le_mul_left (by linarith) hα.1
        have h2' : P.d.2 ≤ u.2 := by
          have : α.2 * P.d.2 + β.2 ≤ α.2 * u.2 + β.2 := h2
          exact le_of_mul_le_mul_left (by linarith) hα.2
        rw [hgain, hgain]
        exact mul_le_mul_of_nonneg_left (hz.2.2.2 u hu h1' h2') (by nlinarith [hα.1, hα.2])
    exact nash_unique (nashSol_spec _) hn
  iia P Q hsub hd hmem := by
    have hz := nashSol_spec P
    have hg : ∀ u, Q.gain u = P.gain u := by intro u; simp only [gain, hd]
    have hn : Q.IsNash (nashSol P) := ⟨hmem, by rw [hd]; exact hz.2.1, by rw [hd]; exact hz.2.2.1,
      fun w hw hw1 hw2 => by
        rw [hg, hg]; exact hz.2.2.2 w (hsub hw) (by rw [← hd]; exact hw1)
          (by rw [← hd]; exact hw2)⟩
    exact nash_unique (nashSol_spec Q) hn

end FortyTwo.Economics.NashBargaining
