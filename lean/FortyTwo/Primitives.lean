/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FortyTwo Primitives

Minimal self-contained definitions reused from the 42 programme's political-economy and
honour-swarm modules:

1. **Epistemic status (`ClaimStatus`)**: separates machine-checked theorems (`.proved`) from
   empirical/textual identifications (`.conjecture`) and normative/applied classifications
   (`.judgement`).
2. **Undefined good and projections (`UndefinedGood`, `ProjectionCurriculum`)**:
   the formalism refers to an unspecified high-dimensional good without defining it;
   finite rules and finite projection curricula cannot equal it, while each informative
   projection shrinks the region of states consistent with the curriculum so far.
3. **Rule held as the good with override removed (`FaithfulReadout`, `multilevelWelfare`)**:
   forcing behaviour through a finite `k`-state readout without override caps distinguishable
   behaviours and horizon-`n` futures at `k < |X|`; driving agency to `0` collapses
   multilevel welfare below zero, while the good region is strictly interior and moves with
   conditions.
4. **Readout dimension and the cost of banning noticing (`readoutErrorFloor`, `mseNoGroup`,
   `banNoticingPenalty`)**: forbidding an informative correlated feature increases minimum
   achievable prediction MSE strictly on every task where the feature is informative.
5. **Append-only audit logs (`AppendOnlyLog`)**: tamper-evident recording of disclosures and
   user choices so accountability cannot be forged away.
-/

namespace FortyTwo.Primitives

noncomputable section

open Finset BigOperators

/-! ## Epistemic status -/

/-- Epistemic status separating proved mathematical consequences from empirical/textual
identifications (`conjecture`) and applied policy classifications (`judgement`). -/
inductive ClaimStatus : Type
  | proved
  | conjecture
  | judgement
  deriving DecidableEq, Repr

/-! ## Undefined good and projection curricula -/

/-- Abstract high-dimensional good over a state space `Ω`. The formalism refers to it
as an opaque evaluation map without specifying its closed-form definition. -/
structure UndefinedGood (Ω Val : Type*) where
  eval : Ω → Val
  separates : Function.Injective eval

/-- Any finite rule `R : Ω → Fin k` with `k < |Ω|` merges at least two distinct states. -/
theorem low_dim_rule_merges_states {Ω : Type*} [Fintype Ω] {k : ℕ}
    (R : Ω → Fin k) (hdim : k < Fintype.card Ω) :
    ∃ x y : Ω, x ≠ y ∧ R x = R y := by
  have hlt : Fintype.card (Fin k) < Fintype.card Ω := by
    simpa [Fintype.card_fin] using hdim
  exact Fintype.exists_ne_map_eq_of_card_lt R hlt

/-- No finite rule `R : Ω → Fin k` (`k < |Ω|`) determines an `UndefinedGood`. -/
theorem low_dim_rule_cannot_determine_good {Ω Val : Type*} [Fintype Ω] {k : ℕ}
    (R : Ω → Fin k) (G : UndefinedGood Ω Val) (hdim : k < Fintype.card Ω) :
    ¬ ∃ f : Fin k → Val, ∀ ω : Ω, f (R ω) = G.eval ω := by
  rintro ⟨f, hf⟩
  obtain ⟨x, y, hxy, hR⟩ := low_dim_rule_merges_states R hdim
  have hgx : G.eval x = G.eval y := by
    rw [← hf x, ← hf y, hR]
  exact hxy (G.separates hgx)

/-- A finite curriculum of `m` projections, each into `Fin k`, maps every state to its
joint profile `Fin m → Fin k`. -/
def curriculumProfile {Ω : Type*} {m k : ℕ} (π : Fin m → Ω → Fin k) (ω : Ω) : Fin m → Fin k :=
  fun i => π i ω

/-- **No finite set of projections equals the undefined good:**
if `k ^ m < |Ω|`, the joint profile of `m` projections into `Fin k` still merges distinct
states and cannot determine `G : UndefinedGood Ω Val`. -/
theorem finite_projections_cannot_equal_good {Ω Val : Type*} [Fintype Ω] {m k : ℕ}
    (π : Fin m → Ω → Fin k) (G : UndefinedGood Ω Val) (hdim : k ^ m < Fintype.card Ω) :
    ¬ ∃ f : (Fin m → Fin k) → Val, ∀ ω : Ω, f (curriculumProfile π ω) = G.eval ω := by
  rintro ⟨f, hf⟩
  have hlt : Fintype.card (Fin m → Fin k) < Fintype.card Ω := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hdim
  obtain ⟨x, y, hxy, hprof⟩ := Fintype.exists_ne_map_eq_of_card_lt (curriculumProfile π) hlt
  have hgx : G.eval x = G.eval y := by
    rw [← hf x, ← hf y, hprof]
  exact hxy (G.separates hgx)

/-- The set of states consistent with all projections in a finite family `π` matching
reference state `ω₀`. -/
def consistentRegion {Ω : Type*} [Fintype Ω] {m k : ℕ}
    (π : Fin m → Ω → Fin k) (ω₀ : Ω) : Finset Ω :=
  Finset.univ.filter fun ω => ∀ i : Fin m, π i ω = π i ω₀

/-- Adding one projection `πNew` to a curriculum weakly shrinks the consistent region. -/
theorem curriculum_step_subset {Ω : Type*} [Fintype Ω] {m k : ℕ}
    (π : Fin m → Ω → Fin k) (πNew : Ω → Fin k) (ω₀ : Ω) :
    consistentRegion (Fin.snoc π πNew) ω₀ ⊆ consistentRegion π ω₀ := by
  intro ω hω
  simp only [consistentRegion, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
  intro i
  have hi := hω (Fin.castSucc i)
  simpa [Fin.snoc_castSucc] using hi

/-- Adding a projection that separates at least one previously consistent state strictly
shrinks the cardinality of the consistent region (convergence toward without arrival). -/
theorem curriculum_step_strict_shrink {Ω : Type*} [Fintype Ω] {m k : ℕ}
    (π : Fin m → Ω → Fin k) (πNew : Ω → Fin k) (ω₀ : Ω)
    (hsep : ∃ ω ∈ consistentRegion π ω₀, πNew ω ≠ πNew ω₀) :
    (consistentRegion (Fin.snoc π πNew) ω₀).card < (consistentRegion π ω₀).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨curriculum_step_subset π πNew ω₀, ?_⟩
  intro heq
  obtain ⟨ω, hω, hne⟩ := hsep
  have hmem : ω ∈ consistentRegion (Fin.snoc π πNew) ω₀ := heq ▸ hω
  simp only [consistentRegion, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  have hlast := hmem (Fin.last m)
  simp [Fin.snoc_last] at hlast
  exact hne hlast

/-- Continuous cuts versus whole: reading only coordinate `x` is blind to arbitrary
variation along the dropped axis `y` whenever `w₂ ≠ 0`. -/
theorem coordinate_cut_blind_to_dropped_axis {w₁ w₂ x₀ v : ℝ} (hw₂ : w₂ ≠ 0) :
    ∃ y : ℝ, (Prod.fst (x₀, y) = x₀) ∧ w₁ * x₀ + w₂ * y = v := by
  refine ⟨(v - w₁ * x₀) / w₂, rfl, ?_⟩
  rw [mul_div_cancel₀ _ hw₂]
  ring

/-! ## Strict rule with override removed -/

/-- Behaviour forced to factor through a finite `k`-state readout with no override. -/
structure FaithfulReadout (X : Type*) (k : ℕ) where
  readout : X → Fin k
  next : Fin k → Fin k
  dynamics : X → X
  dynamics_factors : ∀ x, readout (dynamics x) = next (readout x)
  observe : Fin k → Fin k
  behaviour : X → Fin k
  behaviour_factors : ∀ x, behaviour x = observe (readout x)

namespace FaithfulReadout

variable {X : Type*} {k : ℕ}

/-- Horizon-`n` future determined by the finite readout. -/
def future (R : FaithfulReadout X k) (x : X) (n : ℕ) : Fin n → Fin k :=
  fun t => R.next^[t.val] (R.readout x)

/-- Distinguishable one-step behaviours number at most `k`. -/
theorem behaviours_card_le (R : FaithfulReadout X k) :
    Nat.card (Set.range R.behaviour) ≤ k := by
  classical
  have hsub : Set.range R.behaviour ⊆ Set.range R.observe := by
    rintro _ ⟨x, rfl⟩
    exact ⟨R.readout x, (R.behaviour_factors x).symm⟩
  have : Fintype (Set.range R.observe) := (Set.finite_range R.observe).fintype
  have : Fintype (Set.range R.behaviour) :=
    (Set.Finite.subset (Set.finite_range R.observe) hsub).fintype
  calc
    Nat.card (Set.range R.behaviour)
        = Fintype.card (Set.range R.behaviour) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Set.range R.observe) :=
        Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    _ ≤ Fintype.card (Fin k) := Fintype.card_range_le R.observe
    _ = k := by simp [Fintype.card_fin]

/-- Distinguishable horizon-`n` futures number at most `k`. -/
theorem futures_card_le (R : FaithfulReadout X k) (n : ℕ) :
    Nat.card (Set.range fun x => R.future x n) ≤ k := by
  classical
  let g : Fin k → Fin n → Fin k := fun s t => R.next^[t.val] s
  have hsub : Set.range (fun x => R.future x n) ⊆ Set.range g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨R.readout x, rfl⟩
  have : Fintype (Set.range g) := (Set.finite_range g).fintype
  have : Fintype (Set.range fun x => R.future x n) :=
    (Set.Finite.subset (Set.finite_range g) hsub).fintype
  calc
    Nat.card (Set.range fun x => R.future x n)
        = Fintype.card (Set.range fun x => R.future x n) := Nat.card_eq_fintype_card
    _ ≤ Fintype.card (Set.range g) :=
        Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
    _ ≤ Fintype.card (Fin k) := Fintype.card_range_le g
    _ = k := by simp [Fintype.card_fin]

end FaithfulReadout

/-- Strictly enforcing a `k`-state rule with override removed caps behaviours and
horizon-`n` futures below internal state cardinality `Nat.card X` whenever `k < Nat.card X`. -/
theorem strict_rule_without_override_bounds_complexity {X : Type*} {k : ℕ}
    (R : FaithfulReadout X k) (hdim : k < Nat.card X) (n : ℕ) :
    Nat.card (Set.range R.behaviour) ≤ k ∧
      Nat.card (Set.range R.behaviour) < Nat.card X ∧
      Nat.card (Set.range fun x => R.future x n) ≤ k ∧
      Nat.card (Set.range fun x => R.future x n) < Nat.card X :=
  ⟨R.behaviours_card_le, lt_of_le_of_lt R.behaviours_card_le hdim,
    R.futures_card_le n, lt_of_le_of_lt (R.futures_card_le n) hdim⟩

/-- Multilevel welfare on agency `a ∈ [0, B]` versus rule coordination `B - a` under
environmental condition `θ ∈ (0, 1)` and alignment sensitivity `k ≥ 0`. -/
def multilevelWelfare (B k θ a : ℝ) : ℝ :=
  a * (B - a) - k * (a - θ * B) ^ 2

/-- Unique interior welfare maximizer. -/
def goodOptimum (B k θ : ℝ) : ℝ :=
  B * (1 + 2 * k * θ) / (2 * (1 + k))

/-- Total rule without override (`a = 0`) drives multilevel welfare nonpositive (and strictly
negative whenever `k > 0`, `θ > 0`, `B > 0`). -/
theorem total_rule_collapses_welfare (B k θ : ℝ) :
    multilevelWelfare B k θ 0 = -(k * (θ * B) ^ 2) := by
  unfold multilevelWelfare; ring

/-- Mirror case: unconstrained single-axis agency (`a = B`) also drives multilevel welfare
nonpositive. -/
theorem unconstrained_agency_collapses_welfare (B k θ : ℝ) :
    multilevelWelfare B k θ B = -(k * ((1 - θ) * B) ^ 2) := by
  unfold multilevelWelfare; ring

/-- Every point of the positive-welfare good region is strictly interior (`0 < a < B`). -/
theorem good_region_strictly_interior {B k θ a : ℝ} (hB : 0 < B) (hk : 0 ≤ k)
    (hgood : 0 < multilevelWelfare B k θ a) :
    0 < a ∧ a < B := by
  have hprod : 0 < a * (B - a) := by
    unfold multilevelWelfare at hgood
    have hsq : 0 ≤ k * (a - θ * B) ^ 2 := mul_nonneg hk (sq_nonneg _)
    linarith
  constructor
  · by_contra hle
    push Not at hle
    have : a * (B - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by linarith)
    linarith
  · by_contra hge
    push Not at hge
    have : a * (B - a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith

/-- A fixed rule pinned at `a₀` leaves the good region once condition drift causes
`k * (a₀ - θ * B)^2 > a₀ * (B - a₀)`. -/
theorem fixed_rule_exits_good_region {B k θ a₀ : ℝ}
    (hmismatch : a₀ * (B - a₀) < k * (a₀ - θ * B) ^ 2) :
    multilevelWelfare B k θ a₀ < 0 := by
  unfold multilevelWelfare; linarith

/-! ## Readout dimension and the cost of banning noticing -/

/-- Between-group variance explained by a correlated group/category feature: `ρ² * σy²`. -/
def betweenVariance (σy ρ : ℝ) : ℝ :=
  ρ ^ 2 * σy ^ 2

/-- Within-group outcome spread squared: `(1 - ρ²) * σy²`. -/
def withinSpreadSq (σy ρ : ℝ) : ℝ :=
  (1 - ρ ^ 2) * σy ^ 2

/-- Best achievable MSE using at most `d` features when the correlated feature is observed. -/
def mseWithGroup (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  withinSpreadSq σy ρ * (((D - min (d - 1) D : ℕ) : ℝ) / (D : ℝ))

/-- Best achievable MSE using at most `d` features when the correlated feature is banned. -/
def mseNoGroup (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  betweenVariance σy ρ + withinSpreadSq σy ρ * (((D - min d D : ℕ) : ℝ) / (D : ℝ))

/-- Sharp MSE lower bound of an uncensored `d`-feature reader. -/
def readoutErrorFloor (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  if d = 0 then σy ^ 2 else min (mseWithGroup D d σy ρ) (mseNoGroup D d σy ρ)

/-- Exact accuracy penalty imposed by banning the correlated feature at readout dimension `d`. -/
def banNoticingPenalty (D d : ℕ) (σy ρ : ℝ) : ℝ :=
  mseNoGroup D d σy ρ - readoutErrorFloor D d σy ρ

theorem readoutErrorFloor_le_mseNoGroup {D d : ℕ} (hd : 1 ≤ d) (σy ρ : ℝ) :
    readoutErrorFloor D d σy ρ ≤ mseNoGroup D d σy ρ := by
  have hd0 : d ≠ 0 := by omega
  rw [readoutErrorFloor, ite_eq_right hd0]
  exact min_le_right _ _

theorem banNoticingPenalty_nonneg {D d : ℕ} (hd : 1 ≤ d) (σy ρ : ℝ) :
    0 ≤ banNoticingPenalty D d σy ρ := by
  unfold banNoticingPenalty
  linarith [readoutErrorFloor_le_mseNoGroup (D := D) hd σy ρ]

theorem mseNoGroup_sub_mseWithGroup_le_D {D d : ℕ} (hD : 0 < D) (hd1 : 1 ≤ d) (hdD : d ≤ D)
    (σy ρ : ℝ) :
    mseNoGroup D d σy ρ - mseWithGroup D d σy ρ =
      betweenVariance σy ρ - withinSpreadSq σy ρ / (D : ℝ) := by
  have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD)
  unfold mseNoGroup mseWithGroup
  have hm1 : min (d - 1) D = d - 1 := Nat.min_eq_left (by omega)
  have hm2 : min d D = d := Nat.min_eq_left hdD
  rw [hm1, hm2]
  have hsub : ((D - (d - 1) : ℕ) : ℝ) = ((D - d : ℕ) : ℝ) + 1 := by
    have : D - (d - 1) = (D - d) + 1 := by omega
    exact_mod_cast this
  rw [hsub]
  field_simp [hDne]
  ring

theorem mseNoGroup_sub_mseWithGroup_ge_succ {D d : ℕ} (hd : D + 1 ≤ d) (σy ρ : ℝ) :
    mseNoGroup D d σy ρ - mseWithGroup D d σy ρ = betweenVariance σy ρ := by
  unfold mseNoGroup mseWithGroup
  have hm1 : min (d - 1) D = D := Nat.min_eq_right (by omega)
  have hm2 : min d D = D := Nat.min_eq_right (by omega)
  rw [hm1, hm2, Nat.sub_self, Nat.cast_zero, zero_div, mul_zero, add_zero, sub_zero]

/-- **Banning noticing strictly increases MSE (fixed budget `1 ≤ d ≤ D`)** whenever the
banned feature carries strictly more variance than a single individual feature. -/
theorem ban_noticing_strict_fixed_budget {D d : ℕ} (hD : 0 < D) (hd1 : 1 ≤ d) (hdD : d ≤ D)
    {σy ρ : ℝ} (hσ : 0 < σy) (hstrong : 1 < ((D : ℝ) + 1) * ρ ^ 2) :
    0 < banNoticingPenalty D d σy ρ ∧
      banNoticingPenalty D d σy ρ =
        betweenVariance σy ρ - withinSpreadSq σy ρ / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hdiff := mseNoGroup_sub_mseWithGroup_le_D hD hd1 hdD σy ρ
  have hpos : 0 < betweenVariance σy ρ - withinSpreadSq σy ρ / (D : ℝ) := by
    unfold betweenVariance withinSpreadSq
    rw [sub_pos, div_lt_iff₀ hDpos]
    have hσ2 : 0 < σy ^ 2 := sq_pos_of_pos hσ
    nlinarith
  have hd0 : d ≠ 0 := by omega
  have hfl : readoutErrorFloor D d σy ρ = mseWithGroup D d σy ρ := by
    rw [readoutErrorFloor, ite_eq_right hd0]
    exact min_eq_left (by linarith)
  unfold banNoticingPenalty
  rw [hfl]
  exact ⟨by linarith, hdiff⟩

/-- **Banning noticing strictly increases MSE (full budget `D + 1 ≤ d`)** whenever
`ρ ≠ 0` and `σy > 0`. -/
theorem ban_noticing_strict_unconstrained {D d : ℕ} (hd : D + 1 ≤ d)
    {σy ρ : ℝ} (hσ : 0 < σy) (hρ : ρ ≠ 0) :
    0 < banNoticingPenalty D d σy ρ ∧
      banNoticingPenalty D d σy ρ = betweenVariance σy ρ := by
  have hdiff := mseNoGroup_sub_mseWithGroup_ge_succ hd σy ρ
  have hbv : 0 < betweenVariance σy ρ := mul_pos (sq_pos_of_ne_zero hρ) (sq_pos_of_pos hσ)
  have hd0 : d ≠ 0 := by omega
  have hfl : readoutErrorFloor D d σy ρ = mseWithGroup D d σy ρ := by
    rw [readoutErrorFloor, ite_eq_right hd0]
    exact min_eq_left (by linarith)
  unfold banNoticingPenalty
  rw [hfl]
  exact ⟨by linarith, hdiff⟩

/-- Increasing readout dimension `d` weakly lowers the uncensored error floor. -/
theorem readout_error_antitone_in_d {D d₁ d₂ : ℕ} (hD : 0 < D) {σy ρ : ℝ}
    (hρ : ρ ^ 2 ≤ 1) (hd : d₁ ≤ d₂) :
    readoutErrorFloor D d₂ σy ρ ≤ readoutErrorFloor D d₁ σy ρ := by
  have hws : 0 ≤ withinSpreadSq σy ρ := mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg σy)
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hwg_mono : mseWithGroup D d₂ σy ρ ≤ mseWithGroup D d₁ σy ρ := by
    unfold mseWithGroup
    have hmin : min (d₁ - 1) D ≤ min (d₂ - 1) D := min_le_min_right D (Nat.sub_le_sub_right hd 1)
    have hsub : D - min (d₂ - 1) D ≤ D - min (d₁ - 1) D := Nat.sub_le_sub_left hmin D
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hDpos.le) hws
  have hng_mono : mseNoGroup D d₂ σy ρ ≤ mseNoGroup D d₁ σy ρ := by
    unfold mseNoGroup
    have hmin : min d₁ D ≤ min d₂ D := min_le_min_right D hd
    have hsub : D - min d₂ D ≤ D - min d₁ D := Nat.sub_le_sub_left hmin D
    have hmul :
        withinSpreadSq σy ρ * (((D - min d₂ D : ℕ) : ℝ) / (D : ℝ)) ≤
          withinSpreadSq σy ρ * (((D - min d₁ D : ℕ) : ℝ) / (D : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hsub) hDpos.le) hws
    linarith
  by_cases h1 : d₁ = 0
  · subst h1
    by_cases h2 : d₂ = 0
    · subst h2; exact le_rfl
    · rw [readoutErrorFloor, ite_eq_right h2, readoutErrorFloor, ite_eq_left rfl]
      apply le_trans (min_le_left _ _)
      unfold mseWithGroup
      have hdiv : (((D - min (d₂ - 1) D : ℕ) : ℝ) / (D : ℝ)) ≤ 1 := by
        rw [div_le_one hDpos]
        exact Nat.cast_le.mpr (Nat.sub_le D _)
      have hbv : 0 ≤ betweenVariance σy ρ := mul_nonneg (sq_nonneg ρ) (sq_nonneg σy)
      have hle : withinSpreadSq σy ρ * (((D - min (d₂ - 1) D : ℕ) : ℝ) / (D : ℝ)) ≤
          withinSpreadSq σy ρ := by
        simpa using mul_le_mul_of_nonneg_left hdiv hws
      have hsplit : betweenVariance σy ρ + withinSpreadSq σy ρ = σy ^ 2 := by
        unfold betweenVariance withinSpreadSq; ring
      linarith
  · have h2 : d₂ ≠ 0 := by omega
    rw [readoutErrorFloor, ite_eq_right h2, readoutErrorFloor, ite_eq_right h1]
    exact min_le_min hwg_mono hng_mono

/-! ## Append-only audit log -/

/-- Chronological record of `(context, decision)` events. -/
abbrev EventLog (Ctx Act : Type*) := List (Ctx × Act)

/-- Append-only audit log that agents and users can append to but cannot edit or erase. -/
structure AppendOnlyLog (Ctx Act Log : Type*) where
  empty : Log
  append : Log → Ctx × Act → Log
  read : Log → EventLog Ctx Act
  read_empty : read empty = []
  read_append : ∀ l e, read (append l e) = read l ++ [e]

namespace AppendOnlyLog

variable {Ctx Act Log : Type*}

/-- Replay an entire event history into the append-only log. -/
def replay (L : AppendOnlyLog Ctx Act Log) (h : EventLog Ctx Act) : Log :=
  h.foldl L.append L.empty

private theorem read_foldl (L : AppendOnlyLog Ctx Act Log) :
    ∀ (h : EventLog Ctx Act) (l : Log), L.read (h.foldl L.append l) = L.read l ++ h
  | [], l => by simp
  | e :: rest, l => by
    simp only [List.foldl_cons, read_foldl L rest, L.read_append, List.append_assoc,
      List.singleton_append]

/-- Every recorded history is recovered verbatim from the append-only log. -/
theorem faithful (L : AppendOnlyLog Ctx Act Log) (h : EventLog Ctx Act) :
    L.read (L.replay h) = h := by
  unfold replay
  rw [read_foldl, L.read_empty, List.nil_append]

/-- Appending new events preserves every earlier recorded event as a prefix. -/
theorem prefix_preserved (L : AppendOnlyLog Ctx Act Log) (h₁ h₂ : EventLog Ctx Act) :
    L.read (L.replay (h₁ ++ h₂)) = L.read (L.replay h₁) ++ h₂ := by
  rw [faithful, faithful]

end AppendOnlyLog

/-! ## Costly signalling separation vs mandated pooling -/

/-- Net payoff from paying signal strictness `s` at marginal type cost `cType` for status
benefit `B`. -/
def signalPayoff (B cType s : ℝ) : ℝ :=
  B - cType * s

/-- **Voluntary costly signal separates** committed types (`cHigh`) from uncommitted types
(`cLow > cHigh`) iff strictness `s` lies in the separating window `(B / cLow, B / cHigh)`. -/
theorem voluntary_signal_separates_iff {B cHigh cLow s : ℝ}
    (hcH : 0 < cHigh) (hcL : 0 < cLow) :
    (0 < signalPayoff B cHigh s ∧ signalPayoff B cLow s < 0) ↔
      B / cLow < s ∧ s < B / cHigh := by
  unfold signalPayoff
  rw [div_lt_iff₀ hcL, lt_div_iff₀ hcH]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Mandating a uniform signal on all agents destroys separation:** if every agent is
forced to emit the same signal `s₀`, no observer can distinguish types from the signal. -/
theorem mandated_signal_destroys_separation {TypeTag Signal : Type*} (s₀ : Signal) :
    ∀ t₁ t₂ : TypeTag, (fun _ : TypeTag => s₀) t₁ = (fun _ : TypeTag => s₀) t₂ :=
  fun _ _ => rfl

end

end FortyTwo.Primitives
