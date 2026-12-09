/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.SocialStructure.GroupCompetition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Cultural group selection: conformity maintains between-group variance, migration erodes it

Individuals carry a binary cultural trait. In each group the trait's frequency is `p`.
Two forces act each generation (DEFINITION, our stylised model):

* **Conformist transmission** with bias `D`: `p ↦ p + D · p · (1 - p) · (2p - 1)`, so the more
  common variant is copied more than in proportion to its frequency.
* **Migration** at rate `m` (island model): `p ↦ (1 - m) · p + m · p̄`, where `p̄` is the
  population-wide frequency.

The conformist recursion is the standard one of the cultural-evolution literature
(R. Boyd and P. J. Richerson (1985), *Culture and the Evolutionary Process*, University of
Chicago Press [verify the exact form and page]); the argument that conformity sustains the
between-group differences on which cultural group selection acts is J. Henrich (2004),
*Cultural group selection, coevolutionary processes and large-scale cooperation*, Journal of
Economic Behavior & Organization **53**(1), 3–35, doi `10.1016/s0167-2681(03)00094-5`.
No theorem here is attributed to those sources.

Groups are large (deterministic frequencies); drift in finite groups, which itself creates
between-group variance, is not modelled. Groups are sets of individuals, never agents. This
module is the group level only.

**Scope.** Results 3–6 are proved for two equal-weight groups placed symmetrically about
population frequency `1/2`. Only the migration-alone results (item 2) hold for any number of
groups and any weights. Maintenance for more groups, unequal weights or `p̄ ≠ 1/2` is not
proved here.

## Main results

1. **The symmetric two-group reduction** (`symmetric_pair_step`): two equal-weight groups
   at frequencies `1/2 ± x` stay symmetric, with deviation `x ↦ f x`,
   `f x = (1 - m) · x · (1 + D/2 - 2D x²)` (`culturalStep`). Their between-group variance is
   `x²` (`twoGroup_between_variance`). The migrated pair still averages `1/2`
   (`symmetric_pair_mean`).
2. **Migration alone** (`migrate_mean`, `migrate_between_variance`,
   `migrate_variance_iterate`, `migrate_variance_tendsto_zero`): for any number of groups
   and any group weights, migration preserves the population frequency and multiplies the
   between-group variance by exactly `(1 - m)²`, so it decays geometrically to zero for
   `0 < m ≤ 1`.
3. **Maintenance condition** (`variance_maintained_iff`, `maintenance_iff_D_gt`): with
   `0 < D ≤ 1`, `0 ≤ m < 1` and a start `0 < x₀ ≤ 1/2`, the between-group variance stays
   bounded away from zero for ever if and only if `(1 - m)(1 + D/2) > 1`, i.e.
   `D · (1 - m) > 2m`. Otherwise it tends to zero (`variance_tendsto_zero_of_le`).
4. **Stationary value** (`stationary_variance_fixed`, `deviation_tendsto_star`): when the
   condition holds, `V* = ((1 - m)(1 + D/2) - 1) / (2D(1 - m))` is the unique positive
   stationary between-group variance, and every start in `(0, 1/2]` converges to it.
5. **Culture versus genes at the same migration rate** (`culture_beats_genes`): a trait
   copied without conformity loses its between-group variance geometrically,
   `V_t = (1 - m)^{2t} V₀ → 0`, while a conformist trait with `D(1 - m) > 2m` keeps
   `V_t ≥ min(x₀, x*)² > 0` for all `t`.
6. **Plugged into group competition** (`twoGroup_rises_iff`,
   `stationary_cooperation_rises_iff`, `unmaintained_cooperation_eventually_declines`): if
   the cultural trait is a costly cooperative behaviour and groups compete as in
   `GroupCompetition`, then in a selection phase with faithful reproduction, applied at the
   transmission-stationary composition `1/2 ± x*`, the trait's mean rises iff
   `c · D · (1 - m) < 2β · ((1 - m)(1 + D/2) - 1)`; when the maintenance condition fails,
   the selection phase eventually lowers it at every composition transmission produces.
   This is one selection step at a given composition. Selection breaks the symmetry
   (the cooperative group grows), and the coupled iteration of transmission and selection
   is not modelled, so "rises over many generations" is not proved.
-/

namespace Unification.Anthro.SocialStructure.CulturalGroups

noncomputable section

open Finset Filter Topology Unification.Anthro.Price

/-! ## Definitions -/

/-- Conformist transmission with bias `D`. DEFINITION. -/
def conform (D p : ℝ) : ℝ := p + D * p * (1 - p) * (2 * p - 1)

/-- Island-model migration at rate `m` towards population frequency `pbar`. DEFINITION. -/
def migrate (m pbar p : ℝ) : ℝ := (1 - m) * p + m * pbar

/-- Deviation map of the symmetric two-group system. DEFINITION (derived in
`symmetric_pair_step`). -/
def culturalStep (m D x : ℝ) : ℝ := (1 - m) * (x * (1 + D / 2 - 2 * D * x ^ 2))

/-- Orbit of the deviation map. DEFINITION. -/
def devOrbit (m D x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => culturalStep m D (devOrbit m D x₀ n)

@[simp] lemma devOrbit_zero (m D x₀ : ℝ) : devOrbit m D x₀ 0 = x₀ := rfl
@[simp] lemma devOrbit_succ (m D x₀ : ℝ) (n : ℕ) :
    devOrbit m D x₀ (n + 1) = culturalStep m D (devOrbit m D x₀ n) := rfl

/-- Positive stationary deviation `x* = √(((1 - m)(1 + D/2) - 1) / (2D(1 - m)))`.
DEFINITION. -/
def xStar (m D : ℝ) : ℝ := Real.sqrt (((1 - m) * (1 + D / 2) - 1) / (2 * D * (1 - m)))

/-! ## 1. Symmetric two-group reduction -/

/-- Two equal-weight groups at `1/2 ± x`: after conformity the population frequency is `1/2`,
and after migration the groups sit at `1/2 ± culturalStep m D x`. -/
theorem symmetric_pair_step (m D x : ℝ) :
    (conform D (1 / 2 + x) + conform D (1 / 2 - x)) / 2 = 1 / 2 ∧
      migrate m ((conform D (1 / 2 + x) + conform D (1 / 2 - x)) / 2) (conform D (1 / 2 + x))
        = 1 / 2 + culturalStep m D x ∧
      migrate m ((conform D (1 / 2 + x) + conform D (1 / 2 - x)) / 2) (conform D (1 / 2 - x))
        = 1 / 2 - culturalStep m D x := by
  unfold conform migrate culturalStep
  refine ⟨by ring, by ring, by ring⟩

/-- The migrated pair still averages `1/2`, so the symmetric system is invariant. -/
theorem symmetric_pair_mean (m D x : ℝ) :
    ((1 / 2 + culturalStep m D x) + (1 / 2 - culturalStep m D x)) / 2 = 1 / 2 := by ring

/-! ## 2. Migration alone, any number of groups -/

section Migration

variable {γ : Type*} {G : Finset γ} {Q : γ → ℝ}

/-- BRIDGE (island model). Migration preserves the population frequency. -/
theorem migrate_mean (hQ : ∑ g ∈ G, Q g = 1) (m : ℝ) (p : γ → ℝ) :
    wMean G Q (fun g => migrate m (wMean G Q p) (p g)) = wMean G Q p := by
  unfold migrate
  rw [wMean_add, wMean_const_mul, wMean_const hQ]
  ring

/-- BRIDGE (island model). Migration multiplies the between-group variance by exactly
`(1 - m)²`. -/
theorem migrate_between_variance (hQ : ∑ g ∈ G, Q g = 1) (m : ℝ) (p : γ → ℝ) :
    wVar G Q (fun g => migrate m (wMean G Q p) (p g)) = (1 - m) ^ 2 * wVar G Q p := by
  unfold wVar wCov
  rw [migrate_mean hQ, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  unfold migrate
  ring

/-- Migration iterated `t` times. DEFINITION. -/
def migrateIter (G : Finset γ) (Q : γ → ℝ) (m : ℝ) (p : γ → ℝ) : ℕ → γ → ℝ
  | 0 => p
  | n + 1 => fun g => migrate m (wMean G Q (migrateIter G Q m p n)) (migrateIter G Q m p n g)

/-- BRIDGE (island model). After `t` generations of migration alone the between-group variance is
`(1 - m)^{2t} · V₀`. -/
theorem migrate_variance_iterate (hQ : ∑ g ∈ G, Q g = 1) (m : ℝ) (p : γ → ℝ) (t : ℕ) :
    wVar G Q (migrateIter G Q m p t) = ((1 - m) ^ 2) ^ t * wVar G Q p := by
  induction t with
  | zero => simp [migrateIter]
  | succ t ih =>
    simp only [migrateIter]
    rw [migrate_between_variance hQ, ih, pow_succ]
    ring

/-- BRIDGE (island model). For `0 < m ≤ 1`, migration alone drives the between-group variance
to zero. -/
theorem migrate_variance_tendsto_zero (hQ : ∑ g ∈ G, Q g = 1) {m : ℝ} (hm0 : 0 < m)
    (hm1 : m ≤ 1) (p : γ → ℝ) :
    Tendsto (fun t => wVar G Q (migrateIter G Q m p t)) atTop (𝓝 0) := by
  simp_rw [migrate_variance_iterate hQ]
  have h : Tendsto (fun t : ℕ => ((1 - m) ^ 2) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith)
  simpa using h.mul_const (wVar G Q p)

end Migration

/-! ## 3. The deviation map -/

section Deviation

variable {m D : ℝ}

lemma culturalStep_eq (x : ℝ) :
    culturalStep m D x = (1 - m) * (1 + D / 2) * x - 2 * D * (1 - m) * x ^ 3 := by
  unfold culturalStep; ring

/-- `f` is monotone on `[0, 1/2]` when `0 ≤ D ≤ 1` and `m ≤ 1`. -/
lemma culturalStep_mono (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hm1 : m ≤ 1) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) : culturalStep m D x ≤ culturalStep m D y := by
  rw [culturalStep_eq, culturalStep_eq]
  have hsum : x ^ 2 + x * y + y ^ 2 ≤ 3 / 4 := by nlinarith
  have hfac : culturalStep m D y - culturalStep m D x =
      (1 - m) * (y - x) * ((1 + D / 2) - 2 * D * (x ^ 2 + x * y + y ^ 2)) := by
    rw [culturalStep_eq, culturalStep_eq]; ring
  have h1 : 0 ≤ (1 + D / 2) - 2 * D * (x ^ 2 + x * y + y ^ 2) := by nlinarith
  have h2 : 0 ≤ (1 - m) * (y - x) * ((1 + D / 2) - 2 * D * (x ^ 2 + x * y + y ^ 2)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) h1
  rw [culturalStep_eq, culturalStep_eq] at hfac
  linarith

/-- `f` maps `[0, 1/2]` into itself when `0 ≤ D ≤ 1` and `0 ≤ m ≤ 1`. -/
lemma culturalStep_mem (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : 0 ≤ culturalStep m D x ∧ culturalStep m D x ≤ 1 / 2 := by
  constructor
  · unfold culturalStep
    have : 0 ≤ 1 + D / 2 - 2 * D * x ^ 2 := by nlinarith
    exact mul_nonneg (by linarith) (mul_nonneg hx0 this)
  · have h := culturalStep_mono hD0 hD1 hm1 hx0 hx1 le_rfl
    have : culturalStep m D (1 / 2) = (1 - m) / 2 := by unfold culturalStep; ring
    linarith

lemma devOrbit_mem (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) {x₀ : ℝ}
    (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1 / 2) (t : ℕ) :
    0 ≤ devOrbit m D x₀ t ∧ devOrbit m D x₀ t ≤ 1 / 2 := by
  induction t with
  | zero => exact ⟨hx0, hx1⟩
  | succ t ih => exact culturalStep_mem hD0 hD1 hm0 hm1 ih.1 ih.2

/-- The orbit is monotone (in one direction or the other) on `[0, 1/2]`. -/
lemma devOrbit_monotone_or_antitone (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    {x₀ : ℝ} (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1 / 2) :
    Monotone (devOrbit m D x₀) ∨ Antitone (devOrbit m D x₀) := by
  have hmem := devOrbit_mem hD0 hD1 hm0 hm1 hx0 hx1
  rcases le_total x₀ (culturalStep m D x₀) with h | h
  · left
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => exact h
    | succ n ih =>
      exact culturalStep_mono hD0 hD1 hm1 (hmem n).1 ih (hmem (n + 1)).2
  · right
    refine antitone_nat_of_succ_le fun n => ?_
    induction n with
    | zero => exact h
    | succ n ih =>
      exact culturalStep_mono hD0 hD1 hm1 (hmem (n + 1)).1 ih (hmem n).2

/-- From any start in `[0, 1/2]`, the orbit converges, and its limit is a fixed point of `f`. -/
lemma devOrbit_tendsto_fixed (hD0 : 0 ≤ D) (hD1 : D ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    {x₀ : ℝ} (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1 / 2) :
    ∃ L, 0 ≤ L ∧ L ≤ 1 / 2 ∧ culturalStep m D L = L ∧
      Tendsto (devOrbit m D x₀) atTop (𝓝 L) := by
  have hmem := devOrbit_mem hD0 hD1 hm0 hm1 hx0 hx1
  have hbddA : BddAbove (Set.range (devOrbit m D x₀)) :=
    ⟨1 / 2, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩
  have hbddB : BddBelow (Set.range (devOrbit m D x₀)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (devOrbit m D x₀) atTop (𝓝 L) := by
    rcases devOrbit_monotone_or_antitone hD0 hD1 hm0 hm1 hx0 hx1 with h | h
    · exact ⟨_, tendsto_atTop_ciSup h hbddA⟩
    · exact ⟨_, tendsto_atTop_ciInf h hbddB⟩
  have hcont : Continuous (culturalStep m D) := by unfold culturalStep; fun_prop
  have hsucc : Tendsto (fun n => devOrbit m D x₀ (n + 1)) atTop (𝓝 L) :=
    hL.comp (tendsto_add_atTop_nat 1)
  have hcomp : Tendsto (fun n => culturalStep m D (devOrbit m D x₀ n)) atTop
      (𝓝 (culturalStep m D L)) := (hcont.tendsto L).comp hL
  refine ⟨L, ge_of_tendsto hL (Eventually.of_forall fun n => (hmem n).1),
    le_of_tendsto hL (Eventually.of_forall fun n => (hmem n).2),
    tendsto_nhds_unique hcomp hsucc, hL⟩

/-- Fixed points of `f`: `x = 0` or `(1 - m)(1 + D/2) - 1 = 2D(1 - m) x²`. -/
lemma culturalStep_fixed_iff (x : ℝ) :
    culturalStep m D x = x ↔ x = 0 ∨ (1 - m) * (1 + D / 2) - 1 = 2 * D * (1 - m) * x ^ 2 := by
  rw [culturalStep_eq]
  constructor
  · intro h
    have : x * (((1 - m) * (1 + D / 2) - 1) - 2 * D * (1 - m) * x ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rintro (h | h)
    · rw [h]; ring
    · linear_combination x * h

/-- **Stationary variance.** If `(1 - m)(1 + D/2) > 1` (with `D > 0`, `m < 1`), then `x*` is a
fixed point of `f`, and the stationary between-group variance is
`x*² = ((1 - m)(1 + D/2) - 1) / (2D(1 - m))`, which lies in `(0, 1/4]` for `m ≥ 0`. -/
theorem stationary_variance_fixed (hD : 0 < D) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hcond : 1 < (1 - m) * (1 + D / 2)) :
    culturalStep m D (xStar m D) = xStar m D ∧
      xStar m D ^ 2 = ((1 - m) * (1 + D / 2) - 1) / (2 * D * (1 - m)) ∧
      0 < xStar m D ∧ xStar m D ≤ 1 / 2 := by
  have hb : 0 < 2 * D * (1 - m) := by have : 0 < 1 - m := by linarith
                                      positivity
  have harg : 0 < ((1 - m) * (1 + D / 2) - 1) / (2 * D * (1 - m)) := div_pos (by linarith) hb
  have hsq : xStar m D ^ 2 = ((1 - m) * (1 + D / 2) - 1) / (2 * D * (1 - m)) :=
    Real.sq_sqrt harg.le
  have hpos : 0 < xStar m D := Real.sqrt_pos.mpr harg
  refine ⟨(culturalStep_fixed_iff _).mpr (Or.inr ?_), hsq, hpos, ?_⟩
  · rw [hsq]; field_simp
  · have hle : xStar m D ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [hsq, div_le_iff₀ hb]; nlinarith
    nlinarith

end Deviation

/-! ## 4. Maintenance of between-group variance -/

section Maintenance

variable {m D : ℝ}

/-- When `(1 - m)(1 + D/2) > 1`, every orbit from `0 < x₀ ≤ 1/2` stays at or above
`min x₀ x*`. -/
theorem devOrbit_ge_min (hD : 0 < D) (hD1 : D ≤ 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hcond : 1 < (1 - m) * (1 + D / 2)) {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ ≤ 1 / 2) (t : ℕ) :
    min x₀ (xStar m D) ≤ devOrbit m D x₀ t := by
  obtain ⟨-, hsq, hpos, -⟩ := stationary_variance_fixed hD hm0 hm1 hcond
  set e := min x₀ (xStar m D) with he
  have he0 : 0 ≤ e := le_min hx0.le hpos.le
  have hex : e ≤ xStar m D := min_le_right _ _
  have hB : 0 < 2 * D * (1 - m) := by
    have : 0 < 1 - m := by linarith
    positivity
  have hfe : e ≤ culturalStep m D e := by
    have he2 : e ^ 2 ≤ xStar m D ^ 2 := pow_le_pow_left₀ he0 hex 2
    rw [hsq, le_div_iff₀ hB] at he2
    rw [culturalStep_eq]
    nlinarith [mul_nonneg he0 (sub_nonneg.mpr he2)]
  have hmem := devOrbit_mem hD.le hD1 hm0 hm1.le hx0.le hx1
  induction t with
  | zero => exact min_le_left _ _
  | succ t ih =>
    exact le_trans hfe (culturalStep_mono hD.le hD1 hm1.le he0 ih (hmem t).2)

/-- When `(1 - m)(1 + D/2) ≤ 1`, the between-group variance tends to zero. -/
theorem variance_tendsto_zero_of_le (hD : 0 < D) (hD1 : D ≤ 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hcond : (1 - m) * (1 + D / 2) ≤ 1) {x₀ : ℝ} (hx0 : 0 ≤ x₀) (hx1 : x₀ ≤ 1 / 2) :
    Tendsto (fun t => devOrbit m D x₀ t ^ 2) atTop (𝓝 0) := by
  obtain ⟨L, hL0, -, hfix, hL⟩ := devOrbit_tendsto_fixed hD.le hD1 hm0 hm1.le hx0 hx1
  have hLz : L = 0 := by
    rcases (culturalStep_fixed_iff L).mp hfix with h | h
    · exact h
    · have hB : 0 < 2 * D * (1 - m) := by
        have : 0 < 1 - m := by linarith
        positivity
      have h2 : L ^ 2 ≤ 0 := by nlinarith [sq_nonneg L]
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h2 (sq_nonneg L))
  have := hL.pow 2
  rwa [hLz, zero_pow two_ne_zero] at this

/-- **Maintenance condition.** For `0 < D ≤ 1`, `0 ≤ m < 1` and `0 < x₀ ≤ 1/2`, the
between-group variance `x_t²` stays above some `ε > 0` for ever iff
`(1 - m)(1 + D/2) > 1`. -/
theorem variance_maintained_iff (hD : 0 < D) (hD1 : D ≤ 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ ≤ 1 / 2) :
    (∃ ε > 0, ∀ t, ε ≤ devOrbit m D x₀ t ^ 2) ↔ 1 < (1 - m) * (1 + D / 2) := by
  constructor
  · rintro ⟨ε, hε, hbound⟩
    by_contra hle
    push Not at hle
    have hlim := variance_tendsto_zero_of_le hD hD1 hm0 hm1 hle hx0.le hx1
    obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    linarith [hbound t]
  · intro hcond
    obtain ⟨-, -, hpos, -⟩ := stationary_variance_fixed hD hm0 hm1 hcond
    have hmin : 0 < min x₀ (xStar m D) := lt_min hx0 hpos
    refine ⟨min x₀ (xStar m D) ^ 2, by positivity, fun t => ?_⟩
    exact pow_le_pow_left₀ hmin.le (devOrbit_ge_min hD hD1 hm0 hm1 hcond hx0 hx1 t) 2

/-- The maintenance condition in the form `D · (1 - m) > 2m`. -/
theorem maintenance_iff_D_gt : 1 < (1 - m) * (1 + D / 2) ↔ 2 * m < D * (1 - m) := by
  constructor <;> intro h <;> nlinarith

/-- **Convergence to the stationary variance.** Under the maintenance condition every
start `0 < x₀ ≤ 1/2` converges to `x*`; its variance converges to `x*²`. -/
theorem deviation_tendsto_star (hD : 0 < D) (hD1 : D ≤ 1) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hcond : 1 < (1 - m) * (1 + D / 2)) {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ ≤ 1 / 2) :
    Tendsto (devOrbit m D x₀) atTop (𝓝 (xStar m D)) := by
  obtain ⟨-, hsq, hpos, -⟩ := stationary_variance_fixed hD hm0 hm1 hcond
  obtain ⟨L, hL0, -, hfix, hL⟩ := devOrbit_tendsto_fixed hD.le hD1 hm0 hm1.le hx0.le hx1
  have hLpos : 0 < L := lt_of_lt_of_le (lt_min hx0 hpos)
    (ge_of_tendsto hL (Eventually.of_forall (devOrbit_ge_min hD hD1 hm0 hm1 hcond hx0 hx1)))
  have hB : 0 < 2 * D * (1 - m) := by
    have : 0 < 1 - m := by linarith
    positivity
  rcases (culturalStep_fixed_iff L).mp hfix with h | h
  · exact absurd h hLpos.ne'
  · have hL2 : L ^ 2 = xStar m D ^ 2 := by
      rw [hsq, eq_div_iff hB.ne']; linarith
    have : L = xStar m D := (pow_left_inj₀ hLpos.le hpos.le two_ne_zero).mp hL2
    rwa [← this]

end Maintenance

/-! ## 5. Culture versus genes at the same migration rate -/

/-- Without conformity (`D = 0`) the deviation shrinks by `1 - m` each generation. -/
lemma devOrbit_no_conformity (m x₀ : ℝ) (t : ℕ) : devOrbit m 0 x₀ t = (1 - m) ^ t * x₀ := by
  induction t with
  | zero => simp
  | succ t ih => simp only [devOrbit_succ, ih, culturalStep, pow_succ]; ring

/-- **Culture beats genes for group selection.** At the same migration rate `0 < m < 1`, from
the same start `0 < x₀ ≤ 1/2`: a trait copied without conformity has between-group variance
`(1 - m)^{2t} x₀² → 0`, while a conformist trait with `0 < D ≤ 1` and `D(1 - m) > 2m` keeps its
between-group variance at least `min(x₀, x*)² > 0` for all `t`. -/
theorem culture_beats_genes {m D x₀ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hD : 0 < D) (hD1 : D ≤ 1)
    (hDm : 2 * m < D * (1 - m)) (hx0 : 0 < x₀) (hx1 : x₀ ≤ 1 / 2) :
    (∀ t, devOrbit m 0 x₀ t ^ 2 = ((1 - m) ^ 2) ^ t * x₀ ^ 2) ∧
      Tendsto (fun t => devOrbit m 0 x₀ t ^ 2) atTop (𝓝 0) ∧
      0 < min x₀ (xStar m D) ^ 2 ∧
      ∀ t, min x₀ (xStar m D) ^ 2 ≤ devOrbit m D x₀ t ^ 2 := by
  have hcond := maintenance_iff_D_gt.mpr hDm
  have hgen : ∀ t, devOrbit m 0 x₀ t ^ 2 = ((1 - m) ^ 2) ^ t * x₀ ^ 2 := by
    intro t; rw [devOrbit_no_conformity, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  obtain ⟨-, -, hpos, -⟩ := stationary_variance_fixed hD hm0.le hm1 hcond
  have hmin : 0 < min x₀ (xStar m D) := lt_min hx0 hpos
  refine ⟨hgen, ?_, by positivity, fun t =>
    pow_le_pow_left₀ hmin.le (devOrbit_ge_min hD hD1 hm0.le hm1 hcond hx0 hx1 t) 2⟩
  simp_rw [hgen]
  have h : Tendsto (fun t : ℕ => ((1 - m) ^ 2) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by nlinarith)
  simpa using h.mul_const (x₀ ^ 2)

/-! ## 6. Plugging the maintained variance into group competition -/

section Selection

/-- Population shares in the symmetric two-group system: group `0` has the cooperative
variant (`true`) at frequency `1/2 + x`, group `1` at `1/2 - x`; the groups have equal
weight. DEFINITION. -/
def twoGroupShare (x : ℝ) : Fin 2 × Bool → ℝ := fun ib =>
  if ib.1 = 0 then (if ib.2 then (1 / 2 + x) / 2 else (1 / 2 - x) / 2)
  else (if ib.2 then (1 / 2 - x) / 2 else (1 / 2 + x) / 2)

/-- The cooperative trait: `1` for the cooperative variant, `0` otherwise. DEFINITION. -/
def coopTrait : Fin 2 × Bool → ℝ := fun ib => if ib.2 then 1 else 0

lemma twoGroupShare_sum (x : ℝ) : ∑ i : Fin 2 × Bool, twoGroupShare x i = 1 := by
  simp [twoGroupShare, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

lemma twoGroupShare_nonneg {x : ℝ} (hx : |x| ≤ 1 / 2) (i : Fin 2 × Bool) :
    0 ≤ twoGroupShare x i := by
  have := abs_le.mp hx
  unfold twoGroupShare
  split_ifs <;> linarith

lemma twoGroup_groupWeight (x : ℝ) (g : Fin 2) :
    groupWeight Finset.univ (twoGroupShare x) Prod.fst g = 1 / 2 := by
  fin_cases g <;>
    simp [groupWeight, groupFiber, twoGroupShare, Finset.sum_filter, Fintype.sum_prod_type] <;>
      ring

lemma twoGroup_groupMean (x : ℝ) (g : Fin 2) :
    groupMean Finset.univ (twoGroupShare x) Prod.fst coopTrait g =
      if g = 0 then 1 / 2 + x else 1 / 2 - x := by
  unfold groupMean wMean condWeight
  rw [twoGroup_groupWeight]
  fin_cases g <;>
    simp [groupFiber, twoGroupShare, coopTrait, Finset.sum_filter, Fintype.sum_prod_type]

/-- The two-group system's total variance of the cooperative trait is `1/4`. -/
theorem twoGroup_total_variance (x : ℝ) :
    wVar Finset.univ (twoGroupShare x) coopTrait = 1 / 4 := by
  simp [wVar, wCov, wMean, twoGroupShare, coopTrait, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- **Between-group variance of the two-group system is `x²`.** -/
theorem twoGroup_between_variance (x : ℝ) :
    wVar Finset.univ (groupWeight Finset.univ (twoGroupShare x) Prod.fst)
      (groupMean Finset.univ (twoGroupShare x) Prod.fst coopTrait) = x ^ 2 := by
  unfold wVar wCov wMean
  simp only [twoGroup_groupWeight, twoGroup_groupMean, Fin.sum_univ_two]
  simp
  ring

/-- **Selection in the two-group system.** With zero-sum group competition of strength `β`,
cost `c` and positive mean fitness (`c/2 < w₀`), the cooperative trait is favoured iff
`c / 4 < β · x²`, i.e. iff the cost times total variance is below competition strength times
between-group variance. -/
theorem twoGroup_rises_iff {x : ℝ} (hx : |x| ≤ 1 / 2) {w₀ β c : ℝ} (hw : c / 2 < w₀) :
    0 < traitChange Finset.univ (twoGroupShare x)
        (competitionFitness Finset.univ (twoGroupShare x) Prod.fst coopTrait w₀ β c)
        coopTrait coopTrait ↔
      c / 4 < β * x ^ 2 := by
  have hq := twoGroupShare_sum x
  have hq0 : ∀ i ∈ (Finset.univ : Finset (Fin 2 × Bool)), 0 ≤ twoGroupShare x i :=
    fun i _ => twoGroupShare_nonneg hx i
  have hmean : wMean Finset.univ (twoGroupShare x) coopTrait = 1 / 2 := by
    simp [wMean, twoGroupShare, coopTrait, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  have hwpos : 0 < wMean Finset.univ (twoGroupShare x)
      (competitionFitness Finset.univ (twoGroupShare x) Prod.fst coopTrait w₀ β c) := by
    rw [competition_mean_fitness (G := Finset.univ) (fun _ _ => Finset.mem_univ _) hq hq0,
      hmean]
    linarith
  rw [cooperation_rises_iff (G := Finset.univ) (fun _ _ => Finset.mem_univ _) hq hq0 _ w₀ β c
    hwpos, twoGroup_total_variance, twoGroup_between_variance]
  constructor <;> intro h <;> linarith

/-- **Main result: selection at the culturally maintained composition.** With `0 < D`,
`0 ≤ m < 1` and `(1 - m)(1 + D/2) > 1`, a selection phase with faithful reproduction under
zero-sum group competition, applied at the transmission-stationary composition `1/2 ± x*`,
raises the mean of the costly cooperative trait iff
`c · D · (1 - m) < 2β · ((1 - m)(1 + D/2) - 1)`. One step; the coupled dynamics are not
modelled. -/
theorem stationary_cooperation_rises_iff {m D : ℝ} (hD : 0 < D) (hm0 : 0 ≤ m) (hm1 : m < 1)
    (hcond : 1 < (1 - m) * (1 + D / 2)) {w₀ β c : ℝ} (hw : c / 2 < w₀) :
    0 < traitChange Finset.univ (twoGroupShare (xStar m D))
        (competitionFitness Finset.univ (twoGroupShare (xStar m D)) Prod.fst coopTrait w₀ β c)
        coopTrait coopTrait ↔
      c * D * (1 - m) < 2 * β * ((1 - m) * (1 + D / 2) - 1) := by
  obtain ⟨-, hsq, hpos, hle⟩ := stationary_variance_fixed hD hm0 hm1 hcond
  have hx : |xStar m D| ≤ 1 / 2 := by rw [abs_of_pos hpos]; exact hle
  rw [twoGroup_rises_iff hx hw, hsq]
  have hB : 0 < 2 * D * (1 - m) := by
    have : 0 < 1 - m := by linarith
    positivity
  rw [mul_div_assoc', lt_div_iff₀ hB]
  constructor <;> intro h <;> nlinarith

/-- **Without maintenance, selection eventually acts against cooperation.** If
`(1 - m)(1 + D/2) ≤ 1` and `c > 0`, then from any start `0 ≤ x₀ ≤ 1/2`, from some generation
on the cooperative trait is selected against at every composition the transmission dynamics
produce. -/
theorem unmaintained_cooperation_eventually_declines {m D : ℝ} (hD : 0 < D) (hD1 : D ≤ 1)
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hcond : (1 - m) * (1 + D / 2) ≤ 1) {x₀ : ℝ} (hx0 : 0 ≤ x₀)
    (hx1 : x₀ ≤ 1 / 2) {w₀ β c : ℝ} (hc : 0 < c) (hw : c / 2 < w₀) :
    ∃ T, ∀ t ≥ T, traitChange Finset.univ (twoGroupShare (devOrbit m D x₀ t))
        (competitionFitness Finset.univ (twoGroupShare (devOrbit m D x₀ t)) Prod.fst coopTrait
          w₀ β c) coopTrait coopTrait < 0 := by
  have hlim := (variance_tendsto_zero_of_le hD hD1 hm0 hm1 hcond hx0 hx1).const_mul β
  rw [mul_zero] at hlim
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < c / 4)))
  refine ⟨T, fun t ht => ?_⟩
  set x := devOrbit m D x₀ t
  have hmem := devOrbit_mem hD.le hD1 hm0 hm1.le hx0 hx1 t
  have hx : |x| ≤ 1 / 2 := by rw [abs_of_nonneg hmem.1]; exact hmem.2
  have hq := twoGroupShare_sum x
  have hq0 : ∀ i ∈ (Finset.univ : Finset (Fin 2 × Bool)), 0 ≤ twoGroupShare x i :=
    fun i _ => twoGroupShare_nonneg hx i
  have hmean : wMean Finset.univ (twoGroupShare x) coopTrait = 1 / 2 := by
    simp [wMean, twoGroupShare, coopTrait, Fintype.sum_prod_type, Fin.sum_univ_two]; ring
  have hwbar : wMean Finset.univ (twoGroupShare x)
      (competitionFitness Finset.univ (twoGroupShare x) Prod.fst coopTrait w₀ β c) =
        w₀ - c / 2 := by
    rw [competition_mean_fitness (G := Finset.univ) (fun _ _ => Finset.mem_univ _) hq hq0,
      hmean]; ring
  have hprice := competition_price (G := Finset.univ) (fun _ _ => Finset.mem_univ _) hq hq0
    coopTrait w₀ β c (by rw [hwbar]; linarith)
  rw [twoGroup_total_variance, twoGroup_between_variance, hwbar] at hprice
  have hneg : (w₀ - c / 2) * traitChange Finset.univ (twoGroupShare x)
      (competitionFitness Finset.univ (twoGroupShare x) Prod.fst coopTrait w₀ β c)
      coopTrait coopTrait < 0 := by
    rw [hprice]; have := hT t ht; linarith
  exact neg_of_mul_neg_right hneg (by linarith)

end Selection

end

end Unification.Anthro.SocialStructure.CulturalGroups

open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
