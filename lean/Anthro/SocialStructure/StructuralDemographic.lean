/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

/-!
# A discrete structural-demographic model: population, elite numbers, state fiscal ledger

Structural-demographic theory relates long swings in agrarian states to population pressure,
elite numbers and state finances:

* J. A. Goldstone (1991), *Revolution and Rebellion in the Early Modern World*, University of
  California Press (reissued by Routledge 2016, doi `10.4324/9781315408620`).
* P. Turchin and S. A. Nefedov (2009), *Secular Cycles*, Princeton University Press,
  doi `10.1515/9781400830688`.
* P. Turchin (2003; 2018 edition doi `10.23943/princeton/9780691180779.001.0001`),
  *Historical Dynamics: Why States Rise and Fall*, Princeton University Press.

The map below is **our own stylised three-variable model in the style of** that literature
(DEFINITION). It is not attributed to any equation in those books. Its variables are counts
and a ledger: `pop` is the number of commoners, `elite` the number of elite individuals, and
`fisc` the state's fiscal reserve, a ledger balance kept by the individuals who run the state.
The state is not an agent here.

* `pop' = pop + r · pop · (1 - pop / K)` (discrete logistic growth to carrying capacity `K`);
* `elite' = (1 - δ) · elite + μ · pop` (elite attrition `δ`, recruitment into the elite in
  proportion to the commoner population, rate `μ`);
* `fisc' = fisc + τ · pop - σ · elite` (revenue `τ` per commoner, stipend `σ` per elite).

## Main results

1. **Fixed points** (`step_eq_self_iff`, `interior_fixed_point_iff`): a state is a fixed point
   exactly when `pop = elite = 0` (any `fisc`) or it sits at carrying capacity with
   `elite = μK/δ` **and** `τ · δ = σ · μ` (any `fisc`). A fixed point with a positive
   population exists if and only if `τ · δ = σ · μ`.
2. **Population** (`pop_le_step_of_le`, `pop_orbit_mono`, `pop_orbit_tendsto`): for
   `0 < r ≤ 1` and `0 < pop₀ ≤ K` the population rises monotonically to `K`.
3. **At carrying capacity** (`pop_orbit_const`, `elite_orbit_closed_form`): the population
   stays at `K` and elite numbers follow `E* + (1 - δ)^t (E₀ - E*)`, `E* = μK/δ`.
4. **Elite overproduction threshold** (`elite_overproduction_iff`): starting at or below
   `E*`, the elite-to-commoner ratio `elite / pop` ever exceeds `θ` if and only if `θ < μ/δ`, and
   once it does it stays above.
5. **Fiscal crisis** (`fiscal_crisis_iff`): from a non-negative reserve and elites at or
   below `E*`, the reserve eventually goes negative if and only if `τ · δ < σ · μ`: the
   equilibrium elite stipend bill exceeds what the population at capacity yields in revenue.
6. **No cycle from these equations alone, for `0 < r ≤ 1`** (`periodic_at_capacity_is_fixed`,
   `periodic_below_capacity_is_fixed`): with `0 < r ≤ 1`, `0 < δ < 1` and
   `0 < pop₀ ≤ K`, every periodic orbit is a fixed point. In that regime a secular cycle
   would need a feedback from the fiscal ledger (or from elite numbers) back onto population
   and elites, which this model does not contain. Larger growth rates (`r > 1`, where the
   discrete logistic step can itself oscillate) are not covered. That cycles arise from such
   a feedback is THESIS here.
7. **From any start below capacity** (`tendsto_affine_recursion`, `elite_orbit_tendsto`,
   `fiscal_crisis_of_imbalance`, `elite_overproduction_eventually`): with `0 < r ≤ 1`,
   `0 < δ < 1` and `0 < pop₀ ≤ K`, elite numbers converge to `E*`; `τ · δ < σ · μ` forces a
   fiscal crisis whatever the initial reserve and elite numbers; and `θ < μ/δ` forces the
   ratio `elite / pop` above `θ` from some time on. Only these sufficient directions hold in
   general: below capacity that ratio can exceed `μ/δ`
   (`share_above_ratio_below_capacity`), and the reserve can fall even when `τ · δ ≥ σ · μ`
   (`deficit_despite_balance_example`, ILLUSTRATION).
-/

namespace Unification.Anthro.SocialStructure.StructuralDemographic

noncomputable section

open Filter Topology

/-- Parameters of the stylised model. DEFINITION. -/
structure Params where
  /-- Commoner growth rate. -/
  r : ℝ
  /-- Carrying capacity of commoners. -/
  K : ℝ
  /-- Rate of recruitment into the elite, per commoner per step. -/
  μ : ℝ
  /-- Elite attrition per step. -/
  δ : ℝ
  /-- Revenue per commoner per step. -/
  τ : ℝ
  /-- Stipend per elite individual per step. -/
  σ : ℝ

/-- Model state: commoners, elite individuals, fiscal reserve. DEFINITION. -/
@[ext]
structure State where
  pop : ℝ
  elite : ℝ
  fisc : ℝ

/-- One step of the model. DEFINITION. -/
def step (p : Params) (x : State) : State where
  pop := x.pop + p.r * x.pop * (1 - x.pop / p.K)
  elite := (1 - p.δ) * x.elite + p.μ * x.pop
  fisc := x.fisc + p.τ * x.pop - p.σ * x.elite

/-- The orbit from an initial state. DEFINITION. -/
def orbit (p : Params) (x₀ : State) : ℕ → State
  | 0 => x₀
  | n + 1 => step p (orbit p x₀ n)

@[simp] lemma orbit_zero (p : Params) (x₀ : State) : orbit p x₀ 0 = x₀ := rfl

@[simp] lemma orbit_succ (p : Params) (x₀ : State) (n : ℕ) :
    orbit p x₀ (n + 1) = step p (orbit p x₀ n) := rfl

/-- Equilibrium elite number at carrying capacity, `E* = μK/δ`. DEFINITION. -/
def eliteStar (p : Params) : ℝ := p.μ * p.K / p.δ

section FixedPoints

/-- Fixed points of the map: `pop = elite = 0` with any reserve, or carrying capacity with
`elite = μK/δ` and the fiscal balance condition `τ · δ = σ · μ`, again with any reserve. -/
theorem step_eq_self_iff (p : Params) (hr : p.r ≠ 0) (hK : p.K ≠ 0) (hδ : p.δ ≠ 0)
    (x : State) :
    step p x = x ↔
      (x.pop = 0 ∧ x.elite = 0) ∨
        (x.pop = p.K ∧ x.elite = eliteStar p ∧ p.τ * p.δ = p.σ * p.μ) := by
  constructor
  · intro h
    have h1 : p.r * x.pop * (1 - x.pop / p.K) = 0 := by
      have := congrArg State.pop h; simp only [step] at this; linarith
    have h2 : p.δ * x.elite = p.μ * x.pop := by
      have := congrArg State.elite h; simp only [step] at this; linarith
    have h3 : p.τ * x.pop = p.σ * x.elite := by
      have := congrArg State.fisc h; simp only [step] at this; linarith
    rcases mul_eq_zero.mp h1 with h1 | h1
    · rcases mul_eq_zero.mp h1 with h1 | h1
      · exact absurd h1 hr
      · left
        refine ⟨h1, ?_⟩
        rw [h1, mul_zero] at h2
        exact (mul_eq_zero.mp h2).resolve_left hδ
    · right
      have hpK : x.pop = p.K := by
        have : x.pop / p.K = 1 := by linarith
        rwa [div_eq_one_iff_eq hK] at this
      have hE : x.elite = eliteStar p := by
        unfold eliteStar; rw [eq_div_iff hδ, ← hpK]; linarith
      refine ⟨hpK, hE, ?_⟩
      rw [hpK, hE, eliteStar] at h3
      have h4 : p.τ * p.K * p.δ = p.σ * p.μ * p.K := by
        rw [h3]; field_simp
      apply mul_right_cancel₀ hK
      linarith
  · rintro (⟨h0, hE⟩ | ⟨hK', hE, hb⟩)
    · ext <;> simp [step, h0, hE]
    · ext
      · simp [step, hK', div_self hK]
      · simp only [step, hK', hE, eliteStar]; field_simp; ring
      · simp only [step, hK', hE, eliteStar]
        have : p.τ * p.K - p.σ * (p.μ * p.K / p.δ) = 0 := by
          field_simp; linear_combination p.K * hb
        linarith

/-- A fixed point with a positive population exists if and only if `τ · δ = σ · μ`. -/
theorem interior_fixed_point_iff (p : Params) (hr : p.r ≠ 0) (hK : 0 < p.K) (hδ : p.δ ≠ 0) :
    (∃ x : State, step p x = x ∧ 0 < x.pop) ↔ p.τ * p.δ = p.σ * p.μ := by
  constructor
  · rintro ⟨x, hx, hpos⟩
    rcases (step_eq_self_iff p hr hK.ne' hδ x).mp hx with ⟨h0, -⟩ | ⟨-, -, hb⟩
    · linarith
    · exact hb
  · intro hb
    refine ⟨⟨p.K, eliteStar p, 0⟩, ?_, hK⟩
    exact (step_eq_self_iff p hr hK.ne' hδ _).mpr (Or.inr ⟨rfl, rfl, hb⟩)

end FixedPoints

section Population

/-- One logistic step from `0 ≤ P ≤ K` with `0 ≤ r ≤ 1` stays in `[P, K]`. -/
theorem pop_le_step_of_le {r K P : ℝ} (hK : 0 < K) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hP0 : 0 ≤ P) (hPK : P ≤ K) :
    P ≤ P + r * P * (1 - P / K) ∧ P + r * P * (1 - P / K) ≤ K := by
  have hq : 0 ≤ 1 - P / K := by rw [sub_nonneg, div_le_one hK]; exact hPK
  refine ⟨le_add_of_nonneg_right (mul_nonneg (mul_nonneg hr0 hP0) hq), ?_⟩
  have key : K - (P + r * P * (1 - P / K)) = (K - P) * (1 - r * P / K) := by
    field_simp; ring
  have h2 : 0 ≤ 1 - r * P / K := by
    rw [sub_nonneg, div_le_one hK]; nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hPK) h2]

/-- With `0 ≤ r ≤ 1` and `0 ≤ pop₀ ≤ K`, the population is monotone and bounded by `K`. -/
theorem pop_orbit_mono (p : Params) (hK : 0 < p.K) (hr0 : 0 ≤ p.r) (hr1 : p.r ≤ 1)
    (x₀ : State) (h0 : 0 ≤ x₀.pop) (hK0 : x₀.pop ≤ p.K) :
    Monotone (fun n => (orbit p x₀ n).pop) ∧ ∀ n, (orbit p x₀ n).pop ≤ p.K := by
  have hbound : ∀ n, 0 ≤ (orbit p x₀ n).pop ∧ (orbit p x₀ n).pop ≤ p.K := by
    intro n
    induction n with
    | zero => exact ⟨h0, hK0⟩
    | succ n ih =>
      have := pop_le_step_of_le hK hr0 hr1 ih.1 ih.2
      exact ⟨le_trans ih.1 this.1, this.2⟩
  refine ⟨monotone_nat_of_le_succ fun n => ?_, fun n => (hbound n).2⟩
  exact (pop_le_step_of_le hK hr0 hr1 (hbound n).1 (hbound n).2).1

/-- With `0 < r ≤ 1` and `0 < pop₀ ≤ K`, the population converges to `K`. -/
theorem pop_orbit_tendsto (p : Params) (hK : 0 < p.K) (hr0 : 0 < p.r) (hr1 : p.r ≤ 1)
    (x₀ : State) (h0 : 0 < x₀.pop) (hK0 : x₀.pop ≤ p.K) :
    Tendsto (fun n => (orbit p x₀ n).pop) atTop (𝓝 p.K) := by
  obtain ⟨hmono, hle⟩ := pop_orbit_mono p hK hr0.le hr1 x₀ h0.le hK0
  set u := fun n => (orbit p x₀ n).pop with hu
  have hbdd : BddAbove (Set.range u) := ⟨p.K, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  set L := ⨆ n, u n
  have hL : Tendsto u atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  let f : ℝ → ℝ := fun P => P + p.r * P * (1 - P / p.K)
  have hf : Continuous f := by fun_prop
  have hsucc : Tendsto (fun n => u (n + 1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have hcomp : Tendsto (fun n => f (u n)) atTop (𝓝 (f L)) := (hf.tendsto L).comp hL
  have hfix : f L = L := tendsto_nhds_unique hcomp hsucc
  have hLpos : 0 < L := lt_of_lt_of_le h0 (le_ciSup hbdd 0)
  have h1 : p.r * L * (1 - L / p.K) = 0 := by simp only [f] at hfix; linarith
  rcases mul_eq_zero.mp h1 with h1 | h1
  · exact absurd h1 (mul_pos hr0 hLpos).ne'
  · have : L = p.K := by
      have : L / p.K = 1 := by linarith
      rwa [div_eq_one_iff_eq hK.ne'] at this
    rwa [← this]

end Population

section AtCapacity

variable (p : Params) (x₀ : State)

/-- Starting at carrying capacity, the population stays there. -/
theorem pop_orbit_const (hK : p.K ≠ 0) (h0 : x₀.pop = p.K) : ∀ n, (orbit p x₀ n).pop = p.K := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih => simp [step, ih, div_self hK]

/-- At carrying capacity, elite numbers relax geometrically to `E* = μK/δ`. -/
theorem elite_orbit_closed_form (hK : p.K ≠ 0) (hδ : p.δ ≠ 0) (h0 : x₀.pop = p.K) (n : ℕ) :
    (orbit p x₀ n).elite = eliteStar p + (1 - p.δ) ^ n * (x₀.elite - eliteStar p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [orbit_succ, step, ih, pop_orbit_const p x₀ hK h0 n, eliteStar, pow_succ]
    field_simp
    ring

variable {p x₀}

lemma elite_le_star (hK : p.K ≠ 0) (hδ0 : 0 < p.δ) (hδ1 : p.δ < 1) (h0 : x₀.pop = p.K)
    (hE : x₀.elite ≤ eliteStar p) (n : ℕ) : (orbit p x₀ n).elite ≤ eliteStar p := by
  rw [elite_orbit_closed_form p x₀ hK hδ0.ne' h0]
  have : 0 ≤ (1 - p.δ) ^ n := pow_nonneg (by linarith) n
  nlinarith

lemma elite_tendsto (hK : p.K ≠ 0) (hδ0 : 0 < p.δ) (hδ1 : p.δ < 1) (h0 : x₀.pop = p.K) :
    Tendsto (fun n => (orbit p x₀ n).elite) atTop (𝓝 (eliteStar p)) := by
  simp_rw [elite_orbit_closed_form p x₀ hK hδ0.ne' h0]
  have hpow : Tendsto (fun n : ℕ => (1 - p.δ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have := (hpow.mul_const (x₀.elite - eliteStar p)).const_add (eliteStar p)
  simpa using this

lemma elite_monotone (hK : p.K ≠ 0) (hδ0 : 0 < p.δ) (hδ1 : p.δ < 1) (h0 : x₀.pop = p.K)
    (hE : x₀.elite ≤ eliteStar p) : Monotone (fun n => (orbit p x₀ n).elite) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [elite_orbit_closed_form p x₀ hK hδ0.ne' h0, pow_succ]
  have h1 : 0 ≤ (1 - p.δ) ^ n := pow_nonneg (by linarith) n
  have h2 : 0 ≤ eliteStar p - x₀.elite := by linarith
  nlinarith [mul_nonneg h1 h2]

/-- **Elite overproduction threshold.** At carrying capacity, with `0 < δ < 1` and elites
starting at or below `E*`, the elite-to-commoner ratio `elite / pop` exceeds `θ` at some time if and
only if `θ < μ/δ`; and once it does, it stays above `θ`. -/
theorem elite_overproduction_iff (hK : 0 < p.K) (hδ0 : 0 < p.δ) (hδ1 : p.δ < 1)
    (h0 : x₀.pop = p.K) (hE : x₀.elite ≤ eliteStar p) (θ : ℝ) :
    ((∃ t, θ < (orbit p x₀ t).elite / (orbit p x₀ t).pop) ↔ θ < p.μ / p.δ) ∧
      ∀ t, θ < (orbit p x₀ t).elite / (orbit p x₀ t).pop →
        ∀ t' ≥ t, θ < (orbit p x₀ t').elite / (orbit p x₀ t').pop := by
  have hpop := pop_orbit_const p x₀ hK.ne' h0
  have hstar : eliteStar p / p.K = p.μ / p.δ := by
    unfold eliteStar; field_simp
  refine ⟨⟨fun ⟨t, ht⟩ => ?_, fun hθ => ?_⟩, fun t ht t' htt' => ?_⟩
  · rw [hpop t] at ht
    rw [← hstar]
    exact lt_of_lt_of_le ht (div_le_div_of_nonneg_right
      (elite_le_star hK.ne' hδ0 hδ1 h0 hE t) hK.le)
  · have hlim : Tendsto (fun n => (orbit p x₀ n).elite / (orbit p x₀ n).pop) atTop
        (𝓝 (p.μ / p.δ)) := by
      simp_rw [hpop, ← hstar]
      exact (elite_tendsto hK.ne' hδ0 hδ1 h0).div_const p.K
    exact ((hlim.eventually (lt_mem_nhds hθ)).exists)
  · rw [hpop] at ht ⊢
    exact lt_of_lt_of_le ht (div_le_div_of_nonneg_right
      (elite_monotone hK.ne' hδ0 hδ1 h0 hE htt') hK.le)

/-- Fiscal increment per step at carrying capacity. -/
lemma fisc_succ (hK : p.K ≠ 0) (h0 : x₀.pop = p.K) (n : ℕ) :
    (orbit p x₀ (n + 1)).fisc = (orbit p x₀ n).fisc + (p.τ * p.K - p.σ * (orbit p x₀ n).elite) := by
  simp only [orbit_succ, step, pop_orbit_const p x₀ hK h0 n]; ring

/-- **Fiscal crisis.** At carrying capacity, with `0 < δ < 1`, `σ ≥ 0`, a non-negative
initial reserve and elites at or below `E*`, the fiscal reserve becomes negative at some time
if and only if `τ · δ < σ · μ`. -/
theorem fiscal_crisis_iff (hK : 0 < p.K) (hδ0 : 0 < p.δ) (hδ1 : p.δ < 1) (hσ : 0 ≤ p.σ)
    (h0 : x₀.pop = p.K) (hE : x₀.elite ≤ eliteStar p) (hF : 0 ≤ x₀.fisc) :
    (∃ t, (orbit p x₀ t).fisc < 0) ↔ p.τ * p.δ < p.σ * p.μ := by
  have hbal : p.τ * p.δ < p.σ * p.μ ↔ p.τ * p.K < p.σ * eliteStar p := by
    unfold eliteStar
    rw [mul_div_assoc', lt_div_iff₀ hδ0]
    constructor <;> intro h <;> nlinarith
  rw [hbal]
  constructor
  · intro ⟨t, ht⟩
    by_contra hle
    push Not at hle
    have hmono : ∀ n, x₀.fisc ≤ (orbit p x₀ n).fisc := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih =>
        rw [fisc_succ hK.ne' h0]
        have := mul_le_mul_of_nonneg_left (elite_le_star hK.ne' hδ0 hδ1 h0 hE n) hσ
        linarith
    linarith [hmono t]
  · intro hlt
    set D := p.σ * eliteStar p - p.τ * p.K with hD
    have hDpos : 0 < D := by linarith
    have hdef : Tendsto (fun n => p.σ * (orbit p x₀ n).elite - p.τ * p.K) atTop (𝓝 D) :=
      ((elite_tendsto hK.ne' hδ0 hδ1 h0).const_mul p.σ).sub_const _
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hdef.eventually (lt_mem_nhds (half_lt_self hDpos)))
    have hdrop : ∀ n, (orbit p x₀ (t₀ + n)).fisc ≤ (orbit p x₀ t₀).fisc - n * (D / 2) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← add_assoc, fisc_succ hK.ne' h0]
        have := ht₀ (t₀ + n) (Nat.le_add_right _ _)
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((orbit p x₀ t₀).fisc / (D / 2))
    refine ⟨t₀ + n, lt_of_le_of_lt (hdrop n) ?_⟩
    rw [div_lt_iff₀ (half_pos hDpos)] at hn
    linarith

/-- **No cycle at carrying capacity.** With `0 < δ < 1`, every periodic orbit that starts at
carrying capacity is a fixed point. -/
theorem periodic_at_capacity_is_fixed (hK : 0 < p.K) (hδ0 : 0 < p.δ) (hδ1 : p.δ < 1)
    (h0 : x₀.pop = p.K) {P : ℕ} (hP : 0 < P) (hper : orbit p x₀ P = x₀) :
    step p x₀ = x₀ := by
  have hEper : x₀.elite = eliteStar p := by
    have h := congrArg State.elite hper
    rw [elite_orbit_closed_form p x₀ hK.ne' hδ0.ne' h0] at h
    have hlt : (1 - p.δ) ^ P < 1 := pow_lt_one₀ (by linarith) (by linarith) hP.ne'
    have : ((1 - p.δ) ^ P - 1) * (x₀.elite - eliteStar p) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · linarith
  have helite : ∀ n, (orbit p x₀ n).elite = eliteStar p := by
    intro n; rw [elite_orbit_closed_form p x₀ hK.ne' hδ0.ne' h0, hEper]; ring
  have hfisc : ∀ n, (orbit p x₀ n).fisc = x₀.fisc + n * (p.τ * p.K - p.σ * eliteStar p) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [fisc_succ hK.ne' h0, ih, helite]; push_cast; ring
  have hbal : p.τ * p.K - p.σ * eliteStar p = 0 := by
    have h := congrArg State.fisc hper
    rw [hfisc P] at h
    have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
    have : (P : ℝ) * (p.τ * p.K - p.σ * eliteStar p) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hPpos.ne'
  ext
  · simp [step, h0, div_self hK.ne']
  · simp only [step, h0, hEper, eliteStar]; field_simp; ring
  · simp only [step, h0, hEper]; linarith

end AtCapacity

section General

/-- A linear recursion `a (t+1) = c · a t + b t` with `0 ≤ c < 1` and forcing `b t → b`
converges to `b / (1 - c)`. -/
theorem tendsto_affine_recursion {a b : ℕ → ℝ} {c β : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hrec : ∀ t, a (t + 1) = c * a t + b t) (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto a atTop (𝓝 (β / (1 - c))) := by
  set L := β / (1 - c) with hL
  have h1c : 0 < 1 - c := by linarith
  have hLfix : L = c * L + β := by rw [hL]; field_simp; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε * (1 - c) / 2 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb _ hη
  have hstep : ∀ n, |a (N + n) - L| ≤ c ^ n * |a N - L| + ε / 2 := by
    intro n
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      have hb' : |b (N + n) - β| < ε * (1 - c) / 2 := by
        have := hN (N + n) (Nat.le_add_right _ _); rwa [Real.dist_eq] at this
      have heq : a (N + (n + 1)) - L = c * (a (N + n) - L) + (b (N + n) - β) := by
        rw [← add_assoc, hrec]; linarith [hLfix]
      rw [heq]
      calc |c * (a (N + n) - L) + (b (N + n) - β)|
          ≤ |c * (a (N + n) - L)| + |b (N + n) - β| := abs_add_le _ _
        _ = c * |a (N + n) - L| + |b (N + n) - β| := by rw [abs_mul, abs_of_nonneg hc0]
        _ ≤ c * (c ^ n * |a N - L| + ε / 2) + ε * (1 - c) / 2 := by
            gcongr
        _ = c ^ (n + 1) * |a N - L| + ε / 2 := by ring
  have hpow : Tendsto (fun n : ℕ => c ^ n * |a N - L|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const |a N - L|
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hpow.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N + M, fun t ht => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N M) ht)
  rw [Real.dist_eq]
  have := hM n (by omega)
  linarith [hstep n]

variable {p : Params} {x₀ : State}

/-- From any `0 < pop₀ ≤ K` (with `0 < r ≤ 1`, `0 < δ < 1`), elite numbers converge to
`E* = μK/δ`. -/
theorem elite_orbit_tendsto (hK : 0 < p.K) (hr0 : 0 < p.r) (hr1 : p.r ≤ 1)
    (hδ0 : 0 < p.δ) (hδ1 : p.δ < 1) (h0 : 0 < x₀.pop) (hK0 : x₀.pop ≤ p.K) :
    Tendsto (fun n => (orbit p x₀ n).elite) atTop (𝓝 (eliteStar p)) := by
  have hpop := pop_orbit_tendsto p hK hr0 hr1 x₀ h0 hK0
  have h := tendsto_affine_recursion (a := fun n => (orbit p x₀ n).elite)
    (b := fun n => p.μ * (orbit p x₀ n).pop) (c := 1 - p.δ) (by linarith) (by linarith)
    (fun t => rfl) (hpop.const_mul p.μ)
  have : p.μ * p.K / (1 - (1 - p.δ)) = eliteStar p := by unfold eliteStar; ring_nf
  rwa [this] at h

/-- **Fiscal crisis from any start below capacity (sufficient condition).** With
`0 < r ≤ 1`, `0 < δ < 1` and `0 < pop₀ ≤ K`, if `τ · δ < σ · μ` then the fiscal reserve
becomes negative at some time, whatever the initial reserve and elite numbers. -/
theorem fiscal_crisis_of_imbalance (hK : 0 < p.K) (hr0 : 0 < p.r) (hr1 : p.r ≤ 1)
    (hδ0 : 0 < p.δ) (hδ1 : p.δ < 1) (h0 : 0 < x₀.pop) (hK0 : x₀.pop ≤ p.K)
    (himb : p.τ * p.δ < p.σ * p.μ) : ∃ t, (orbit p x₀ t).fisc < 0 := by
  set D := p.σ * eliteStar p - p.τ * p.K with hD
  have hDpos : 0 < D := by
    have : p.τ * p.K < p.σ * eliteStar p := by
      unfold eliteStar
      rw [mul_div_assoc', lt_div_iff₀ hδ0]
      nlinarith
    linarith
  have hdef : Tendsto (fun n => p.σ * (orbit p x₀ n).elite - p.τ * (orbit p x₀ n).pop)
      atTop (𝓝 D) :=
    ((elite_orbit_tendsto hK hr0 hr1 hδ0 hδ1 h0 hK0).const_mul p.σ).sub
      ((pop_orbit_tendsto p hK hr0 hr1 x₀ h0 hK0).const_mul p.τ)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hdef.eventually (lt_mem_nhds (half_lt_self hDpos)))
  have hdrop : ∀ n, (orbit p x₀ (t₀ + n)).fisc ≤ (orbit p x₀ t₀).fisc - n * (D / 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := ht₀ (t₀ + n) (Nat.le_add_right _ _)
      rw [← add_assoc, orbit_succ]
      simp only [step]
      push_cast
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((orbit p x₀ t₀).fisc / (D / 2))
  refine ⟨t₀ + n, lt_of_le_of_lt (hdrop n) ?_⟩
  rw [div_lt_iff₀ (half_pos hDpos)] at hn
  linarith

/-- **Elite overproduction from any start below capacity (sufficient condition).** With
`0 < r ≤ 1`, `0 < δ < 1` and `0 < pop₀ ≤ K`, if `θ < μ/δ` then from some time on the elite-to-commoner
ratio `elite / pop` stays above `θ`. The converse fails away from capacity: while the
population is still small the ratio can exceed `μ/δ` (for example `elite₀ = E*` with
`pop₀ < K`), so the iff is stated only at capacity (`elite_overproduction_iff`). -/
theorem elite_overproduction_eventually (hK : 0 < p.K) (hr0 : 0 < p.r) (hr1 : p.r ≤ 1)
    (hδ0 : 0 < p.δ) (hδ1 : p.δ < 1) (h0 : 0 < x₀.pop) (hK0 : x₀.pop ≤ p.K) {θ : ℝ}
    (hθ : θ < p.μ / p.δ) :
    ∃ t₀, ∀ t ≥ t₀, θ < (orbit p x₀ t).elite / (orbit p x₀ t).pop := by
  have hstarK : eliteStar p / p.K = p.μ / p.δ := by unfold eliteStar; field_simp
  have hlim : Tendsto (fun n => (orbit p x₀ n).elite / (orbit p x₀ n).pop) atTop
      (𝓝 (p.μ / p.δ)) := by
    rw [← hstarK]
    exact (elite_orbit_tendsto hK hr0 hr1 hδ0 hδ1 h0 hK0).div
      (pop_orbit_tendsto p hK hr0 hr1 x₀ h0 hK0) hK.ne'
  exact eventually_atTop.mp (hlim.eventually (lt_mem_nhds hθ))

/-- **No cycle below capacity.** With `0 < r ≤ 1`, `0 < δ < 1` and `0 < pop₀ ≤ K`, every
periodic orbit is a fixed point. -/
theorem periodic_below_capacity_is_fixed (hK : 0 < p.K) (hr0 : 0 < p.r) (hr1 : p.r ≤ 1)
    (hδ0 : 0 < p.δ) (hδ1 : p.δ < 1) (h0 : 0 < x₀.pop) (hK0 : x₀.pop ≤ p.K) {P : ℕ}
    (hP : 0 < P) (hper : orbit p x₀ P = x₀) : step p x₀ = x₀ := by
  obtain ⟨hmono, -⟩ := pop_orbit_mono p hK hr0.le hr1 x₀ h0.le hK0
  have h1 : (orbit p x₀ 1).pop ≤ (orbit p x₀ P).pop := hmono hP
  rw [hper] at h1
  have h1' : x₀.pop ≤ (orbit p x₀ 1).pop := hmono (Nat.zero_le 1)
  have hfix : (orbit p x₀ 1).pop = x₀.pop := le_antisymm h1 h1'
  simp only [orbit_succ, orbit_zero, step] at hfix
  have hz : p.r * x₀.pop * (1 - x₀.pop / p.K) = 0 := by linarith
  have hpK : x₀.pop = p.K := by
    rcases mul_eq_zero.mp hz with h | h
    · exact absurd h (mul_pos hr0 h0).ne'
    · have : x₀.pop / p.K = 1 := by linarith
      rwa [div_eq_one_iff_eq hK.ne'] at this
  exact periodic_at_capacity_is_fixed hK hδ0 hδ1 hpK hP hper

/-- Below capacity the elite-to-commoner ratio `elite / pop` can exceed `μ/δ`: at time zero, with `elite₀ = E*` and
`0 < pop₀ < K`. This is why the overproduction iff is stated only at capacity. -/
theorem share_above_ratio_below_capacity (hδ0 : 0 < p.δ) (hμ : 0 < p.μ)
    (h0 : 0 < x₀.pop) (hlt : x₀.pop < p.K) (hE : x₀.elite = eliteStar p) :
    p.μ / p.δ < x₀.elite / x₀.pop := by
  rw [hE, eliteStar, lt_div_iff₀ h0]
  have : p.μ / p.δ * x₀.pop < p.μ / p.δ * p.K := mul_lt_mul_of_pos_left hlt (by positivity)
  have heq : p.μ / p.δ * p.K = p.μ * p.K / p.δ := by ring
  linarith

/-- ILLUSTRATION. With `r = K = μ = 1`, `δ = 1/2`, `τ = 4`, `σ = 1` (so `τ · δ = 2 ≥ 1 = σ · μ`)
and a start with few commoners and many elites (`pop₀ = 1/10`, `elite₀ = 2`, `fisc₀ = 0`),
the reserve is negative after one step. -/
theorem deficit_despite_balance_example :
    let p : Params := ⟨1, 1, 1, 1 / 2, 4, 1⟩
    let x₀ : State := ⟨1 / 10, 2, 0⟩
    p.σ * p.μ ≤ p.τ * p.δ ∧ (orbit p x₀ 1).fisc < 0 := by
  simp only [orbit_succ, orbit_zero, step]
  norm_num

end General

end

end Unification.Anthro.SocialStructure.StructuralDemographic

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
