/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Unification.Anthro.ErrorManagement
import Anthro.Ecology.TrophicAnchor.TrophicChain
import Mathlib.Tactic

/-!
# Predator co-adaptation versus sudden arrival: the Africa contrast

Formal model of human–predator encounter costs across time, importing
`Unification.Anthro.ErrorManagement` from the upstream `whole` library and
`Anthro.Ecology.TrophicAnchor.TrophicChain`.

## Ontology note

**Persons act; species are populations in equations, not agents.** A human hunter (a person)
decides whether to pursue/displace apex predators given capability-determined success probability
`p ∈ (0, 1)`, forgone benefit `B > 0` (`cFN`), and effective encounter cost `c(t) > 0` (`cFP`).
By `Unification.Anthro.ErrorManagement.emt_act_optimal_iff`, engaging pays iff
`p ≥ emtThreshold c B = c / (c + B)`. Predator avoidance/wariness is modelled as a
population-level parameter `c(t)` in the encounter equations, not as a decision-making agent.

## Model (DEFINITION)

Parameterise capability in benefit-weighted odds `h = B * p / (1 - p) > 0` (so
`p = h / (h + B)` and `p ≥ emtThreshold c B ↔ c ≤ h`).

* **Co-adaptation trajectory (`coadaptCap`, `coadaptCost`):** human hunting capability grows
  gradually from `h₀` toward `h_cap` at rate `β ∈ (0, 1]`, while predator wariness (effective
  human-encounter cost) rises from naive cost `c_naive` toward wary cost `c_max` at rate
  `α ∈ (0, 1]`:
  - `h(t) = h_cap - (h_cap - h₀) * (1 - β)^t`
  - `c(t) = c_max - (c_max - c_naive) * (1 - α)^t`.
* **Sudden-arrival trajectory (`arrivalCap`, against `coadaptCost 0 = c_naive`):** a fully capable
  human hunting package `h_cap` arrives at `t = 0` against naive predators with initial cost
  `c_naive`.

## Main results

Under `h₀ < c_naive < h_cap < c_max` (early hominins could not take over naive predators; a
mature hunting package CAN take over naive predators; fully wary predators remain above the
takeover cost):

* `takeover_iff_cost_le_cap` (PROVED): using `Unification.Anthro.ErrorManagement.emt_act_optimal_iff`,
  human engagement reaches the takeover threshold (`actCost c p ≤ noActCost B p`) iff `c ≤ h`,
  and strictly exceeds it iff `c < h`.
* `coadaptation_never_crosses` (PROVED): if predator avoidance learning keeps pace with human
  capability growth (`0 < β ≤ α ≤ 1`), then at EVERY period `t : ℕ`, `h(t) < c(t)` and
  `p(t) < emtThreshold (c t) B` — the takeover threshold is NEVER crossed.
* `sudden_arrival_crosses` (PROVED): when the capable package `h_cap` arrives at once against
  naive predators (`c_naive`), at `t = 0` already `c_naive < h_cap` and
  `emtThreshold c_naive B < p_cap` — the takeover threshold IS strictly crossed on arrival.
* `fast_capability_can_cross` (PROVED, witness): the pace condition `β ≤ α` is load-bearing;
  when `α < β`, there exist valid parameters with `h₀ < c_naive < h_cap < c_max` whose
  co-adaptation trajectory crosses the takeover threshold at `t = 1`.
* `hunting_mortality_extirpates_predator` (PROVED): coupling to `TrophicChain`, when human
  takeover adds predator mortality `m_H` exceeding the predator's replacement margin in the
  intact chain, the intact predator equilibrium drops to `≤ 0` (violating `Viable`), triggering
  the predator-removal trophic cascade of `TrophicChain`.

THESIS reading (not proved by the model): Africa kept its large predators because hominins and
African predators co-evolved over millions of years, whereas humans arrived on other continents
with a mature hunting package against naive predator populations.
-/

namespace Anthro.Ecology.TrophicAnchor.AfricaContrast

open Unification.Anthro.ErrorManagement Anthro.Ecology.TrophicAnchor.TrophicChain

noncomputable section

/-- DEFINITION. Parameters of the human–predator encounter and co-adaptation model. -/
structure CoEvoParams where
  /-- Early-hominin hunting capability (in benefit-weighted odds). -/
  h₀ : ℝ
  /-- Mature hunting-package capability. -/
  h_cap : ℝ
  /-- Effective human-encounter cost of naive predators. -/
  c_naive : ℝ
  /-- Effective human-encounter cost of fully co-adapted (wary) predators. -/
  c_max : ℝ
  /-- Human capability growth rate per period (`0 < β ≤ 1`). -/
  β : ℝ
  /-- Predator avoidance-learning rate per period (`0 < α ≤ 1`). -/
  α : ℝ
  /-- Forgone benefit of not engaging when an attack would succeed (`cFN > 0`). -/
  B : ℝ
  hh₀ : 0 < h₀
  hB : 0 < B
  hβ0 : 0 < β
  hβ1 : β ≤ 1
  hα0 : 0 < α
  hα1 : α ≤ 1
  /-- Core ordering: early hominins below naive cost; mature package above naive cost;
  fully wary predators above mature package. -/
  h_early_below : h₀ < c_naive
  h_mature_above_naive : c_naive < h_cap
  h_wary_above_mature : h_cap < c_max

namespace CoEvoParams

variable (q : CoEvoParams)

/-- DEFINITION. Hunter success probability corresponding to benefit-weighted capability `h`:
`p = h / (h + B)`. -/
def successProb (h : ℝ) : ℝ := h / (h + q.B)

/-- DEFINITION. Co-evolutionary human capability trajectory `h(t)`. -/
def coadaptCap (t : ℕ) : ℝ := q.h_cap - (q.h_cap - q.h₀) * (1 - q.β) ^ t

/-- DEFINITION. Co-evolutionary predator encounter-cost trajectory `c(t)`. -/
def coadaptCost (t : ℕ) : ℝ := q.c_max - (q.c_max - q.c_naive) * (1 - q.α) ^ t

/-- DEFINITION. Sudden-arrival human capability (mature package `h_cap` present from `t = 0`). -/
def arrivalCap (_t : ℕ) : ℝ := q.h_cap

/-- DEFINITION. Takeover predicate: a person's engagement decision is optimal under
`Unification.Anthro.ErrorManagement` (`actCost c p ≤ noActCost B p`). -/
def TakeoverOptimal (h c : ℝ) : Prop :=
  actCost c (q.successProb h) ≤ noActCost q.B (q.successProb h)

/-- DEFINITION. Strict takeover predicate (`actCost c p < noActCost B p`). -/
def TakeoverStrict (h c : ℝ) : Prop :=
  actCost c (q.successProb h) < noActCost q.B (q.successProb h)

/-- PROVED. Bridge to `Unification.Anthro.ErrorManagement.emt_act_optimal_iff`:
for positive `h` and `c`, takeover is optimal iff `emtThreshold c B ≤ successProb h`,
equivalently iff `c ≤ h`. -/
theorem takeover_iff_cost_le_cap {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    q.TakeoverOptimal h c ↔ c ≤ h := by
  unfold TakeoverOptimal
  rw [emt_act_optimal_iff hc q.hB]
  unfold emtThreshold successProb
  have h1 : 0 < c + q.B := add_pos hc q.hB
  have h2 : 0 < h + q.B := add_pos hh q.hB
  rw [div_le_div_iff₀ h1 h2]
  constructor <;> intro hle <;> nlinarith [q.hB]

/-- PROVED. Strict bridge to `Unification.Anthro.ErrorManagement.emt_act_strict_optimal_iff`:
for positive `h` and `c`, takeover is strictly optimal iff `c < h`. -/
theorem takeoverStrict_iff_cost_lt_cap {h c : ℝ} (hh : 0 < h) (hc : 0 < c) :
    q.TakeoverStrict h c ↔ c < h := by
  unfold TakeoverStrict
  rw [emt_act_strict_optimal_iff hc q.hB]
  unfold emtThreshold successProb
  have h1 : 0 < c + q.B := add_pos hc q.hB
  have h2 : 0 < h + q.B := add_pos hh q.hB
  rw [div_lt_div_iff₀ h1 h2]
  constructor <;> intro hlt <;> nlinarith [q.hB]

lemma coadaptCap_pos (t : ℕ) : 0 < q.coadaptCap t := by
  unfold coadaptCap
  have h1β : 0 ≤ 1 - q.β := by linarith [q.hβ1]
  have hpow : (1 - q.β) ^ t ≤ 1 := pow_le_one₀ h1β (by linarith [q.hβ0])
  have hlt : q.h₀ < q.h_cap := lt_trans q.h_early_below q.h_mature_above_naive
  nlinarith [q.hh₀]

lemma coadaptCost_pos (t : ℕ) : 0 < q.coadaptCost t := by
  unfold coadaptCost
  have h1α : 0 ≤ 1 - q.α := by linarith [q.hα1]
  have hpow : (1 - q.α) ^ t ≤ 1 := pow_le_one₀ h1α (by linarith [q.hα0])
  have hcn : 0 < q.c_naive := lt_trans q.hh₀ q.h_early_below
  have hlt : q.c_naive < q.c_max := lt_trans q.h_mature_above_naive q.h_wary_above_mature
  nlinarith

/-- PROVED. **Co-adaptation never crosses the takeover threshold:**
if predator avoidance learning is at least as fast as human capability growth (`β ≤ α`), then
at every period `t : ℕ`, `coadaptCap t < coadaptCost t`, `successProb (coadaptCap t) <
emtThreshold (coadaptCost t) B`, and `¬ TakeoverOptimal (coadaptCap t) (coadaptCost t)`. -/
theorem coadaptation_never_crosses (hpace : q.β ≤ q.α) (t : ℕ) :
    q.coadaptCap t < q.coadaptCost t ∧
    q.successProb (q.coadaptCap t) < emtThreshold (q.coadaptCost t) q.B ∧
    ¬ q.TakeoverOptimal (q.coadaptCap t) (q.coadaptCost t) := by
  have h1α : 0 ≤ 1 - q.α := by linarith [q.hα1]
  have h1β_le : 1 - q.α ≤ 1 - q.β := by linarith
  have hpow_le : (1 - q.α) ^ t ≤ (1 - q.β) ^ t := pow_le_pow_left₀ h1α h1β_le t
  have hpow_nonneg : 0 ≤ (1 - q.β) ^ t := pow_nonneg (by linarith [q.hβ1]) t
  have hpow_le_one : (1 - q.β) ^ t ≤ 1 := pow_le_one₀ (by linarith [q.hβ1]) (by linarith [q.hβ0])
  have hcn_lt_cmax : q.c_naive < q.c_max :=
    lt_trans q.h_mature_above_naive q.h_wary_above_mature
  -- Convex combination comparison:
  -- coadaptCost t = c_max - u (c_max - c_naive) ≥ c_max - w (c_max - c_naive)
  --               = (1 - w) c_max + w c_naive > (1 - w) h_cap + w h₀ = coadaptCap t.
  have hlt : q.coadaptCap t < q.coadaptCost t := by
    unfold coadaptCap coadaptCost
    have hstep1 : q.c_max - (q.c_max - q.c_naive) * (1 - q.β) ^ t ≤
        q.c_max - (q.c_max - q.c_naive) * (1 - q.α) ^ t := by
      have := mul_le_mul_of_nonneg_left hpow_le (by linarith : 0 ≤ q.c_max - q.c_naive)
      linarith
    have hstep2 : (1 - (1 - q.β) ^ t) * q.h_cap + (1 - q.β) ^ t * q.h₀ <
        (1 - (1 - q.β) ^ t) * q.c_max + (1 - q.β) ^ t * q.c_naive := by
      have ha : 0 ≤ 1 - (1 - q.β) ^ t := by linarith
      have hterm1 : (1 - (1 - q.β) ^ t) * q.h_cap ≤ (1 - (1 - q.β) ^ t) * q.c_max :=
        mul_le_mul_of_nonneg_left q.h_wary_above_mature.le ha
      have hterm2 : (1 - q.β) ^ t * q.h₀ ≤ (1 - q.β) ^ t * q.c_naive :=
        mul_le_mul_of_nonneg_left q.h_early_below.le hpow_nonneg
      rcases eq_or_lt_of_le hpow_nonneg with h0 | hpos
      · have h1 : 0 < 1 - (1 - q.β) ^ t := by linarith
        have hstrict := mul_lt_mul_of_pos_left q.h_wary_above_mature h1
        linarith
      · have hstrict := mul_lt_mul_of_pos_left q.h_early_below hpos
        linarith
    have hid1 : q.h_cap - (q.h_cap - q.h₀) * (1 - q.β) ^ t =
        (1 - (1 - q.β) ^ t) * q.h_cap + (1 - q.β) ^ t * q.h₀ := by ring
    have hid2 : q.c_max - (q.c_max - q.c_naive) * (1 - q.β) ^ t =
        (1 - (1 - q.β) ^ t) * q.c_max + (1 - q.β) ^ t * q.c_naive := by ring
    linarith
  have hnot : ¬ q.TakeoverOptimal (q.coadaptCap t) (q.coadaptCost t) := by
    rw [q.takeover_iff_cost_le_cap (q.coadaptCap_pos t) (q.coadaptCost_pos t)]
    linarith
  have hprob : q.successProb (q.coadaptCap t) < emtThreshold (q.coadaptCost t) q.B := by
    have hnot' : ¬ emtThreshold (q.coadaptCost t) q.B ≤ q.successProb (q.coadaptCap t) := by
      intro hle
      exact hnot ((emt_act_optimal_iff (q.coadaptCost_pos t) q.hB).mpr hle)
    exact lt_of_not_ge hnot'
  exact ⟨hlt, hprob, hnot⟩

/-- PROVED. **Sudden arrival crosses the takeover threshold immediately at `t = 0`:**
when the mature hunting package `h_cap` meets naive predators (`coadaptCost 0 = c_naive`),
`c_naive < h_cap`, `emtThreshold c_naive B < successProb h_cap`, and takeover is strictly optimal. -/
theorem sudden_arrival_crosses :
    q.coadaptCost 0 < q.arrivalCap 0 ∧
    emtThreshold (q.coadaptCost 0) q.B < q.successProb (q.arrivalCap 0) ∧
    q.TakeoverStrict (q.arrivalCap 0) (q.coadaptCost 0) := by
  have hc0 : q.coadaptCost 0 = q.c_naive := by unfold coadaptCost; ring
  have hh0 : q.arrivalCap 0 = q.h_cap := rfl
  have hcn_pos : 0 < q.c_naive := lt_trans q.hh₀ q.h_early_below
  have hcap_pos : 0 < q.h_cap := lt_trans hcn_pos q.h_mature_above_naive
  have hlt : q.coadaptCost 0 < q.arrivalCap 0 := by rw [hc0, hh0]; exact q.h_mature_above_naive
  have hstrict : q.TakeoverStrict (q.arrivalCap 0) (q.coadaptCost 0) := by
    rw [q.takeoverStrict_iff_cost_lt_cap (by rw [hh0]; exact hcap_pos) (by rw [hc0]; exact hcn_pos)]
    exact hlt
  have hprob : emtThreshold (q.coadaptCost 0) q.B < q.successProb (q.arrivalCap 0) :=
    (emt_act_strict_optimal_iff (by rw [hc0]; exact hcn_pos) q.hB).mp hstrict
  exact ⟨hlt, hprob, hstrict⟩

end CoEvoParams

/-- PROVED (witness). **The pace condition `β ≤ α` is load-bearing:**
when human capability grows faster than predator avoidance learning (`α < β`), there exist
valid `CoEvoParams` (satisfying `h₀ < c_naive < h_cap < c_max`) whose co-adaptation trajectory
strictly crosses the takeover threshold at `t = 1`. -/
theorem fast_capability_can_cross :
    ∃ q : CoEvoParams, q.α < q.β ∧ q.TakeoverStrict (q.coadaptCap 1) (q.coadaptCost 1) := by
  let q : CoEvoParams :=
    { h₀ := 1
      h_cap := 4
      c_naive := 2
      c_max := 5
      β := 4 / 5
      α := 1 / 5
      B := 1
      hh₀ := by norm_num
      hB := by norm_num
      hβ0 := by norm_num
      hβ1 := by norm_num
      hα0 := by norm_num
      hα1 := by norm_num
      h_early_below := by norm_num
      h_mature_above_naive := by norm_num
      h_wary_above_mature := by norm_num }
  refine ⟨q, by norm_num [q], ?_⟩
  rw [q.takeoverStrict_iff_cost_lt_cap (q.coadaptCap_pos 1) (q.coadaptCost_pos 1)]
  dsimp only [CoEvoParams.coadaptCap, CoEvoParams.coadaptCost, q]
  norm_num

/-! ### Coupling to `TrophicChain`: hunting mortality beyond replacement margin extirpates `P` -/

/-- DEFINITION. Replacing apex-predator natural mortality `d_P` by `d_P + m_H` under sustained
human hunting pressure `m_H > 0`. -/
def withHumanHunting (tp : TrophicChain.Params) {m_H : ℝ} (hm : 0 < m_H) :
    TrophicChain.Params :=
  { tp with
    d_P := tp.d_P + m_H
    hd_P := add_pos tp.hd_P hm }

/-- PROVED. **Predator extirpation under sustained human hunting mortality:**
in `TrophicChain`, adding human hunting mortality `m_H > 0` lowers the intact equilibrium
predator population linearly by `slope_P * m_H`, where
`slope_P = (e_m * g_m^2 * (K_V / r_V) + c_m) / (e_P * a^2) > 0`. Once `m_H` reaches or
exceeds `P_intact / slope_P`, the predator equilibrium drops to `≤ 0`, violating `Viable`. -/
theorem hunting_mortality_extirpates_predator (tp : TrophicChain.Params) (hv : tp.Viable)
    {m_H : ℝ} (hm : 0 < m_H) :
    let tp' := withHumanHunting tp hm
    let slope_P : ℝ := (tp.e_m * tp.g_m ^ 2 * (tp.veg.K / tp.veg.r) + tp.c_m) / (tp.e_P * tp.a ^ 2)
    0 < slope_P ∧
    tp'.eqP .intact = tp.eqP .intact - slope_P * m_H ∧
    (tp.eqP .intact / slope_P ≤ m_H → ¬ tp'.Viable) := by
  intro tp' slope_P
  have hslope_pos : 0 < slope_P := by
    dsimp only [slope_P]
    apply div_pos _ (mul_pos tp.he_P (sq_pos_of_pos tp.ha))
    have h1 : 0 < tp.e_m * tp.g_m ^ 2 * (tp.veg.K / tp.veg.r) :=
      mul_pos (mul_pos tp.he_m (sq_pos_of_pos tp.hg_m)) (div_pos tp.veg.hK tp.veg.hr)
    linarith [tp.hc_m]
  have heq : tp'.eqP .intact = tp.eqP .intact - slope_P * m_H := by
    show tp'.PWithPred tp'.K_M = tp.PWithPred tp.K_M - slope_P * m_H
    unfold TrophicChain.Params.PWithPred TrophicChain.Params.VWithPred
      Unification.StateFormation.Yield.LogisticReservoir.eqReservoir
      TrophicChain.Params.grazingRate TrophicChain.Params.HmWithPred
    dsimp only [tp', withHumanHunting, slope_P]
    have hr : tp.veg.r ≠ 0 := tp.veg.hr.ne'
    have ha : tp.a ≠ 0 := tp.ha.ne'
    have heP : tp.e_P ≠ 0 := tp.he_P.ne'
    field_simp [hr, ha, heP]
    ring
  refine ⟨hslope_pos, heq, fun hcrit hviab => ?_⟩
  have hPpos : 0 < tp'.eqP .intact := hviab.intact_P_pos
  rw [div_le_iff₀ hslope_pos] at hcrit
  linarith

end

end Anthro.Ecology.TrophicAnchor.AfricaContrast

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
