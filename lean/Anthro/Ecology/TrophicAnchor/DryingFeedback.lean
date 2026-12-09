/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Ecology.TrophicAnchor.TrophicChain
import Anthro.Appetite.SetPoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Moisture-recycling feedback, critical cover threshold, and hysteresis

Stylised biogeophysical vegetation–moisture feedback model (Charney 1975; Brovkin et al. 1998;
Scheffer et al. 2001). Vegetation cover `V` raises local moisture recycling `R(V)`, which in
turn supports vegetation cover via the threshold-linear update map

  `step p f V = f + R(V)`,

where `f` is net external moisture forcing (background precipitation less grazing drawdown) and
`R(V) = β * min 1 (max 0 ((V - v₀) / (v₁ - v₀)))` is a saturated ramp on `[v₀, v₁]` (`v₀ < v₁`,
`β > 0`). Continuous-time relaxation has drift `drift p f V = step p f V - V`.

## Reuse of existing lemmas

We checked `42` and `whole` for bistability and hysteresis lemmas: `FortyTwo.Law.Enforcement.Lockin`
and `Trust` live above `Anthro` in the import hierarchy and model discounted reputation-switching
payoffs, while `Anthro.Regimes.Tipping` models finite discrete threshold counts on `ℕ`. Here we
import and reuse `Anthro.Appetite.SetPoint.exists_unique_eq` and `stable_sign` for uniqueness and
stability on the dry and wet plateaus, and couple directly to `TrophicChain` (which rests on
`Unification.StateFormation.Yield` in `whole`).

## Main results

Under strong positive feedback (`StrongFeedback`: `v₁ - v₀ < β`, i.e. ramp slope `slope > 1`),
the bistable forcing band `(fDown, fUp) = (v₁ - β, v₀)` has positive width `β - (v₁ - v₀) > 0`:

* `dry_plateau_unique_stable`, `wet_plateau_unique_stable` (PROVED): using
  `Anthro.Appetite.SetPoint.exists_unique_eq` and `stable_sign`, the dry state `V_dry = f`
  (when `f ≤ v₀`) and wet state `V_wet = f + β` (when `v₁ - β ≤ f`) are the unique, locally
  stable equilibria on their respective plateaus.
* `vCrit_mem`, `vCrit_fixed` (PROVED): for `f ∈ (fDown, fUp)`, the critical cover
  `V*(f) = (β * v₀ - (v₁ - v₀) * f) / (β - (v₁ - v₀))` lies strictly in `(v₀, v₁)` and is a
  fixed point.
* `below_crit_collapse` (PROVED): for every `V < V*(f)`, continuous drift is strictly negative
  on `(f, V*(f))` and the discrete trajectory reaches the self-sustaining dry state `V_dry(f) = f`
  in finitely many steps and stays there forever.
* `above_crit_recovery` (PROVED): for every `V > V*(f)`, continuous drift is strictly positive
  on `(V*(f), f + β)` and the discrete trajectory recovers to the wet state `V_wet(f) = f + β`
  in finitely many steps and stays there forever.
* `hysteresis_no_recovery` (PROVED): starting from `V_wet(f₀)` at `f₀ ∈ (fDown, fUp)`, a
  temporary forcing drop to `f_shock < fDown` drives every state to `V_dry(f_shock) < v₀`;
  restoring forcing back to `f₀` lands on `V_dry(f₀) = V_wet(f₀) - β < V_wet(f₀)` and stays
  there forever — restoring the original forcing does not restore `V`.
* `hysteresis_loop_recovery` (PROVED): from `V_dry(f₀)` with `fDown < f₀`, pushing forcing above
  `fUp = v₀` for finitely many steps and then returning to `f₀` suffices to restore and retain
  `V_wet(f₀)`.
* `no_bistability_of_weak_feedback` (PROVED): conversely, when `β < v₁ - v₀` (slope `< 1`),
  `step p f` has at most one fixed point (no hysteresis).
* `removal_order_decides_basin` (PROVED): coupling `TrophicChain` to the drying map, if
  predator removal drops forcing below `fDown` while the intact and both-removed forcings lie in
  `(fDown, fUp)`, removing predators first traps the system on the dry branch even after
  megaherbivores are later removed, whereas removing megaherbivores first keeps it on the wet
  branch throughout.
-/

namespace Anthro.Ecology.TrophicAnchor.DryingFeedback

open Set Anthro.Appetite.SetPoint Anthro.Ecology.TrophicAnchor.TrophicChain

noncomputable section

/-- DEFINITION. Parameters of the threshold-linear moisture-recycling map. -/
structure RecyclingParams where
  /-- Lower canopy cover threshold below which moisture recycling vanishes. -/
  v₀ : ℝ
  /-- Upper canopy cover threshold above which moisture recycling saturates. -/
  v₁ : ℝ
  /-- Maximum moisture-recycling vegetation boost at full canopy cover. -/
  β : ℝ
  hv : v₀ < v₁
  hβ : 0 < β

namespace RecyclingParams

variable (p : RecyclingParams)

/-- DEFINITION. Strong positive feedback: maximum recycling boost exceeds the ramp width
`v₁ - v₀` (equivalently ramp slope `β / (v₁ - v₀) > 1`). -/
def StrongFeedback : Prop := p.v₁ - p.v₀ < p.β

/-- DEFINITION. Ramp slope `m = β / (v₁ - v₀)`. -/
def slope : ℝ := p.β / (p.v₁ - p.v₀)

/-- PROVED. `StrongFeedback` holds iff `1 < slope`. -/
theorem strongFeedback_iff_one_lt_slope : p.StrongFeedback ↔ 1 < p.slope := by
  unfold StrongFeedback slope
  rw [one_lt_div (by linarith [p.hv])]

/-- DEFINITION. Threshold-linear moisture recycling function `R(V)`. -/
def recycle (V : ℝ) : ℝ :=
  p.β * min 1 (max 0 ((V - p.v₀) / (p.v₁ - p.v₀)))

/-- DEFINITION. One-step vegetation update map `T(f, V) = f + R(V)`. -/
def step (f V : ℝ) : ℝ := f + p.recycle V

/-- DEFINITION. Continuous-time relaxation drift `T(f, V) - V`. -/
def drift (f V : ℝ) : ℝ := p.step f V - V

/-- DEFINITION. Lower tipping point `fDown = v₁ - β` (below which the wet state disappears). -/
def fDown : ℝ := p.v₁ - p.β

/-- DEFINITION. Upper tipping point `fUp = v₀` (above which the dry state disappears). -/
def fUp : ℝ := p.v₀

/-- DEFINITION. Dry-branch equilibrium `V_dry(f) = f`. -/
def vDry (_p : RecyclingParams) (f : ℝ) : ℝ := f

/-- DEFINITION. Wet-branch equilibrium `V_wet(f) = f + β`. -/
def vWet (f : ℝ) : ℝ := f + p.β

/-- DEFINITION. Critical cover threshold (unstable middle equilibrium)
`V*(f) = (β * v₀ - (v₁ - v₀) * f) / (β - (v₁ - v₀))`. -/
def vCrit (f : ℝ) : ℝ := (p.β * p.v₀ - (p.v₁ - p.v₀) * f) / (p.β - (p.v₁ - p.v₀))

/-! ### Piecewise formulas and basic bounds -/

/-- PROVED. On the dry plateau (`V ≤ v₀`), `recycle V = 0`. -/
theorem recycle_of_le {V : ℝ} (hV : V ≤ p.v₀) : p.recycle V = 0 := by
  unfold recycle
  have h1 : (V - p.v₀) / (p.v₁ - p.v₀) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [p.hv])
  rw [max_eq_left h1, min_eq_right zero_le_one, mul_zero]

/-- PROVED. On the wet plateau (`v₁ ≤ V`), `recycle V = β`. -/
theorem recycle_of_ge {V : ℝ} (hV : p.v₁ ≤ V) : p.recycle V = p.β := by
  unfold recycle
  have h1 : 1 ≤ (V - p.v₀) / (p.v₁ - p.v₀) := by
    rw [one_le_div (by linarith [p.hv])]; linarith
  rw [max_eq_right (zero_le_one.trans h1), min_eq_left h1, mul_one]

/-- PROVED. On the dry plateau (`V ≤ v₀`), `step p f V = f`. -/
theorem step_of_le {f V : ℝ} (hV : V ≤ p.v₀) : p.step f V = f := by
  unfold step; rw [p.recycle_of_le hV, add_zero]

/-- PROVED. On the wet plateau (`v₁ ≤ V`), `step p f V = f + β`. -/
theorem step_of_ge {f V : ℝ} (hV : p.v₁ ≤ V) : p.step f V = f + p.β := by
  unfold step; rw [p.recycle_of_ge hV]

/-- PROVED. On the ramp (`v₀ ≤ V ≤ v₁`), `recycle V = slope * (V - v₀)`. -/
theorem recycle_of_mem {V : ℝ} (h0 : p.v₀ ≤ V) (h1 : V ≤ p.v₁) :
    p.recycle V = p.slope * (V - p.v₀) := by
  unfold recycle slope
  have hd : 0 < p.v₁ - p.v₀ := by linarith [p.hv]
  have hlo : 0 ≤ (V - p.v₀) / (p.v₁ - p.v₀) := div_nonneg (by linarith) hd.le
  have hhi : (V - p.v₀) / (p.v₁ - p.v₀) ≤ 1 := (div_le_one hd).mpr (by linarith)
  rw [max_eq_right hlo, min_eq_right hhi]
  ring

/-- PROVED. `0 ≤ recycle V ≤ β` for every `V`. -/
theorem recycle_bounds (V : ℝ) : 0 ≤ p.recycle V ∧ p.recycle V ≤ p.β := by
  unfold recycle
  have h0 : 0 ≤ min (1 : ℝ) (max 0 ((V - p.v₀) / (p.v₁ - p.v₀))) :=
    le_min zero_le_one (le_max_left _ _)
  have h1 : min (1 : ℝ) (max 0 ((V - p.v₀) / (p.v₁ - p.v₀))) ≤ 1 := min_le_left _ _
  exact ⟨mul_nonneg p.hβ.le h0, by nlinarith [p.hβ]⟩

/-- PROVED. `step p f` is monotone in `V`. -/
theorem step_mono (f : ℝ) : Monotone (p.step f) := by
  intro u v huv
  unfold step recycle
  have hd : 0 < p.v₁ - p.v₀ := by linarith [p.hv]
  have hq : (u - p.v₀) / (p.v₁ - p.v₀) ≤ (v - p.v₀) / (p.v₁ - p.v₀) :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  have hm : min (1 : ℝ) (max 0 ((u - p.v₀) / (p.v₁ - p.v₀))) ≤
      min (1 : ℝ) (max 0 ((v - p.v₀) / (p.v₁ - p.v₀))) :=
    min_le_min le_rfl (max_le_max le_rfl hq)
  nlinarith [p.hβ]

/-- PROVED. The hysteresis forcing band `(fDown, fUp)` is nonempty iff `StrongFeedback` holds,
with width `fUp - fDown = β - (v₁ - v₀)`. -/
theorem fDown_lt_fUp_iff : p.fDown < p.fUp ↔ p.StrongFeedback := by
  unfold fDown fUp StrongFeedback
  constructor <;> intro h <;> linarith

/-- PROVED. Dry fixed point holds for `f ≤ v₀`, and wet fixed point holds for `v₁ - β ≤ f`. -/
theorem vDry_fixed {f : ℝ} (hf : f ≤ p.fUp) : p.step f (p.vDry f) = p.vDry f := by
  unfold step vDry fUp at *
  rw [p.recycle_of_le hf, add_zero]

/-- PROVED. Wet fixed point holds for `fDown ≤ f`. -/
theorem vWet_fixed {f : ℝ} (hf : p.fDown ≤ f) : p.step f (p.vWet f) = p.vWet f := by
  unfold step vWet fDown at *
  rw [p.recycle_of_ge (by linarith)]

/-! ### Plateau uniqueness and stability via `Anthro.Appetite.SetPoint` -/

/-- PROVED. Using `Anthro.Appetite.SetPoint.exists_unique_eq` and `stable_sign`: for `f ≤ v₀`
and any lower bound `a ≤ f`, the dry state `V_dry = f` is the unique equilibrium of `drift p f`
on `[a, v₀]`, with positive drift below `f` and negative drift above `f`. -/
theorem dry_plateau_unique_stable {f a : ℝ} (haf : a ≤ f) (hf : f ≤ p.v₀) :
    (∃! V, V ∈ Icc a p.v₀ ∧ p.drift f V = 0) ∧
    (∀ V ∈ Icc a p.v₀, (V < f → 0 < p.drift f V) ∧ (f < V → p.drift f V < 0)) := by
  have hEq : ∀ V ∈ Icc a p.v₀, p.drift f V = f - V := by
    intro V hV
    unfold drift step
    rw [p.recycle_of_le hV.2]; ring
  have hc : ContinuousOn (p.drift f) (Icc a p.v₀) :=
    (continuous_const.sub continuous_id).continuousOn.congr hEq
  have hd : StrictAntiOn (p.drift f) (Icc a p.v₀) := by
    intro x hx y hy hxy
    rw [hEq x hx, hEq y hy]; linarith
  have ha : 0 ≤ p.drift f a := by rw [hEq a ⟨le_rfl, haf.trans hf⟩]; linarith
  have hb : p.drift f p.v₀ ≤ 0 := by rw [hEq p.v₀ ⟨haf.trans hf, le_rfl⟩]; linarith
  have h0 : p.drift f f = 0 := by rw [hEq f ⟨haf, hf⟩]; ring
  exact ⟨exists_unique_eq (haf.trans hf) hc hd ha hb,
    fun V hV => stable_sign hd ⟨haf, hf⟩ h0 hV⟩

/-- PROVED. Using `Anthro.Appetite.SetPoint.exists_unique_eq` and `stable_sign`: for `fDown ≤ f`
and any upper bound `b ≥ f + β`, the wet state `V_wet = f + β` is the unique equilibrium of
`drift p f` on `[v₁, b]`, with positive drift below `f + β` and negative drift above `f + β`. -/
theorem wet_plateau_unique_stable {f b : ℝ} (hf : p.fDown ≤ f) (hfb : f + p.β ≤ b) :
    (∃! V, V ∈ Icc p.v₁ b ∧ p.drift f V = 0) ∧
    (∀ V ∈ Icc p.v₁ b, (V < f + p.β → 0 < p.drift f V) ∧ (f + p.β < V → p.drift f V < 0)) := by
  have hv1 : p.v₁ ≤ f + p.β := by unfold fDown at hf; linarith
  have hEq : ∀ V ∈ Icc p.v₁ b, p.drift f V = f + p.β - V := by
    intro V hV
    unfold drift step
    rw [p.recycle_of_ge hV.1]
  have hc : ContinuousOn (p.drift f) (Icc p.v₁ b) :=
    (continuous_const.sub continuous_id).continuousOn.congr hEq
  have hd : StrictAntiOn (p.drift f) (Icc p.v₁ b) := by
    intro x hx y hy hxy
    rw [hEq x hx, hEq y hy]; linarith
  have ha : 0 ≤ p.drift f p.v₁ := by rw [hEq p.v₁ ⟨le_rfl, hv1.trans hfb⟩]; linarith
  have hb : p.drift f b ≤ 0 := by rw [hEq b ⟨hv1.trans hfb, le_rfl⟩]; linarith
  have h0 : p.drift f (f + p.β) = 0 := by rw [hEq (f + p.β) ⟨hv1, hfb⟩]; ring
  exact ⟨exists_unique_eq (hv1.trans hfb) hc hd ha hb,
    fun V hV => stable_sign hd ⟨hv1, hfb⟩ h0 hV⟩

/-! ### Target 2a: Critical cover threshold `V*(f)`, dry basin collapse, and wet recovery -/

/-- PROVED. Inside the bistable window `(fDown, fUp)` under `StrongFeedback`, the critical
cover `V*(f)` lies strictly between `v₀` and `v₁` (hence strictly between `V_dry(f)` and `V_wet(f)`). -/
theorem vCrit_mem (hs : p.StrongFeedback) {f : ℝ} (h1 : p.fDown < f) (h2 : f < p.fUp) :
    p.v₀ < p.vCrit f ∧ p.vCrit f < p.v₁ := by
  unfold vCrit StrongFeedback fDown fUp at *
  have hden : 0 < p.β - (p.v₁ - p.v₀) := by linarith
  have hw : 0 < p.v₁ - p.v₀ := by linarith [p.hv]
  constructor
  · rw [lt_div_iff₀ hden]; nlinarith
  · rw [div_lt_iff₀ hden]; nlinarith

/-- PROVED. `V*(f)` is a fixed point of `step p f` (and zero of `drift p f`). -/
theorem vCrit_fixed (hs : p.StrongFeedback) {f : ℝ} (h1 : p.fDown < f) (h2 : f < p.fUp) :
    p.step f (p.vCrit f) = p.vCrit f := by
  have hmem := p.vCrit_mem hs h1 h2
  unfold step
  rw [p.recycle_of_mem hmem.1.le hmem.2.le]
  unfold vCrit slope
  have hden : p.β - (p.v₁ - p.v₀) ≠ 0 := by unfold StrongFeedback at hs; linarith
  have hw : p.v₁ - p.v₀ ≠ 0 := by linarith [p.hv]
  field_simp [hden, hw]
  ring

/-- PROVED. Exact linear expansion around `V*(f)` on the ramp `[v₀, v₁]`:
`step p f V - V*(f) = slope * (V - V*(f))`. -/
theorem step_sub_vCrit_on_ramp (hs : p.StrongFeedback) {f V : ℝ}
    (h1 : p.fDown < f) (h2 : f < p.fUp) (hV0 : p.v₀ ≤ V) (hV1 : V ≤ p.v₁) :
    p.step f V - p.vCrit f = p.slope * (V - p.vCrit f) := by
  have hmem := p.vCrit_mem hs h1 h2
  have hfix := p.vCrit_fixed hs h1 h2
  have hstepV : p.step f V = f + p.slope * (V - p.v₀) := by
    unfold step; rw [p.recycle_of_mem hV0 hV1]
  have hstepC : p.step f (p.vCrit f) = f + p.slope * (p.vCrit f - p.v₀) := by
    unfold step; rw [p.recycle_of_mem hmem.1.le hmem.2.le]
  linarith

/-- PROVED. Sign of continuous-time drift inside `(f, f + β)`: strictly negative on `(f, V*(f))`
(drying feedback dominates) and strictly positive on `(V*(f), f + β)` (recovery dominates). -/
theorem drift_sign_around_vCrit (hs : p.StrongFeedback) {f : ℝ}
    (h1 : p.fDown < f) (h2 : f < p.fUp) :
    (∀ V, f < V → V < p.vCrit f → p.drift f V < 0) ∧
    (∀ V, p.vCrit f < V → V < f + p.β → 0 < p.drift f V) := by
  have hm : 1 < p.slope := p.strongFeedback_iff_one_lt_slope.mp hs
  have hmem := p.vCrit_mem hs h1 h2
  constructor
  · intro V hVf hVC
    by_cases hV0 : V ≤ p.v₀
    · unfold drift step; rw [p.recycle_of_le hV0]; linarith
    · push Not at hV0
      have hexp := p.step_sub_vCrit_on_ramp hs h1 h2 hV0.le (hVC.le.trans hmem.2.le)
      unfold drift; nlinarith
  · intro V hCV hVwet
    by_cases hV1 : p.v₁ ≤ V
    · unfold drift step; rw [p.recycle_of_ge hV1]; linarith
    · push Not at hV1
      have hexp := p.step_sub_vCrit_on_ramp hs h1 h2 (hmem.1.le.trans hCV.le) hV1.le
      unfold drift; nlinarith

lemma iterate_fixed_from {g : ℝ → ℝ} {x : ℝ} (hx : g x = x) (n : ℕ) : g^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hx]

lemma iterate_dry_from_le {f V : ℝ} (hf : f ≤ p.fUp) (hV : V ≤ p.v₀) :
    ∀ n, 1 ≤ n → (p.step f)^[n] V = p.vDry f := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_add_apply, Function.iterate_one]
  have h1 : p.step f V = p.vDry f := by
    unfold step vDry; rw [p.recycle_of_le hV, add_zero]
  rw [h1]
  exact iterate_fixed_from (p.vDry_fixed hf) m

lemma iterate_wet_from_ge {f V : ℝ} (hf : p.fDown ≤ f) (hV : p.v₁ ≤ V) :
    ∀ n, 1 ≤ n → (p.step f)^[n] V = p.vWet f := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Function.iterate_add_apply, Function.iterate_one]
  have h1 : p.step f V = p.vWet f := by
    unfold step vWet; rw [p.recycle_of_ge hV]
  rw [h1]
  exact iterate_fixed_from (p.vWet_fixed hf) m

/-- PROVED. **Self-sustaining dry basin below `V*(f)`:** under `StrongFeedback` and
`f ∈ (fDown, fUp)`, every starting cover `V < V*(f)` collapses in finitely many steps to
the dry equilibrium `V_dry(f) = f` and remains there forever. -/
theorem below_crit_collapse (hs : p.StrongFeedback) {f V : ℝ}
    (h1 : p.fDown < f) (h2 : f < p.fUp) (hV : V < p.vCrit f) :
    ∃ N : ℕ, ∀ n, N ≤ n → (p.step f)^[n] V = p.vDry f := by
  have hm : 1 < p.slope := p.strongFeedback_iff_one_lt_slope.mp hs
  have hmem := p.vCrit_mem hs h1 h2
  have hstep_ind : ∀ k : ℕ,
      (p.step f)^[k] V ≤ p.v₀ ∨ p.vCrit f - (p.step f)^[k] V = p.slope ^ k * (p.vCrit f - V) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hle | heq
      · left; rw [p.step_of_le hle]; exact h2.le
      · by_cases hk0 : (p.step f)^[k] V ≤ p.v₀
        · left; rw [p.step_of_le hk0]; exact h2.le
        · right
          push Not at hk0
          have hklt : (p.step f)^[k] V < p.vCrit f := by
            have hpos : 0 < p.slope ^ k * (p.vCrit f - V) :=
              mul_pos (pow_pos (by linarith) k) (by linarith)
            linarith
          have hexp := p.step_sub_vCrit_on_ramp hs h1 h2 hk0.le (hklt.le.trans hmem.2.le)
          calc p.vCrit f - p.step f ((p.step f)^[k] V)
              = p.slope * (p.vCrit f - (p.step f)^[k] V) := by linarith
            _ = p.slope * (p.slope ^ k * (p.vCrit f - V)) := by rw [heq]
            _ = p.slope ^ (k + 1) * (p.vCrit f - V) := by rw [pow_succ']; ring
  -- Choose k large enough that slope^k * (vCrit - V) > vCrit - v₀
  have hinv_lt : (1 / p.slope) < 1 := by rw [div_lt_one (by linarith)]; exact hm
  have hε : 0 < (p.vCrit f - V) / (p.vCrit f - p.v₀) :=
    div_pos (by linarith) (by linarith [hmem.1])
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hinv_lt
  have hle_k : (p.step f)^[k] V ≤ p.v₀ := by
    rcases hstep_ind k with hle | heq
    · exact hle
    · have hpow_pos : 0 < p.slope ^ k := pow_pos (by linarith) k
      have h1div : (1 / p.slope) ^ k = 1 / (p.slope ^ k) := by rw [one_div_pow]
      rw [h1div, div_lt_div_iff₀ hpow_pos (by linarith [hmem.1])] at hk
      linarith
  refine ⟨k + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + (k + 1) = (m + 1) + k by omega, Function.iterate_add_apply]
  exact p.iterate_dry_from_le h2.le hle_k (m + 1) (by omega)

/-- PROVED. **Recovery above `V*(f)`:** under `StrongFeedback` and `f ∈ (fDown, fUp)`, every
starting cover `V > V*(f)` recovers in finitely many steps to the wet equilibrium
`V_wet(f) = f + β` and remains there forever. -/
theorem above_crit_recovery (hs : p.StrongFeedback) {f V : ℝ}
    (h1 : p.fDown < f) (h2 : f < p.fUp) (hV : p.vCrit f < V) :
    ∃ N : ℕ, ∀ n, N ≤ n → (p.step f)^[n] V = p.vWet f := by
  have hm : 1 < p.slope := p.strongFeedback_iff_one_lt_slope.mp hs
  have hmem := p.vCrit_mem hs h1 h2
  have hstep_ind : ∀ k : ℕ,
      p.v₁ ≤ (p.step f)^[k] V ∨ (p.step f)^[k] V - p.vCrit f = p.slope ^ k * (V - p.vCrit f) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hge | heq
      · left; rw [p.step_of_ge hge]; unfold fDown at h1; linarith
      · by_cases hk1 : p.v₁ ≤ (p.step f)^[k] V
        · left; rw [p.step_of_ge hk1]; unfold fDown at h1; linarith
        · right
          push Not at hk1
          have hkgt : p.vCrit f < (p.step f)^[k] V := by
            have hpos : 0 < p.slope ^ k * (V - p.vCrit f) :=
              mul_pos (pow_pos (by linarith) k) (by linarith)
            linarith
          have hexp := p.step_sub_vCrit_on_ramp hs h1 h2 (hmem.1.le.trans hkgt.le) hk1.le
          calc p.step f ((p.step f)^[k] V) - p.vCrit f
              = p.slope * ((p.step f)^[k] V - p.vCrit f) := hexp
            _ = p.slope * (p.slope ^ k * (V - p.vCrit f)) := by rw [heq]
            _ = p.slope ^ (k + 1) * (V - p.vCrit f) := by rw [pow_succ']; ring
  have hinv_lt : (1 / p.slope) < 1 := by rw [div_lt_one (by linarith)]; exact hm
  have hε : 0 < (V - p.vCrit f) / (p.v₁ - p.vCrit f) :=
    div_pos (by linarith) (by linarith [hmem.2])
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hinv_lt
  have hge_k : p.v₁ ≤ (p.step f)^[k] V := by
    rcases hstep_ind k with hge | heq
    · exact hge
    · have hpow_pos : 0 < p.slope ^ k := pow_pos (by linarith) k
      have h1div : (1 / p.slope) ^ k = 1 / (p.slope ^ k) := by rw [one_div_pow]
      rw [h1div, div_lt_div_iff₀ hpow_pos (by linarith [hmem.2])] at hk
      linarith
  refine ⟨k + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + (k + 1) = (m + 1) + k by omega, Function.iterate_add_apply]
  exact p.iterate_wet_from_ge h1.le hge_k (m + 1) (by omega)

/-! ### Target 2b: Tipping past `fDown`/`fUp` and Hysteresis -/

/-- PROVED. Below the lower tipping point (`f_shock < fDown`), EVERY starting cover `V`
collapses in finitely many steps to `V_dry(f_shock) = f_shock < v₀`. -/
theorem shock_collapses_all (hs : p.StrongFeedback) {f_shock : ℝ}
    (hf : f_shock < p.fDown) (V : ℝ) :
    ∃ N : ℕ, ∀ n, N ≤ n → (p.step f_shock)^[n] V = p.vDry f_shock := by
  have hgap : 0 < p.fDown - f_shock := by linarith
  have hfUp : f_shock < p.fUp := lt_trans hf (p.fDown_lt_fUp_iff.mpr hs)
  have hstep_lt_v1 : ∀ u, p.step f_shock u < p.v₁ := by
    intro u
    unfold step
    have hb := (p.recycle_bounds u).2
    unfold fDown at hf
    linarith
  -- From any u ≤ v₁, either u ≤ v₀ or step drops u by at least (fDown - f_shock)
  have hdrop : ∀ u, p.v₀ ≤ u → u ≤ p.v₁ → p.step f_shock u ≤ u - (p.fDown - f_shock) := by
    intro u hu0 hu1
    unfold step fDown
    rw [p.recycle_of_mem hu0 hu1]
    unfold slope StrongFeedback at *
    have hw : 0 < p.v₁ - p.v₀ := by linarith [p.hv]
    have hmul : (p.β / (p.v₁ - p.v₀) - 1) * (u - p.v₀) ≤ (p.β / (p.v₁ - p.v₀) - 1) * (p.v₁ - p.v₀) := by
      apply mul_le_mul_of_nonneg_left (by linarith)
      rw [sub_nonneg, one_le_div hw]; linarith
    have hid : (p.β / (p.v₁ - p.v₀) - 1) * (p.v₁ - p.v₀) = p.β - (p.v₁ - p.v₀) := by
      field_simp [hw.ne']
    rw [hid] at hmul
    linarith
  -- Starting from V₁ = step f_shock V < v₁, induction shows either ≤ v₀ or drops by k * gap
  set V₁ := p.step f_shock V
  have hV1 : V₁ < p.v₁ := hstep_lt_v1 V
  have hind : ∀ k : ℕ,
      (p.step f_shock)^[k] V₁ ≤ p.v₀ ∨
        ((p.step f_shock)^[k] V₁ ≤ V₁ - (k : ℝ) * (p.fDown - f_shock) ∧
          (p.step f_shock)^[k] V₁ ≤ p.v₁) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨by simp, hV1.le⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hle | ⟨hle, hv1⟩
      · left; rw [p.step_of_le hle]; exact hfUp.le
      · by_cases hk0 : (p.step f_shock)^[k] V₁ ≤ p.v₀
        · left; rw [p.step_of_le hk0]; exact hfUp.le
        · right
          push Not at hk0
          have hd := hdrop _ hk0.le hv1
          refine ⟨?_, (hstep_lt_v1 _).le⟩
          push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((V₁ - p.v₀) / (p.fDown - f_shock))
  have hle_k : (p.step f_shock)^[k] V₁ ≤ p.v₀ := by
    rcases hind k with hle | ⟨hle, _⟩
    · exact hle
    · rw [div_lt_iff₀ hgap] at hk; linarith
  refine ⟨k + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + (k + 2) = (m + 1) + k + 1 by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
  exact p.iterate_dry_from_le hfUp.le hle_k (m + 1) (by omega)

/-- PROVED. Above the upper tipping point (`fUp < f_push`), EVERY starting cover `V`
recovers in finitely many steps to `V_wet(f_push) = f_push + β > v₁`. -/
theorem push_recovers_all (hs : p.StrongFeedback) {f_push : ℝ}
    (hf : p.fUp < f_push) (V : ℝ) :
    ∃ N : ℕ, ∀ n, N ≤ n → (p.step f_push)^[n] V = p.vWet f_push := by
  have hgap : 0 < f_push - p.fUp := by linarith
  have hfDown : p.fDown < f_push := lt_trans (p.fDown_lt_fUp_iff.mpr hs) hf
  have hstep_gt_v0 : ∀ u, p.v₀ < p.step f_push u := by
    intro u
    unfold step
    have hb := (p.recycle_bounds u).1
    unfold fUp at hf
    linarith
  have hlift : ∀ u, p.v₀ ≤ u → u ≤ p.v₁ → u + (f_push - p.fUp) ≤ p.step f_push u := by
    intro u hu0 hu1
    unfold step fUp
    rw [p.recycle_of_mem hu0 hu1]
    unfold slope StrongFeedback at *
    have hw : 0 < p.v₁ - p.v₀ := by linarith [p.hv]
    have hmul : 0 ≤ (p.β / (p.v₁ - p.v₀) - 1) * (u - p.v₀) := by
      apply mul_nonneg _ (by linarith)
      rw [sub_nonneg, one_le_div hw]; linarith
    linarith
  set V₁ := p.step f_push V
  have hV1 : p.v₀ < V₁ := hstep_gt_v0 V
  have hind : ∀ k : ℕ,
      p.v₁ ≤ (p.step f_push)^[k] V₁ ∨
        (V₁ + (k : ℝ) * (f_push - p.fUp) ≤ (p.step f_push)^[k] V₁ ∧
          p.v₀ ≤ (p.step f_push)^[k] V₁) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨by simp, hV1.le⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hge | ⟨hge, hv0⟩
      · left; rw [p.step_of_ge hge]; unfold fDown at hfDown; linarith
      · by_cases hk1 : p.v₁ ≤ (p.step f_push)^[k] V₁
        · left; rw [p.step_of_ge hk1]; unfold fDown at hfDown; linarith
        · right
          push Not at hk1
          have hl := hlift _ hv0 hk1.le
          refine ⟨?_, (hstep_gt_v0 _).le⟩
          push_cast; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((p.v₁ - V₁) / (f_push - p.fUp))
  have hge_k : p.v₁ ≤ (p.step f_push)^[k] V₁ := by
    rcases hind k with hge | ⟨hge, _⟩
    · exact hge
    · rw [div_lt_iff₀ hgap] at hk; linarith
  refine ⟨k + 2, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + (k + 2) = (m + 1) + k + 1 by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
  exact p.iterate_wet_from_ge hfDown.le hge_k (m + 1) (by omega)

/-- PROVED (cf. Scheffer et al. 2001; Brovkin et al. 1998).
**Hysteresis (restoring the original forcing does not restore `V`):**
Starting at `f₀ ∈ (fDown, fUp)` where `V_wet(f₀)` is a fixed point of `step p f₀`, a temporary
forcing drop to `f_shock < fDown` drives the cover to `V_dry(f_shock)` (in finitely many steps);
restoring the original forcing `f₀` then sends cover to `V_dry(f₀)` and holds it there for every
subsequent step `n ≥ 1`, permanently `β > 0` below `V_wet(f₀)`. -/
theorem hysteresis_no_recovery (hs : p.StrongFeedback) {f₀ f_shock : ℝ}
    (h1 : p.fDown < f₀) (h2 : f₀ < p.fUp) (hshock : f_shock < p.fDown) :
    p.step f₀ (p.vWet f₀) = p.vWet f₀ ∧
    ∃ N : ℕ, ∀ n_shock, N ≤ n_shock → ∀ n_after, 1 ≤ n_after →
      let V_after_shock := (p.step f_shock)^[n_shock] (p.vWet f₀)
      (p.step f₀)^[n_after] V_after_shock = p.vDry f₀ ∧
      p.vDry f₀ < p.vWet f₀ ∧
      p.vWet f₀ - p.vDry f₀ = p.β := by
  refine ⟨p.vWet_fixed h1.le, ?_⟩
  obtain ⟨N, hN⟩ := p.shock_collapses_all hs hshock (p.vWet f₀)
  refine ⟨N, fun n_shock hn_shock n_after hn_after => ?_⟩
  dsimp only
  rw [hN n_shock hn_shock]
  have hle : p.vDry f_shock ≤ p.v₀ := by
    unfold vDry; exact (lt_trans hshock (p.fDown_lt_fUp_iff.mpr hs)).le
  refine ⟨p.iterate_dry_from_le h2.le hle n_after hn_after, ?_, ?_⟩
  · unfold vDry vWet; linarith [p.hβ]
  · unfold vDry vWet; ring

/-- PROVED (cf. Scheffer et al. 2001; Brovkin et al. 1998).
**Closing the hysteresis loop (sufficiency):** from `V_dry(f₀)` with `fDown < f₀`, pushing
forcing above `fUp = v₀` to `f_push > fUp` for finitely many steps and then returning forcing
to `f₀` suffices to restore and retain `V_wet(f₀)`. -/
theorem hysteresis_loop_recovery (hs : p.StrongFeedback) {f₀ f_push : ℝ}
    (h1 : p.fDown < f₀) (hpush : p.fUp < f_push) :
    ∃ N : ℕ, ∀ n_push, N ≤ n_push → ∀ n_after, 1 ≤ n_after →
      let V_after_push := (p.step f_push)^[n_push] (p.vDry f₀)
      (p.step f₀)^[n_after] V_after_push = p.vWet f₀ := by
  obtain ⟨N, hN⟩ := p.push_recovers_all hs hpush (p.vDry f₀)
  refine ⟨N, fun n_push hn_push n_after hn_after => ?_⟩
  dsimp only
  rw [hN n_push hn_push]
  have hge : p.v₁ ≤ p.vWet f_push := by
    unfold vWet
    have := lt_trans (p.fDown_lt_fUp_iff.mpr hs) hpush
    unfold fDown at this; linarith
  exact p.iterate_wet_from_ge h1.le hge n_after hn_after

/-- PROVED. **Weak-feedback converse (no bistability when `β < v₁ - v₀`):**
when the recycling slope is strictly below `1`, `step p f` has at most one fixed point at every
forcing `f`. -/
theorem no_bistability_of_weak_feedback (hw : p.β < p.v₁ - p.v₀) (f : ℝ) :
    ∀ u v, p.step f u = u → p.step f v = v → u = v := by
  have hd : 0 < p.v₁ - p.v₀ := by linarith [p.hv]
  have hlip : ∀ x y, x ≤ y → p.recycle y - p.recycle x ≤ p.slope * (y - x) := by
    intro x y hxy
    have hclip : ∀ a b : ℝ, a ≤ b →
        min (1 : ℝ) (max 0 b) - min (1 : ℝ) (max 0 a) ≤ b - a := by
      intro a b hab
      rcases le_or_gt a 0 with ha0 | ha0 <;> rcases le_or_gt b 0 with hb0 | hb0
      · rw [max_eq_left ha0, max_eq_left hb0, min_eq_right zero_le_one]; linarith
      · rw [max_eq_left ha0, max_eq_right hb0.le, min_eq_right zero_le_one, sub_zero]
        exact (min_le_right 1 b).trans (by linarith)
      · linarith
      · rw [max_eq_right ha0.le, max_eq_right hb0.le]
        rcases le_or_gt a 1 with ha1 | ha1 <;> rcases le_or_gt b 1 with hb1 | hb1
        · rw [min_eq_right ha1, min_eq_right hb1]
        · rw [min_eq_right ha1, min_eq_left hb1.le]; linarith
        · linarith
        · rw [min_eq_left ha1.le, min_eq_left hb1.le]; linarith
    have hq : (x - p.v₀) / (p.v₁ - p.v₀) ≤ (y - p.v₀) / (p.v₁ - p.v₀) :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    have hc := hclip _ _ hq
    unfold recycle slope
    have hdiff : (y - p.v₀) / (p.v₁ - p.v₀) - (x - p.v₀) / (p.v₁ - p.v₀) =
        (y - x) / (p.v₁ - p.v₀) := by ring
    rw [hdiff] at hc
    have := mul_le_mul_of_nonneg_left hc p.hβ.le
    linarith [show p.β * ((y - x) / (p.v₁ - p.v₀)) = p.β / (p.v₁ - p.v₀) * (y - x) by ring]
  have hm : p.slope < 1 := by unfold slope; rw [div_lt_one hd]; exact hw
  intro u v hu hv
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hlip u v hlt.le
    unfold step at hu hv
    have : v - u = p.recycle v - p.recycle u := by linarith
    nlinarith
  · have h1 := hlip v u hgt.le
    unfold step at hu hv
    have : u - v = p.recycle u - p.recycle v := by linarith
    nlinarith

/-! ### Coupling `TrophicChain` and `DryingFeedback`: removal order decides the final basin -/

/-- DEFINITION. Effective forcing as background moisture `f_base` minus grazing drawdown
proportional to equilibrium grazing rate `α * τ(R)` from `TrophicChain`. -/
def regimeForcing (tp : TrophicChain.Params) (f_base α : ℝ) (R : Regime) : ℝ :=
  f_base - α * tp.grazingRate (tp.eqHm R) (tp.eqHM R)

/-- PROVED. **Order decides the final attractor when drying feedback is coupled to the
trophic chain:** suppose `α > 0`, `StrongFeedback` holds, the intact forcing exceeds `fDown`,
the both-removed forcing lies in `(fDown, fUp)`, and the intermediate predator-removed forcing
dips below `fDown` (`regimeForcing .predRemoved < fDown`). Then:
1. Removing predators first (`intact → predRemoved → bothRemoved`) collapses cover onto the
   dry branch, and subsequent megaherbivore removal leaves cover permanently trapped at
   `V_dry(f_both)`.
2. Removing megaherbivores first (`intact → megaRemoved → bothRemoved`) raises forcing strictly
   above `f_intact > fDown`, keeping cover on the wet branch at every step, so subsequent
   predator removal lands permanently at `V_wet(f_both) = V_dry(f_both) + β > V_dry(f_both)`. -/
theorem removal_order_decides_basin (hs : p.StrongFeedback)
    (tp : TrophicChain.Params) {f_base α : ℝ} (hα : 0 < α)
    (hf_int : p.fDown < regimeForcing tp f_base α .intact)
    (hf_both_lo : p.fDown < regimeForcing tp f_base α .bothRemoved)
    (hf_both_hi : regimeForcing tp f_base α .bothRemoved < p.fUp)
    (hf_noP : regimeForcing tp f_base α .predRemoved < p.fDown) :
    let f₀ := regimeForcing tp f_base α .intact
    let f_noP := regimeForcing tp f_base α .predRemoved
    let f_noM := regimeForcing tp f_base α .megaRemoved
    let f_both := regimeForcing tp f_base α .bothRemoved
    -- (1) Predators first: after sufficient duration in predRemoved, moving to bothRemoved stays dry
    (∃ N : ℕ, ∀ n₁, N ≤ n₁ → ∀ n₂, 1 ≤ n₂ →
      (p.step f_both)^[n₂] ((p.step f_noP)^[n₁] (p.vWet f₀)) = p.vDry f_both) ∧
    -- (2) Megaherbivores first: stays strictly on the wet branch through megaRemoved and bothRemoved
    (∀ n₁ n₂, 1 ≤ n₁ → 1 ≤ n₂ →
      (p.step f_both)^[n₂] ((p.step f_noM)^[n₁] (p.vWet f₀)) = p.vWet f_both) ∧
    -- (3) The two orders terminate in distinct attractors separated by β > 0
    p.vDry f_both < p.vWet f_both := by
  intro f₀ f_noP f_noM f_both
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, hN⟩ := p.shock_collapses_all hs hf_noP (p.vWet f₀)
    refine ⟨N, fun n₁ hn₁ n₂ hn₂ => ?_⟩
    rw [hN n₁ hn₁]
    have hle : p.vDry f_noP ≤ p.v₀ := by
      unfold vDry; exact (lt_trans hf_noP (p.fDown_lt_fUp_iff.mpr hs)).le
    exact p.iterate_dry_from_le hf_both_hi.le hle n₂ hn₂
  · intro n₁ n₂ hn₁ hn₂
    -- First show f_intact < f_noM, so fDown < f_noM and vWet f₀ ≥ v₁
    have hgraz_drop : tp.grazingRate (tp.eqHm .megaRemoved) (tp.eqHM .megaRemoved) <
        tp.grazingRate (tp.eqHm .intact) (tp.eqHM .intact) := by
      unfold TrophicChain.Params.grazingRate TrophicChain.Params.eqHm TrophicChain.Params.eqHM
      have : 0 < tp.g_M * tp.K_M := mul_pos tp.hg_M tp.hK_M
      linarith
    have hf_noM : f₀ < f_noM := by
      dsimp only [f₀, f_noM, regimeForcing]
      have := mul_lt_mul_of_pos_left hgraz_drop hα
      linarith
    have hge0 : p.v₁ ≤ p.vWet f₀ := by
      unfold vWet fDown at *; linarith
    have hstep1 : (p.step f_noM)^[n₁] (p.vWet f₀) = p.vWet f_noM :=
      p.iterate_wet_from_ge (lt_trans hf_int hf_noM).le hge0 n₁ hn₁
    rw [hstep1]
    have hge1 : p.v₁ ≤ p.vWet f_noM := by
      unfold vWet fDown at *; linarith
    exact p.iterate_wet_from_ge hf_both_lo.le hge1 n₂ hn₂
  · unfold vDry vWet; linarith [p.hβ]

end RecyclingParams

end

end Anthro.Ecology.TrophicAnchor.DryingFeedback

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
