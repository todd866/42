/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Foraging.IdealFree
import Anthro.PoliticalEconomy.ChannelSaturation
import Anthro.Ecology.TrophicAnchor.DryingFeedback
import Mathlib.Tactic

/-!
# Landscape of fear as dimensional structure: spatial load spreading and local drying thresholds

Formalises the non-consumptive (behavioural/spatial) role of apex predators across a `k`-patch
landscape (cf. Brown, Laundré & Gurung 1999, *Journal of Mammalogy* 80(2):385–399, doi
`10.2307/1383287`; Laundré, Hernández & Ripple 2010, *The Open Ecology Journal* 3:1–7, doi
`10.2174/1874213001003030001`).

## Spine and reuse

* Reuses `Anthro.Foraging.IdealFree.inputMatching` and `inputMatching_sum` for herbivore
  allocation across `k` patches at fixed total density `H`.
* Reuses `Unification.Anthro.PoliticalEconomy.ChannelSaturation.overflowRate`,
  `overflowRate_eq_zero_of_le`, and `overflowRate_eq_sub` (anchored on `Unification.Landauer` in
  `whole`) to express local patch overloading as channel saturation when grazing load concentrates
  into a preferred spatial channel.
* Couples directly to `Anthro.Ecology.TrophicAnchor.DryingFeedback` (`RecyclingParams`,
  `StrongFeedback`, `fDown`, `vWet_fixed`, `shock_collapses_all`).

## Main results

* `total_herbivore_density_constant` (PROVED): both the risk-spread allocation `fearUse` and the
  predator-free allocation `predatorFreeUse` sum to the exact same total herbivore density `H`.
* `removing_predators_concentrates_top_patch` (PROVED): when predation risk peaks on the top patch
  `top` and is strictly lower on at least one refuge patch, removing predators strictly increases
  herbivore density on `top` (`fearUse top < predatorFreeUse top`) with total density `H` held
  constant.
* `fear_removal_crosses_local_drying_threshold` (PROVED): whenever the top patch's drying
  capacity `C = (f_base - fDown) / α_g` sits between `fearUse top` and `predatorFreeUse top`,
  removing predators pushes the top patch from zero local channel overflow and a persistent wet
  equilibrium (`vWet`) into strictly positive channel overflow and finite-time collapse to `vDry`
  (`DryingFeedback.shock_collapses_all`) — with zero increase in total herbivore density `H`.
* `exists_threshold_crossing_at_constant_density` (PROVED): for ANY multi-patch landscape with
  predation risk peaking strictly on `top`, ANY `StrongFeedback` drying parameters, and ANY
  `α_g > 0`, there exists a background moisture level `f_base` where removing predators triggers
  top-patch drying collapse at constant total herbivore density `H`.
* `uniform_spread_vs_concentration_channels` (PROVED): across `k ≥ 2` patches, spreading total
  herbivore load `H` evenly (`H / k` per patch) yields zero total overflow when `H / k ≤ C`,
  whereas concentrating the same `H` onto one patch when `C < H` yields strictly positive channel
  overflow `H - C`.
-/

namespace Anthro.Ecology.TrophicAnchor.LandscapeOfFear

open Finset BigOperators
open Anthro.Foraging.IdealFree
open Unification.Anthro.PoliticalEconomy.ChannelSaturation
open Anthro.Ecology.TrophicAnchor.DryingFeedback

noncomputable section

/-- DEFINITION. Multi-patch foraging landscape under predation risk: forage productivity `Q i > 0`,
predation-risk discount factor `risk i > 0` (higher `risk i` lowers effective patch attractiveness
`Q i / risk i`), constant total herbivore density `H > 0`, and a distinguished top patch `top`. -/
structure FearLandscape (ι : Type*) [Fintype ι] [Nonempty ι] where
  Q : ι → ℝ
  risk : ι → ℝ
  H : ℝ
  top : ι
  hQ : ∀ i, 0 < Q i
  hrisk : ∀ i, 0 < risk i
  hH : 0 < H

namespace FearLandscape

variable {ι : Type*} [Fintype ι] [Nonempty ι] (L : FearLandscape ι)

/-- DEFINITION. Risk-discounted patch attractiveness `Q i / risk i` under intact predators. -/
def fearWeight (i : ι) : ℝ := L.Q i / L.risk i

lemma fearWeight_pos (i : ι) : 0 < L.fearWeight i :=
  div_pos (L.hQ i) (L.hrisk i)

/-- DEFINITION. Spatial herbivore distribution with predators present (landscape of fear):
Ideal Free input matching on risk-discounted patch attractiveness `Q i / risk i`. -/
def fearUse : ι → ℝ := inputMatching L.fearWeight L.H

/-- DEFINITION. Spatial herbivore distribution after predator removal:
Ideal Free input matching on raw forage quality `Q i`. -/
def predatorFreeUse : ι → ℝ := inputMatching L.Q L.H

/-- PROVED. **Constant total herbivore density:** both the landscape-of-fear allocation and the
predator-free allocation sum to the exact same total herbivore density `L.H`. -/
theorem total_herbivore_density_constant :
    (∑ i, L.fearUse i) = L.H ∧ (∑ i, L.predatorFreeUse i) = L.H :=
  ⟨inputMatching_sum L.fearWeight_pos L.H, inputMatching_sum L.hQ L.H⟩

/-- PROVED. **Removing predators concentrates herbivore use on the top patch at constant total
density:** if predation risk is maximal on `L.top` (`∀ j, risk j ≤ risk top`) and strictly lower
on at least one refuge patch (`∃ j, risk j < risk top`), then local herbivore density on `L.top`
strictly rises when predators are removed (`fearUse top < predatorFreeUse top`). -/
theorem removing_predators_concentrates_top_patch
    (hmax : ∀ j, L.risk j ≤ L.risk L.top)
    (hrefuge : ∃ j, L.risk j < L.risk L.top) :
    L.fearUse L.top < L.predatorFreeUse L.top := by
  unfold fearUse predatorFreeUse inputMatching fearWeight
  have hsumQ : 0 < ∑ j, L.Q j := sum_pos (fun j _ => L.hQ j) univ_nonempty
  have hsumW : 0 < ∑ j, L.Q j / L.risk j :=
    sum_pos (fun j _ => div_pos (L.hQ j) (L.hrisk j)) univ_nonempty
  have hrtop : 0 < L.risk L.top := L.hrisk L.top
  have hscaled : ∑ j, L.Q j < L.risk L.top * ∑ j, L.Q j / L.risk j := by
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro j _
      have hdiv : 1 ≤ L.risk L.top / L.risk j := (one_le_div (L.hrisk j)).mpr (hmax j)
      have hmul : L.Q j * 1 ≤ L.Q j * (L.risk L.top / L.risk j) :=
        mul_le_mul_of_nonneg_left hdiv (L.hQ j).le
      have heq : L.risk L.top * (L.Q j / L.risk j) = L.Q j * (L.risk L.top / L.risk j) := by ring
      linarith
    · obtain ⟨j₀, hj₀⟩ := hrefuge
      refine ⟨j₀, Finset.mem_univ j₀, ?_⟩
      have hdiv : 1 < L.risk L.top / L.risk j₀ := (one_lt_div (L.hrisk j₀)).mpr hj₀
      have hmul : L.Q j₀ * 1 < L.Q j₀ * (L.risk L.top / L.risk j₀) :=
        mul_lt_mul_of_pos_left hdiv (L.hQ j₀)
      have heq : L.risk L.top * (L.Q j₀ / L.risk j₀) = L.Q j₀ * (L.risk L.top / L.risk j₀) := by ring
      linarith
  have hnum : 0 < L.H * L.Q L.top := mul_pos L.hH (L.hQ L.top)
  have hlhs : L.H * (L.Q L.top / L.risk L.top) / ∑ j, L.Q j / L.risk j =
      (L.H * L.Q L.top) / (L.risk L.top * ∑ j, L.Q j / L.risk j) := by
    field_simp [hrtop.ne', hsumW.ne']
  rw [hlhs]
  exact div_lt_div_of_pos_left hnum hsumQ hscaled

end FearLandscape

/-- DEFINITION. Local effective moisture forcing on a patch with background moisture `f_base`,
per-unit grazing drawdown `α_g`, and local herbivore density `h`: `f_base - α_g * h`. -/
def patchForcing (f_base α_g h : ℝ) : ℝ := f_base - α_g * h

/-- DEFINITION. Local patch drying capacity: maximum herbivore density sustainable on a patch
before local forcing drops below `p.fDown`, namely `(f_base - p.fDown) / α_g`. -/
def patchDryingCapacity (p : RecyclingParams) (f_base α_g : ℝ) : ℝ :=
  (f_base - p.fDown) / α_g

/-- PROVED. **Predator removal pushes the top patch past a drying threshold at constant total
herbivore density:** coupled to `DryingFeedback` (`StrongFeedback`) and
`ChannelSaturation.overflowRate`, if `α_g > 0`, predation risk peaks strictly on `L.top`, and the
top patch's drying capacity `C = patchDryingCapacity p f_base α_g` satisfies
`L.fearUse L.top < C ∧ C < L.predatorFreeUse L.top`, then:
1. Total herbivore density `L.H` is identical in both regimes.
2. With predators present, the top patch has zero local channel overflow (`overflowRate = 0`),
   its forcing stays strictly above `p.fDown`, and its wet equilibrium `vWet` persists.
3. With predators removed, the top patch incurs strictly positive channel overflow, its forcing
   drops strictly below `p.fDown`, and EVERY starting cover collapses in finitely many steps to
   `vDry`. -/
theorem fear_removal_crosses_local_drying_threshold {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : FearLandscape ι) (p : RecyclingParams) (hs : p.StrongFeedback)
    {f_base α_g : ℝ} (hα : 0 < α_g)
    (hband_lo : L.fearUse L.top < patchDryingCapacity p f_base α_g)
    (hband_hi : patchDryingCapacity p f_base α_g < L.predatorFreeUse L.top) :
    let C := patchDryingCapacity p f_base α_g
    let f_fear := patchForcing f_base α_g (L.fearUse L.top)
    let f_free := patchForcing f_base α_g (L.predatorFreeUse L.top)
    -- (1) Total herbivore density held constant
    (∑ i, L.fearUse i) = L.H ∧ (∑ i, L.predatorFreeUse i) = L.H ∧
    -- (2) With predators: zero local channel overflow and wet fixed point persists
    overflowRate (L.fearUse L.top) C = 0 ∧
    p.fDown < f_fear ∧
    p.step f_fear (p.vWet f_fear) = p.vWet f_fear ∧
    -- (3) Without predators: positive local channel overflow and finite-time drying collapse
    0 < overflowRate (L.predatorFreeUse L.top) C ∧
    f_free < p.fDown ∧
    ∀ V : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → (p.step f_free)^[n] V = p.vDry f_free := by
  intro C f_fear f_free
  have hconst := L.total_herbivore_density_constant
  have hffear : p.fDown < f_fear := by
    dsimp only [f_fear, patchForcing]
    have hmul : L.fearUse L.top * α_g < f_base - p.fDown := (lt_div_iff₀ hα).mp hband_lo
    linarith
  have hffree : f_free < p.fDown := by
    dsimp only [f_free, patchForcing]
    have hmul : f_base - p.fDown < L.predatorFreeUse L.top * α_g := (div_lt_iff₀ hα).mp hband_hi
    linarith
  refine ⟨hconst.1, hconst.2,
    overflowRate_eq_zero_of_le hband_lo.le,
    hffear,
    p.vWet_fixed hffear.le,
    (overflowRate_eq_sub hband_hi).2,
    hffree,
    fun V => p.shock_collapses_all hs hffree V⟩

/-- PROVED. **Existence of a constant-density drying threshold crossing on the top patch:**
for ANY multi-patch `FearLandscape` whose predation risk peaks strictly on `L.top`, ANY
`StrongFeedback` drying system `p`, and ANY grazing drawdown sensitivity `α_g > 0`, there EXISTS
a background moisture forcing `f_base` where total herbivore density `L.H` is unchanged across
regimes, yet removing predators pushes the top patch from zero channel overflow and a stable wet
equilibrium into positive channel overflow and finite-time collapse to `vDry`. -/
theorem exists_threshold_crossing_at_constant_density {ι : Type*} [Fintype ι] [Nonempty ι]
    (L : FearLandscape ι) (p : RecyclingParams) (hs : p.StrongFeedback)
    {α_g : ℝ} (hα : 0 < α_g)
    (hmax : ∀ j, L.risk j ≤ L.risk L.top)
    (hrefuge : ∃ j, L.risk j < L.risk L.top) :
    ∃ f_base : ℝ,
      let C := patchDryingCapacity p f_base α_g
      let f_fear := patchForcing f_base α_g (L.fearUse L.top)
      let f_free := patchForcing f_base α_g (L.predatorFreeUse L.top)
      (∑ i, L.fearUse i) = L.H ∧ (∑ i, L.predatorFreeUse i) = L.H ∧
      overflowRate (L.fearUse L.top) C = 0 ∧
      p.step f_fear (p.vWet f_fear) = p.vWet f_fear ∧
      0 < overflowRate (L.predatorFreeUse L.top) C ∧
      ∀ V : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → (p.step f_free)^[n] V = p.vDry f_free := by
  have hconc := L.removing_predators_concentrates_top_patch hmax hrefuge
  let mid : ℝ := (L.fearUse L.top + L.predatorFreeUse L.top) / 2
  let f_base : ℝ := p.fDown + α_g * mid
  have hC : patchDryingCapacity p f_base α_g = mid := by
    unfold patchDryingCapacity
    dsimp only [f_base]
    field_simp [hα.ne']
    ring
  have hlo : L.fearUse L.top < patchDryingCapacity p f_base α_g := by
    rw [hC]; dsimp only [mid]; linarith
  have hhi : patchDryingCapacity p f_base α_g < L.predatorFreeUse L.top := by
    rw [hC]; dsimp only [mid]; linarith
  have hmain := fear_removal_crosses_local_drying_threshold L p hs hα hlo hhi
  exact ⟨f_base, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.2.1,
    hmain.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2⟩

/-- PROVED. **Spatial spreading versus channel concentration across `k` patches:**
spreading total herbivore load `H` uniformly across `k` patches (`H / k` per patch) incurs
zero total overflow whenever per-patch capacity `C ≥ H / k`, whereas concentrating the exact same
total load `H` onto a single patch when `C < H` produces strictly positive overflow `H - C > 0`.
Directly connects spatial fear spreading to `ChannelSaturation.overflowRate`. -/
theorem uniform_spread_vs_concentration_channels {k : ℕ} {H C : ℝ}
    (hspread : H / (k : ℝ) ≤ C) (hconc : C < H) :
    (∑ _ : Fin k, overflowRate (H / (k : ℝ)) C) = 0 ∧
    overflowRate H C = H - C ∧ 0 < overflowRate H C := by
  have h0 : (∑ _ : Fin k, overflowRate (H / (k : ℝ)) C) = 0 := by
    refine Finset.sum_eq_zero fun _ _ => overflowRate_eq_zero_of_le hspread
  have h1 := overflowRate_eq_sub hconc
  exact ⟨h0, h1.1, h1.2⟩

/-- PROVED. For any `k ≥ 2` patches and any positive total herbivore load `H > 0`, there exists
a positive per-patch capacity `C` at which spreading `H` across `k` patches has zero overflow
while concentrating `H` into one patch overflows strictly. -/
theorem exists_capacity_spread_safe_concentrated_overflows {k : ℕ} (hk : 2 ≤ k) {H : ℝ}
    (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
      (∑ _ : Fin k, overflowRate (H / (k : ℝ)) C) = 0 ∧
      0 < overflowRate H C := by
  have hk_ge : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk_pos : 0 < (k : ℝ) := by linarith
  have hlt : H / (k : ℝ) < H := by
    rw [div_lt_iff₀ hk_pos]
    nlinarith
  let C : ℝ := (H / (k : ℝ) + H) / 2
  have hC_pos : 0 < C := by
    dsimp only [C]
    have hdiv_pos : 0 < H / (k : ℝ) := div_pos hH hk_pos
    linarith
  have hres := uniform_spread_vs_concentration_channels (k := k) (H := H) (C := C)
    (by dsimp only [C]; linarith) (by dsimp only [C]; linarith)
  exact ⟨C, hC_pos, hres.1, hres.2.2⟩

end

end Anthro.Ecology.TrophicAnchor.LandscapeOfFear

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
