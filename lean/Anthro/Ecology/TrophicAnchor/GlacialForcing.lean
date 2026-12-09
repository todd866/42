/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Ecology.TrophicAnchor.DryingFeedback
import Mathlib.Tactic

/-!
# Glacial radiative forcing decomposition: amplification, not causation

Additive radiative-forcing budget for glacial cooling:

  `F = F_orbital + F_ghg + F_ice + F_land`,

where `F_land` collects the land-cover (surface albedo, vegetation, and dust-source) share.
The results here are deliberately elementary, honest accounting bounds (labelled accordingly):

* `delta_totalForcing` (ILLUSTRATION, algebra): exact additive decomposition of a forcing shift.
* `land_only_change_eq`, `human_contribution_le_land_change` (PROVED): holding orbital, GHG, and
  ice-sheet forcings fixed, the change in total forcing equals the change in `F_land`, and its
  magnitude is bounded by `|ΔF_land|`.
* `amplified_land_bound` (PROVED): if a land-cover perturbation `ΔF_land` triggers secondary
  feedbacks bounded by `|ΔF_secondary| ≤ α * |ΔF_land|` (`α ≥ 0`), the total human-triggered
  forcing shift is bounded by `(1 + α) * |ΔF_land|`.
* `land_share_lt_one` (PROVED): when `F_land ≤ 0` (cooling relative to an interglacial
  baseline) and `F_orbital + F_ghg + F_ice < 0`, the land share `F_land / F_total` lies in
  `[0, 1)` — land-cover change alone cannot account for 100% of glacial forcing.
* `temp_share_eq_forcing_share` (PROVED): under linear climate sensitivity `ΔT = λ_c * ΔF`
  (`λ_c > 0`), the land-cover share of temperature change equals its forcing share, independent
  of `λ_c`.
* `drying_transition_forcing_drop` (PROVED): coupling to `DryingFeedback`, crossing from the wet
  branch `V_wet` to the dry branch `V_dry` (cover drop `β > 0`) at radiative sensitivity `s > 0`
  produces a land-forcing drop of `-s * β`.
* `lgm_kohler_split_witness` (ILLUSTRATION): arithmetic check on a representative LGM forcing
  split based on Köhler et al. (2010), confirming that the land-cover and dust terms are a
  minority share (`< 1/4` of total LGM cooling forcing).
-/

namespace Anthro.Ecology.TrophicAnchor.GlacialForcing

open Anthro.Ecology.TrophicAnchor.DryingFeedback

noncomputable section

/-- DEFINITION. Additive radiative forcing budget `F = F_orbital + F_ghg + F_ice + F_land`
(in `W m⁻²`, negative for cooling relative to an interglacial baseline). -/
structure ForcingBudget where
  orbital : ℝ
  ghg : ℝ
  ice : ℝ
  land : ℝ

/-- DEFINITION. Total radiative forcing `F_orbital + F_ghg + F_ice + F_land`. -/
def ForcingBudget.total (b : ForcingBudget) : ℝ :=
  b.orbital + b.ghg + b.ice + b.land

/-- DEFINITION. Non-land (exogenous / cryospheric / well-mixed GHG) forcing share
`F_orbital + F_ghg + F_ice`. -/
def ForcingBudget.nonLand (b : ForcingBudget) : ℝ :=
  b.orbital + b.ghg + b.ice

/-- DEFINITION. Total forcing decomposes as `nonLand + land`. -/
theorem ForcingBudget.total_eq_nonLand_add_land (b : ForcingBudget) :
    b.total = b.nonLand + b.land := by
  unfold total nonLand; ring

/-- ILLUSTRATION (algebra). Exact additive decomposition of a change between two forcing budgets. -/
theorem delta_totalForcing (b₁ b₂ : ForcingBudget) :
    b₂.total - b₁.total =
      (b₂.orbital - b₁.orbital) + (b₂.ghg - b₁.ghg) +
      (b₂.ice - b₁.ice) + (b₂.land - b₁.land) := by
  unfold ForcingBudget.total; ring

/-- PROVED. **Direct land-only forcing change:** if two forcing budgets share the same orbital,
GHG, and ice-sheet terms, the change in total forcing equals the change in the land term. -/
theorem land_only_change_eq {b₁ b₂ : ForcingBudget}
    (horb : b₂.orbital = b₁.orbital) (hghg : b₂.ghg = b₁.ghg) (hice : b₂.ice = b₁.ice) :
    b₂.total - b₁.total = b₂.land - b₁.land := by
  rw [delta_totalForcing, horb, hghg, hice]; ring

/-- PROVED. **Trivial but honest bound on the direct human contribution:** when a human
intervention acts solely through the land-cover (and dust) term (orbital, GHG, and ice terms
held fixed), the magnitude of the resulting forcing change is bounded by `|ΔF_land|` (with
equality), and if `|ΔF_land| ≤ B` then `|ΔF_total| ≤ B`. -/
theorem human_contribution_le_land_change {b₁ b₂ : ForcingBudget} {B : ℝ}
    (horb : b₂.orbital = b₁.orbital) (hghg : b₂.ghg = b₁.ghg) (hice : b₂.ice = b₁.ice)
    (hB : |b₂.land - b₁.land| ≤ B) :
    |b₂.total - b₁.total| ≤ |b₂.land - b₁.land| ∧ |b₂.total - b₁.total| ≤ B := by
  rw [land_only_change_eq horb hghg hice]
  exact ⟨le_rfl, hB⟩

/-- PROVED. **Bound with secondary feedback amplification:** if a land-cover shift `ΔF_land`
induces secondary changes in non-land terms bounded by `|ΔF_nonLand| ≤ α * |ΔF_land|` (`α ≥ 0`),
then the total forcing shift is bounded by `(1 + α) * |ΔF_land|`. -/
theorem amplified_land_bound {b₁ b₂ : ForcingBudget} {α : ℝ}
    (hsec : |b₂.nonLand - b₁.nonLand| ≤ α * |b₂.land - b₁.land|) :
    |b₂.total - b₁.total| ≤ (1 + α) * |b₂.land - b₁.land| := by
  have hsplit : b₂.total - b₁.total = (b₂.nonLand - b₁.nonLand) + (b₂.land - b₁.land) := by
    rw [ForcingBudget.total_eq_nonLand_add_land, ForcingBudget.total_eq_nonLand_add_land]; ring
  rw [hsplit]
  calc |(b₂.nonLand - b₁.nonLand) + (b₂.land - b₁.land)|
      ≤ |b₂.nonLand - b₁.nonLand| + |b₂.land - b₁.land| := abs_add_le _ _
    _ ≤ α * |b₂.land - b₁.land| + |b₂.land - b₁.land| := by linarith
    _ = (1 + α) * |b₂.land - b₁.land| := by ring

/-- PROVED. **Land-cover share lies strictly below 1 (amplification, not sole causation):**
for a glacial cooling budget in which `F_land ≤ 0` and the exogenous/cryospheric/GHG terms sum
to strictly negative cooling (`F_nonLand < 0`), the land-cover share `F_land / F_total` satisfies
`0 ≤ F_land / F_total < 1`. -/
theorem land_share_lt_one {b : ForcingBudget} (hland : b.land ≤ 0) (hnon : b.nonLand < 0) :
    0 ≤ b.land / b.total ∧ b.land / b.total < 1 := by
  have htot : b.total < 0 := by rw [b.total_eq_nonLand_add_land]; linarith
  constructor
  · exact div_nonneg_of_nonpos hland htot.le
  · rw [div_lt_one_of_neg htot, b.total_eq_nonLand_add_land]
    linarith

/-- PROVED. **Linear climate sensitivity cancels in the share:** under `ΔT = sens * ΔF` with
`sens > 0`, the land-cover share of equilibrium cooling equals the land-cover share of radiative
forcing, independent of `sens`. -/
theorem temp_share_eq_forcing_share {sens : ℝ} (hsens : 0 < sens) {b : ForcingBudget}
    (htot : b.total ≠ 0) :
    (sens * b.land) / (sens * b.total) = b.land / b.total := by
  field_simp [hsens.ne', htot]

/-- PROVED. **Coupling to `DryingFeedback`:** when an ecosystem shifts from the wet equilibrium
`V_wet(f₀)` to the dry equilibrium `V_dry(f₀)` (a cover drop of `β > 0`) and land-cover
radiative forcing shifts linearly with cover sensitivity `s > 0` (`F_land(V) = F₀ + s * (V - V_wet)`),
crossing the drying threshold contributes a land-forcing change of exactly `-s * β`. -/
theorem drying_transition_forcing_drop (p : RecyclingParams) (b_wet : ForcingBudget)
    (f₀ s : ℝ) (hs : 0 < s) :
    let b_dry : ForcingBudget :=
      { b_wet with land := b_wet.land - s * (p.vWet f₀ - p.vDry f₀) }
    b_dry.total - b_wet.total = -(s * p.β) ∧
    |b_dry.total - b_wet.total| = s * p.β := by
  intro b_dry
  have hdiff : p.vWet f₀ - p.vDry f₀ = p.β := by
    unfold RecyclingParams.vWet RecyclingParams.vDry; ring
  have hchg : b_dry.total - b_wet.total = -(s * p.β) := by
    rw [land_only_change_eq (b₁ := b_wet) (b₂ := b_dry) rfl rfl rfl]
    dsimp only [b_dry]
    rw [hdiff]; ring
  refine ⟨hchg, ?_⟩
  rw [hchg, abs_neg, abs_of_pos (mul_pos hs p.hβ)]

/-- ILLUSTRATION. Representative LGM radiative-forcing split (following Köhler et al. 2010,
Quaternary Science Reviews 29:129–145, doi `10.1016/j.quascirev.2009.09.026`, mid-range
estimates in `W m⁻²`): orbital `0`, GHG `-2.8`, land ice `-3.2`, vegetation + direct dust
`-1.3` (total `-7.3 W m⁻²`). The land + dust share is strictly less than `1/4` of total LGM
cooling forcing. -/
theorem lgm_kohler_split_witness :
    let b : ForcingBudget := ⟨0, -2.8, -3.2, -1.3⟩
    b.total = -7.3 ∧ 0 < b.land / b.total ∧ b.land / b.total < 1 / 4 := by
  dsimp only [ForcingBudget.total]
  norm_num

end

end Anthro.Ecology.TrophicAnchor.GlacialForcing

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
