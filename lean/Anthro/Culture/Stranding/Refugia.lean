/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Foraging.IdealFree
import Anthro.Culture.Ratchet
import Anthro.Culture.Stranding.Threshold

/-!
# Ecological Refugia and Regional Divergence

Target 4 of the coastal network contraction module (`Anthro.Culture.Stranding`).
In a two-region system sharing the **same** individual `LearningAbility`, a productive
ecological refuge (such as perennial south-east Australian wetlands supporting eel
aquaculture, or a connected maritime corridor such as Torres Strait) maintains high
economic intensity and high-skill technologies while a degraded, low-yield interior
contracts.

## Model (DEFINITION)

* `RegionEcology`: a region's positive ecological yield `yield > 0` and network
  connectivity `conn > 0`.
* Both regions share a single `L : LearningAbility` — never different abilities.
* Also bridges to `Anthro.Foraging.IdealFree`: when a population `N > 0` distributes
  across a refuge (`0 : Fin 2`) and an interior (`1 : Fin 2`) by input matching
  (`IdealFree.inputMatching Q N`), the regional equilibrium skill gap is set purely by the
  yield ratio `Q 0 / Q 1`.

## Main results (PROVED unless marked)

* `refuge_exceeds_interior_constant_learningAbility`: under any `NetworkLaw` and the same
  `L : LearningAbility`, when `interior` is no higher than `refuge` in either yield or
  connectivity and strictly lower in at least one, `refuge` attains strictly higher
  equilibrium skill.
* `two_region_tech_divergence_constant_learningAbility`: for any technology threshold
  straddling the two regions' effective populations, under the same `L : LearningAbility`,
  `refuge` maintains the technology while `interior` does not.
* `idealFree_refuge_skill_gap_constant_learningAbility`: bridging to
  `Anthro.Foraging.IdealFree`, under input matching across two regions with renewal rates
  `0 < Q 1 < Q 0`, the refuge attains strictly higher equilibrium skill by
  `(β / κ) log (Q 0 / Q 1)`, independent of total population `N` and baseline shortfall `α₀`.
* `intensification_raises_equilibriumSkill_constant_learningAbility`: under
  `effectivePop y c = y * c` at fixed connectivity `c > 0` and constant
  `L : LearningAbility`, raising yield from `y₀` to `y₁ > y₀` (e.g. via wetland engineering
  or fire-mosaic management) raises equilibrium skill by `(β / κ) log (y₁ / y₀)`.
* `two_region_ratchet_divergence_constant_fidelity`: bridging to `Anthro.Culture.Ratchet`,
  for repertoire scale `K > 0`, identical transmission fidelity `s ∈ (0, 1)`, and
  innovation `μ > 0`, `n_int < n_ref` implies
  `K * pstar (retention s n_int) μ < K * pstar (retention s n_ref) μ`.
-/

namespace Anthro.Culture.Stranding

open Real Anthro.Foraging.IdealFree Anthro.Culture.Ratchet

noncomputable section

/-- DEFINITION. Ecological and connectivity parameters of a region (`yield > 0`, `conn > 0`). -/
structure RegionEcology where
  yield : ℝ
  conn : ℝ
  hy : 0 < yield
  hc : 0 < conn

/-- PROVED (GUARDRAIL). Under any `NetworkLaw` and a single shared `LearningAbility` `L`,
a refuge with at least as much yield and connectivity as an interior — and strictly more
of at least one — sustains strictly higher equilibrium skill. -/
theorem refuge_exceeds_interior_constant_learningAbility
    (L : LearningAbility) (net : NetworkLaw) (interior refuge : RegionEcology)
    (hy : interior.yield ≤ refuge.yield) (hc : interior.conn ≤ refuge.conn)
    (hstrict : interior.yield < refuge.yield ∨ interior.conn < refuge.conn) :
    equilibriumSkill L (net.eval interior.yield interior.conn) <
      equilibriumSkill L (net.eval refuge.yield refuge.conn) :=
  stranding_contraction_constant_learningAbility L net interior.hy hy interior.hc hc hstrict

/-- PROVED (GUARDRAIL). Two-region divergence under the same `LearningAbility` `L`:
when a technology's maintenance threshold `maintThreshold L z_req` lies strictly above
`interior`'s effective population and at or below `refuge`'s effective population,
`refuge` maintains the technology while `interior` does not (and `techStep` keeps `true`
in `refuge` and drops `true` to `false` in `interior`). -/
theorem two_region_tech_divergence_constant_learningAbility
    (L : LearningAbility) (net : NetworkLaw) (interior refuge : RegionEcology)
    (z_req r : ℝ)
    (h_int : net.eval interior.yield interior.conn < maintThreshold L z_req)
    (h_ref : maintThreshold L z_req ≤ net.eval refuge.yield refuge.conn) :
    Maintained L z_req (net.eval refuge.yield refuge.conn) ∧
      ¬ Maintained L z_req (net.eval interior.yield interior.conn) ∧
      techStep L z_req r (net.eval refuge.yield refuge.conn) true = true ∧
      techStep L z_req r (net.eval interior.yield interior.conn) true = false := by
  have hpos_int : 0 < net.eval interior.yield interior.conn := net.pos interior.hy interior.hc
  have hpos_ref : 0 < net.eval refuge.yield refuge.conn := net.pos refuge.hy refuge.hc
  refine ⟨(maintained_iff_maintThreshold_le L z_req hpos_ref).mpr h_ref, ?_, ?_, ?_⟩
  · rw [maintained_iff_maintThreshold_le L z_req hpos_int, not_le]
    exact h_int
  · unfold techStep
    simp [h_ref]
  · unfold techStep
    have hnot : ¬ maintThreshold L z_req ≤ net.eval interior.yield interior.conn := not_le.mpr h_int
    simp [hnot]

/-- PROVED (GUARDRAIL, bridge to `Anthro.Foraging.IdealFree`). When a population `N > 0`
spreads across a refuge (`0 : Fin 2`) and an interior (`1 : Fin 2`) by input matching with
regional resource renewal rates `0 < Q 1 < Q 0`, under the same `LearningAbility` `L`:
the refuge attains strictly higher equilibrium skill than the interior, and the gap equals
`(β / κ) log (Q 0 / Q 1)`, independent of total population `N` and baseline shortfall `α₀`. -/
theorem idealFree_refuge_skill_gap_constant_learningAbility
    (L : LearningAbility) {Q : Fin 2 → ℝ} (hQ : ∀ i, 0 < Q i) (hQ_lt : Q 1 < Q 0)
    {N : ℝ} (hN : 0 < N) :
    equilibriumSkill L (inputMatching Q N 1) < equilibriumSkill L (inputMatching Q N 0) ∧
      equilibriumSkill L (inputMatching Q N 0) - equilibriumSkill L (inputMatching Q N 1) =
        (L.dispersion / L.difficultySlope) * Real.log (Q 0 / Q 1) := by
  have hsum : 0 < ∑ j : Fin 2, Q j := sum_Q_pos hQ
  have h1_pos : 0 < inputMatching Q N 1 := by
    unfold inputMatching
    exact div_pos (mul_pos hN (hQ 1)) hsum
  have h0_pos : 0 < inputMatching Q N 0 := by
    unfold inputMatching
    exact div_pos (mul_pos hN (hQ 0)) hsum
  have hlt : inputMatching Q N 1 < inputMatching Q N 0 := by
    unfold inputMatching
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hQ_lt hN) hsum
  have hratio : inputMatching Q N 0 / inputMatching Q N 1 = Q 0 / Q 1 := by
    unfold inputMatching
    have hN' : N ≠ 0 := hN.ne'
    have hsum' : (∑ j : Fin 2, Q j) ≠ 0 := hsum.ne'
    have hQ1' : Q 1 ≠ 0 := (hQ 1).ne'
    field_simp [hN', hsum', hQ1']
  refine ⟨equilibriumSkill_strictMono L h1_pos hlt, ?_⟩
  rw [equilibriumSkill_sub_eq_log_ratio L h1_pos h0_pos, hratio]

/-- PROVED (GUARDRAIL). Under `effectivePop y c = y * c`, raising yield from `y₀` to
`y₁ > y₀` at fixed connectivity `c > 0` and constant `LearningAbility` `L` (e.g. via
wetland aquaculture channels or fire-mosaic management) strictly raises equilibrium skill
by `(β / κ) log (y₁ / y₀)`. -/
theorem intensification_raises_equilibriumSkill_constant_learningAbility
    (L : LearningAbility) {c y₀ y₁ : ℝ} (hc : 0 < c) (hy₀ : 0 < y₀) (hy : y₀ < y₁) :
    equilibriumSkill L (effectivePop y₀ c) < equilibriumSkill L (effectivePop y₁ c) ∧
      equilibriumSkill L (effectivePop y₁ c) - equilibriumSkill L (effectivePop y₀ c) =
        (L.dispersion / L.difficultySlope) * Real.log (y₁ / y₀) := by
  have hy₁ : 0 < y₁ := lt_trans hy₀ hy
  have h0 : 0 < effectivePop y₀ c := effectivePop_pos hy₀ hc
  have h1 : 0 < effectivePop y₁ c := effectivePop_pos hy₁ hc
  refine ⟨equilibriumSkill_falls_with_yield_constant_learningAbility L multiplicativeNet hc hy₀ hy, ?_⟩
  rw [equilibriumSkill_sub_eq_log_ratio L h0 h1]
  unfold effectivePop
  rw [mul_div_mul_right y₁ y₀ hc.ne']

/-- PROVED (GUARDRAIL, bridge to `Anthro.Culture.Ratchet`). For repertoire scale `K > 0`,
identical individual transmission fidelity `s ∈ (0, 1)`, and innovation rate `μ > 0`, if
`n_int < n_ref` (strictly more teachers per learner in `refuge` than in `interior`), then
`K * pstar (retention s n_int) μ < K * pstar (retention s n_ref) μ`. -/
theorem two_region_ratchet_divergence_constant_fidelity
    {K s μ : ℝ} (hK : 0 < K) (hs0 : 0 < s) (hs1 : s < 1) (hμ : 0 < μ)
    {n_int n_ref : ℕ} (hn : n_int < n_ref) :
    K * pstar (retention s n_int) μ < K * pstar (retention s n_ref) μ :=
  ratchet_contraction_constant_fidelity hK hs0 hs1 hμ hn

end

end Anthro.Culture.Stranding
