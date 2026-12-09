/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Circumscription: when the losers of a contest can no longer leave

R. L. Carneiro (1970), "A theory of the origin of the state", *Science* 169(3947):733–738,
doi 10.1126/science.169.3947.733, argues that where arable land is bounded by mountains, desert
or sea, people defeated in war cannot move away and so submit to the victors. Stylised model,
not Carneiro's own:

* Population grows geometrically, `P t = P₀·g^t` (`g > 1`), on arable land of size `L`.
* A defeated household can flee to unoccupied land. The cost of doing so rises as free land
  vanishes: `exitCost t = κ·L/(L - P t)` while `P t < L` (`κ > 0`; at a free-land share `φ` the
  cost is `κ/φ`). When no land is free, exit is impossible.
* Submitting costs the burden of subjugation `β > 0` (tribute, labour).
* The model does not cap population at `L`; once `P t ≥ L` no land is free and exit is
  impossible, which only reinforces submission.
* A defeated household flees iff exit is possible and costs no more than submitting
  (`ExitProfitable`).

## Results

* `exitProfitable_iff_pop`: exit is profitable iff `P t ≤ L·(1 - κ/β)`.
* `exitProfitable_iff_lt_crossing`: exit is profitable **exactly** for `t < T`, where
  `T = 0` if `X < 1` and `T = ⌊log X / log g⌋₊ + 1` otherwise, `X = L(1 - κ/β)/P₀`.
* `submit_forever_after`: from `T` on, every defeated household submits rather than flees.

That this crossing is how states began is a THESIS here.
-/

namespace Unification.Anthro.States.Circumscription

noncomputable section

/-- Parameters: initial population `P₀`, growth factor `g`, arable land `L`, exit-cost scale `κ`,
burden of subjugation `β`. -/
structure Params where
  P₀ : ℝ
  g : ℝ
  L : ℝ
  κ : ℝ
  β : ℝ

variable (p : Params)

/-- Population at time `t`. -/
def pop (t : ℕ) : ℝ := p.P₀ * p.g ^ t

/-- Cost of fleeing to free land. -/
def exitCost (t : ℕ) : ℝ := p.κ * p.L / (p.L - pop p t)

/-- Fleeing is possible (land is free) and costs no more than submitting. -/
def ExitProfitable (t : ℕ) : Prop := pop p t < p.L ∧ exitCost p t ≤ p.β

/-- The level `X = L(1 - κ/β)/P₀` that `g^t` must not exceed. -/
def level : ℝ := p.L * (1 - p.κ / p.β) / p.P₀

open Classical in
/-- The crossing time. -/
def crossing : ℕ := if level p < 1 then 0 else ⌊Real.log (level p) / Real.log p.g⌋₊ + 1

/-- Standing assumptions. -/
structure Valid : Prop where
  P₀_pos : 0 < p.P₀
  g_gt : 1 < p.g
  L_pos : 0 < p.L
  κ_pos : 0 < p.κ
  β_pos : 0 < p.β

variable {p}

/-- **Exit is profitable iff population is at most `L(1 - κ/β)`.** -/
theorem exitProfitable_iff_pop (hv : Valid p) (t : ℕ) :
    ExitProfitable p t ↔ pop p t ≤ p.L * (1 - p.κ / p.β) := by
  have hκβ : 0 < p.κ / p.β := div_pos hv.κ_pos hv.β_pos
  unfold ExitProfitable exitCost
  constructor
  · rintro ⟨hlt, hle⟩
    rw [div_le_iff₀ (by linarith)] at hle
    have h2 : p.κ * p.L / p.β ≤ p.L - pop p t := by
      rw [div_le_iff₀ hv.β_pos]; linarith
    have : p.L * (1 - p.κ / p.β) = p.L - p.κ * p.L / p.β := by ring
    linarith
  · intro h
    have hlt : pop p t < p.L := by nlinarith [mul_pos hv.L_pos hκβ]
    refine ⟨hlt, ?_⟩
    rw [div_le_iff₀ (by linarith)]
    have : p.L * (p.κ / p.β) * p.β = p.L * p.κ := by field_simp [hv.β_pos.ne']
    nlinarith [hv.β_pos]

/-- **Exact crossing time.** Exit is profitable iff `t < T`. -/
theorem exitProfitable_iff_lt_crossing (hv : Valid p) (t : ℕ) :
    ExitProfitable p t ↔ t < crossing p := by
  rw [exitProfitable_iff_pop hv]
  have hP := hv.P₀_pos
  have hg1 := hv.g_gt
  have hgpos : 0 < p.g := by linarith
  have hlg : 0 < Real.log p.g := Real.log_pos hg1
  have hpop : pop p t ≤ p.L * (1 - p.κ / p.β) ↔ p.g ^ t ≤ level p := by
    unfold pop level
    rw [le_div_iff₀ hP, mul_comm]
  rw [hpop]
  unfold crossing
  split_ifs with hX
  · constructor
    · intro h
      have : (1 : ℝ) ≤ p.g ^ t := one_le_pow₀ hg1.le
      linarith
    · intro h; omega
  · push Not at hX
    have hXpos : 0 < level p := by linarith
    rw [← Real.log_le_log_iff (pow_pos hgpos t) hXpos, Real.log_pow,
      ← le_div_iff₀ hlg, Nat.lt_add_one_iff,
      Nat.le_floor_iff (div_nonneg (Real.log_nonneg hX) hlg.le)]

/-- **After the crossing, losers submit for ever.** Exit is profitable before `T` and never from
`T` on. -/
theorem submit_forever_after (hv : Valid p) :
    (∀ t, t < crossing p → ExitProfitable p t) ∧
      ∀ t, crossing p ≤ t → ¬ ExitProfitable p t := by
  refine ⟨fun t ht => (exitProfitable_iff_lt_crossing hv t).2 ht, fun t ht h => ?_⟩
  have := (exitProfitable_iff_lt_crossing hv t).1 h
  omega

end

end Unification.Anthro.States.Circumscription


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
