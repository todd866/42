/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Urban scaling (stylised)

L. M. A. Bettencourt, J. Lobo, D. Helbing, C. Kühnert and G. B. West (2007), "Growth, innovation,
scaling, and the pace of life in cities", *PNAS* 104(17):7301–7306,
doi 10.1073/pnas.0610172104; L. M. A. Bettencourt (2013), "The origins of scaling in cities",
*Science* 340(6139):1438–1441, doi 10.1126/science.1235823.

Geometric model. A city of `N > 0` residents has population density `ρ = k·N^d` (`k > 0`; the
case usually quoted is `d = 1/3`), so land area `A = N/ρ`. Three assumptions, each giving one exponent:

* (A1) **Interaction over land**: each resident interacts with everyone within a fixed area `a`
  of land, i.e. with `a·ρ` persons. Total interactions `N·a·ρ`.
* (A2) **Infrastructure**: each resident needs network length equal to the typical spacing
  between residents, `ρ^(-1/2)`. Total network length `L = N·ρ^(-1/2)`.
* (A3) **Interaction along the network**: each resident interacts with everyone within a fixed
  area `a` of the network they use (network of fixed width `w`, area `w·L`), i.e. with `a·N/(w·L)`
  persons. Total `N·a·N/(w·L)`.

## Results

* `land_interactions`: under (A1), total interactions are `a·k·N^(1+d)`; at `d = 1/3`,
  `N^(4/3)` (`land_interactions_third`), not `N^(7/6)`.
* `network_length`: under (A2), `L = k^(-1/2)·N^(1-d/2)`; at `d = 1/3`, `N^(5/6)`
  (`network_length_third`). `network_per_capita_anti`: for `d > 0` length per resident falls
  strictly with size: sublinear infrastructure.
* `network_interactions`: under (A2)+(A3), total interactions are `(a/w)·k^(1/2)·N^(1+d/2)`; at
  `d = 1/3`, `N^(7/6)` (`network_interactions_third`).

So `7/6` needs interaction along the network (A3), not over land (A1), which gives `4/3`.
-/

namespace Unification.Anthro.Cities.Scaling

noncomputable section

/-- Population density. -/
def density (k d N : ℝ) : ℝ := k * N ^ d

/-- (A1) Total interactions over land. -/
def landInteractions (a k d N : ℝ) : ℝ := N * (a * density k d N)

/-- (A2) Total network length. -/
def networkLength (k d N : ℝ) : ℝ := N * density k d N ^ (-(1 / 2 : ℝ))

/-- (A3) Total interactions along the network. -/
def networkInteractions (a w k d N : ℝ) : ℝ := N * (a * N / (w * networkLength k d N))

theorem land_interactions (a k d : ℝ) {N : ℝ} (hN : 0 < N) :
    landInteractions a k d N = a * k * N ^ (1 + d) := by
  unfold landInteractions density
  rw [Real.rpow_add hN, Real.rpow_one]; ring

theorem land_interactions_third (a k : ℝ) {N : ℝ} (hN : 0 < N) :
    landInteractions a k (1 / 3) N = a * k * N ^ (4 / 3 : ℝ) := by
  rw [land_interactions a k _ hN]; norm_num

theorem network_length {k d N : ℝ} (hk : 0 < k) (hN : 0 < N) :
    networkLength k d N = k ^ (-(1 / 2 : ℝ)) * N ^ (1 - d / 2) := by
  unfold networkLength density
  rw [Real.mul_rpow hk.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le,
    show (1 : ℝ) - d / 2 = 1 + d * (-(1 / 2)) by ring, Real.rpow_add hN, Real.rpow_one]
  ring

theorem network_length_third {k N : ℝ} (hk : 0 < k) (hN : 0 < N) :
    networkLength k (1 / 3) N = k ^ (-(1 / 2 : ℝ)) * N ^ (5 / 6 : ℝ) := by
  rw [network_length hk hN]; norm_num

/-- **Sublinear infrastructure**: for `d > 0`, network length per resident falls strictly as
the city grows. -/
theorem network_per_capita_anti {k d : ℝ} (hk : 0 < k) (hd : 0 < d) {N M : ℝ} (hN : 0 < N)
    (hNM : N < M) : networkLength k d M / M < networkLength k d N / N := by
  have hM : 0 < M := hN.trans hNM
  have e : ∀ x : ℝ, 0 < x → networkLength k d x / x = k ^ (-(1 / 2 : ℝ)) * x ^ (-(d / 2)) := by
    intro x hx
    rw [network_length hk hx, show (1 : ℝ) - d / 2 = 1 + (-(d / 2)) by ring,
      Real.rpow_add hx, Real.rpow_one]
    field_simp
  rw [e M hM, e N hN]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hN hNM (by linarith))
    (Real.rpow_pos_of_pos hk _)

theorem network_interactions {a w k d N : ℝ} (hw : 0 < w) (hk : 0 < k) (hN : 0 < N) :
    networkInteractions a w k d N = a / w * k ^ (1 / 2 : ℝ) * N ^ (1 + d / 2) := by
  unfold networkInteractions
  rw [network_length hk hN]
  have h1 : N ^ (1 + d / 2) * N ^ (1 - d / 2) = N * N := by
    rw [← Real.rpow_add hN, show (1 + d / 2) + (1 - d / 2) = (2 : ℝ) by ring, Real.rpow_two, sq]
  have hNd : 0 < N ^ (1 - d / 2) := Real.rpow_pos_of_pos hN _
  have hkd : 0 < k ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hk _
  have hkh : k ^ (1 / 2 : ℝ) = (k ^ (-(1 / 2 : ℝ)))⁻¹ := by rw [Real.rpow_neg hk.le, inv_inv]
  have hNq : N ^ (1 + d / 2) = N * N / N ^ (1 - d / 2) := by rw [eq_div_iff hNd.ne', h1]
  rw [hkh, hNq]
  field_simp

theorem network_interactions_third {a w k N : ℝ} (hw : 0 < w) (hk : 0 < k) (hN : 0 < N) :
    networkInteractions a w k (1 / 3) N = a / w * k ^ (1 / 2 : ℝ) * N ^ (7 / 6 : ℝ) := by
  rw [network_interactions hw hk hN]; norm_num

end

end Unification.Anthro.Cities.Scaling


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
