/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Assemblies.Council
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sortition and representativeness (stylised)

An assembly of `k = 2r + 1` persons is drawn by lot from a population in which a fraction
`p > 1/2` holds view A. NAMED PREMISE: the members' views are independent draws, each A with
probability `p` (drawing with replacement, or from a population large enough that this is exact
to the precision wanted). The assembly's majority then matches the population's majority unless
at most `r` members hold A.

## Results

* `wrongProb`: the probability of a mismatch, `∑_{j ≤ r} C(2r+1, j)·p^j·(1-p)^(2r+1-j)`.
  `wrong_add_right`: it and the probability of a match, `∑_{j > r} …`, add to `1` (binomial
  theorem).
* `wrong_le`: for `1/2 ≤ p ≤ 1`, `wrongProb ≤ (1-p)·(4p(1-p))^r`.
* `size_suffices`: for `1/2 < p < 1` and target error `ε > 0`, any
  `r ≥ log(ε/(1-p)) / log(4p(1-p))` gives `wrongProb ≤ ε`.
* `minHalf`, `minHalf_spec`, `minHalf_le`: the least `r` with `wrongProb ≤ ε` exists, meets the
  target, no smaller `r` does, and it is at most `⌈log(ε/(1-p)) / log(4p(1-p))⌉`. The exact least
  size has no closed form here; only the bound is explicit.

`rightProb` is `Council.passProb` at threshold `r + 1` of `2r + 1`, so by `Council.passProb_eq`
it is derived from independent views, not assumed. That accuracy rises with `r` (so that every
size above the least one also meets the target) is the Condorcet jury theorem, formalised on the
`economics3` branch (`FortyTwo.Economics.Condorcet`) and not in this tree. Monotonicity in
assembly size is not proved here: only sizes from the explicit bound upward are shown to meet the
target.
-/

namespace Unification.Anthro.Assemblies.Sortition

open Finset

noncomputable section

/-- Probability that at most `r` of `2r + 1` members hold A. -/
def wrongProb (p : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r + 1), ((2 * r + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (2 * r + 1 - j)

/-- Probability that more than `r` hold A: the council pass probability at threshold `r + 1`. -/
def rightProb (p : ℝ) (r : ℕ) : ℝ := Council.passProb p (2 * r + 1) (r + 1)

/-- **The two add to one.** -/
theorem wrong_add_right (p : ℝ) (r : ℕ) : wrongProb p r + rightProb p r = 1 := by
  unfold wrongProb rightProb Council.passProb
  rw [sum_range_add_sum_Ico _ (by omega)]
  have := (add_pow p (1 - p) (2 * r + 1)).symm
  rw [show p + (1 - p) = 1 by ring, one_pow] at this
  exact Eq.trans (sum_congr rfl fun j _ => by ring) this

/-- One term is at most the middle one. -/
theorem term_le {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) {r j : ℕ} (hj : j ≤ r) :
    p ^ j * (1 - p) ^ (2 * r + 1 - j) ≤ p ^ r * (1 - p) ^ (r + 1) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hqp : 1 - p ≤ p := by linarith
  have e1 : 2 * r + 1 - j = (r - j) + (r + 1) := by omega
  have e2 : p ^ r = p ^ j * p ^ (r - j) := by rw [← pow_add]; congr 1; omega
  rw [e1, pow_add, e2]
  have : (1 - p) ^ (r - j) ≤ p ^ (r - j) := pow_le_pow_left₀ hq0 hqp _
  have hpj : 0 ≤ p ^ j := pow_nonneg (by linarith) _
  have hqr : 0 ≤ (1 - p) ^ (r + 1) := pow_nonneg hq0 _
  calc p ^ j * ((1 - p) ^ (r - j) * (1 - p) ^ (r + 1))
      = p ^ j * (1 - p) ^ (r - j) * (1 - p) ^ (r + 1) := by ring
    _ ≤ p ^ j * p ^ (r - j) * (1 - p) ^ (r + 1) := by gcongr
    _ = p ^ j * p ^ (r - j) * (1 - p) ^ (r + 1) := rfl

/-- **The error bound.** -/
theorem wrong_le {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≤ 1) (r : ℕ) :
    wrongProb p r ≤ (1 - p) * (4 * p * (1 - p)) ^ r := by
  unfold wrongProb
  calc ∑ j ∈ range (r + 1), ((2 * r + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (2 * r + 1 - j)
      ≤ ∑ j ∈ range (r + 1), ((2 * r + 1).choose j : ℝ) * (p ^ r * (1 - p) ^ (r + 1)) := by
        apply sum_le_sum
        intro j hj
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (term_le hp hp1 (by simpa [Nat.lt_succ_iff] using hj))
          (Nat.cast_nonneg _)
    _ = (4 : ℝ) ^ r * (p ^ r * (1 - p) ^ (r + 1)) := by
        rw [← sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose_halfway r
    _ = (1 - p) * (4 * p * (1 - p)) ^ r := by rw [mul_pow, mul_pow]; ring

theorem four_pq {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) :
    0 < 4 * p * (1 - p) ∧ 4 * p * (1 - p) < 1 := by
  constructor
  · have : 0 < 1 - p := by linarith
    positivity
  · nlinarith

/-- **A sufficient size.** -/
theorem size_suffices {p ε : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hε : 0 < ε) {r : ℕ}
    (hr : Real.log (ε / (1 - p)) / Real.log (4 * p * (1 - p)) ≤ r) : wrongProb p r ≤ ε := by
  obtain ⟨h0, h1⟩ := four_pq hp hp1
  have hq : 0 < 1 - p := by linarith
  have hl : Real.log (4 * p * (1 - p)) < 0 := Real.log_neg h0 h1
  have hmul : (r : ℝ) * Real.log (4 * p * (1 - p)) ≤ Real.log (ε / (1 - p)) := by
    rwa [div_le_iff_of_neg hl] at hr
  have hpow : (4 * p * (1 - p)) ^ r ≤ ε / (1 - p) := by
    rw [← Real.exp_log (pow_pos h0 r), ← Real.exp_log (div_pos hε hq), Real.log_pow]
    exact Real.exp_le_exp.2 hmul
  calc wrongProb p r ≤ (1 - p) * (4 * p * (1 - p)) ^ r := wrong_le hp.le hp1.le r
    _ ≤ (1 - p) * (ε / (1 - p)) := mul_le_mul_of_nonneg_left hpow hq.le
    _ = ε := by field_simp

/-- Some size meets the target. -/
theorem exists_size {p ε : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hε : 0 < ε) :
    ∃ r : ℕ, wrongProb p r ≤ ε :=
  ⟨⌈Real.log (ε / (1 - p)) / Real.log (4 * p * (1 - p))⌉₊,
    size_suffices hp hp1 hε (Nat.le_ceil _)⟩

open Classical in
/-- The least half-size `r` meeting the target (assembly size `2r + 1`). -/
def minHalf {p ε : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hε : 0 < ε) : ℕ :=
  Nat.find (exists_size hp hp1 hε)

theorem minHalf_spec {p ε : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hε : 0 < ε) :
    wrongProb p (minHalf hp hp1 hε) ≤ ε ∧ ∀ r < minHalf hp hp1 hε, ε < wrongProb p r := by
  classical
  refine ⟨Nat.find_spec (exists_size hp hp1 hε), fun r hr => ?_⟩
  exact not_le.1 (Nat.find_min (exists_size hp hp1 hε) hr)

/-- **The least size is at most the explicit bound.** -/
theorem minHalf_le {p ε : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) (hε : 0 < ε) :
    minHalf hp hp1 hε ≤ ⌈Real.log (ε / (1 - p)) / Real.log (4 * p * (1 - p))⌉₊ := by
  classical
  exact Nat.find_min' (exists_size hp hp1 hε) (size_suffices hp hp1 hε (Nat.le_ceil _))

/-- Witness: three members, `p = 3/4`: mismatch probability `5/32`, bound `3/16`. -/
theorem witness : wrongProb (3 / 4) 1 = 5 / 32 ∧ (1 - 3 / 4 : ℝ) * (4 * (3 / 4) * (1 - 3 / 4)) ^ 1 = 3 / 16 := by
  unfold wrongProb
  constructor
  · simp [sum_range_succ, Nat.choose]; norm_num
  · norm_num

end

end Unification.Anthro.Assemblies.Sortition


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
