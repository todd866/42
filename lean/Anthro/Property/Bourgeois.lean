/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Property as a convention: the bourgeois strategy in Hawk–Dove

J. Maynard Smith (1982), *Evolution and the Theory of Games*, Cambridge University Press,
doi 10.1017/CBO9780511806292. Two persons dispute a resource of value `V > 0`. Each plays Hawk
(escalate) or Dove (display, then yield). Escalated fights cost the loser `C`. Payoffs to the
row player: Hawk–Hawk `(V-C)/2`, Hawk–Dove `V`, Dove–Hawk `0`, Dove–Dove `V/2`.

Add an asymmetry that does not change payoffs: in every dispute one party is the owner (holds
the resource first) and the other the intruder, each role equally likely. A strategy is a pair
`(p, q)`: the probability of Hawk as owner and as intruder.

## Results

* `symmetric_no_pure_ess`: without the role cue, for `0 < V < C`, neither pure Hawk nor pure
  Dove is a Nash equilibrium.
* `bourgeois_strict_iff`: "Hawk if owner, Dove if intruder" does strictly better against itself
  than every other (mixed) strategy iff `V < C`. `strict_imp_ess`: a strict Nash strategy is an
  ESS; so bourgeois is an ESS for `V < C` (`bourgeois_ess`).
* `antibourgeois_strict_iff`, `antibourgeois_ess`: the same for "Dove if owner, Hawk if
  intruder": strict Nash against every other valid (mixed) strategy iff `V < C` (`V > 0`), and an
  ESS for `0 < V < C`.
* `conventions_payoff_equal`: both conventions give each person `V/2`, the same as no fighting.

So the payoffs do not pick which convention holds; the role cue lets either one be stable. Both
are classical (Maynard Smith 1982 [verify chapter]) and re-proved here (BRIDGE).
-/

namespace Unification.Anthro.Property.Bourgeois

/-- Expected Hawk–Dove payoff to a player who plays Hawk with probability `p` against one who
plays Hawk with probability `q`. -/
noncomputable def hd (V C p q : ℝ) : ℝ :=
  p * q * ((V - C) / 2) + p * (1 - q) * V + (1 - p) * (1 - q) * (V / 2)

/-- A role-conditioned strategy: probability of Hawk as owner, and as intruder. -/
structure Strat where
  owner : ℝ
  intruder : ℝ

/-- Payoff of `σ` against `τ`: half the time `σ` is owner (meeting `τ` as intruder), half the
time intruder. -/
noncomputable def payoff (V C : ℝ) (σ τ : Strat) : ℝ :=
  (hd V C σ.owner τ.intruder + hd V C σ.intruder τ.owner) / 2

/-- Valid strategies: probabilities. -/
def Valid (σ : Strat) : Prop := σ.owner ∈ Set.Icc (0 : ℝ) 1 ∧ σ.intruder ∈ Set.Icc (0 : ℝ) 1

/-- Strict Nash: every other valid strategy does strictly worse against `σ`. -/
def StrictNash (V C : ℝ) (σ : Strat) : Prop :=
  ∀ τ, Valid τ → τ ≠ σ → payoff V C τ σ < payoff V C σ σ

/-- Evolutionarily stable strategy (Maynard Smith's conditions). -/
def ESS (V C : ℝ) (σ : Strat) : Prop :=
  ∀ τ, Valid τ → τ ≠ σ →
    payoff V C τ σ < payoff V C σ σ ∨
      (payoff V C τ σ = payoff V C σ σ ∧ payoff V C τ τ < payoff V C σ τ)

theorem strict_imp_ess {V C : ℝ} {σ : Strat} (h : StrictNash V C σ) : ESS V C σ :=
  fun τ hv hne => Or.inl (h τ hv hne)

/-- Bourgeois: Hawk as owner, Dove as intruder. -/
def bourgeois : Strat := ⟨1, 0⟩

/-- Anti-bourgeois: Dove as owner, Hawk as intruder. -/
def antibourgeois : Strat := ⟨0, 1⟩

theorem valid_bourgeois : Valid bourgeois := by simp [Valid, bourgeois]
theorem valid_antibourgeois : Valid antibourgeois := by simp [Valid, antibourgeois]

private theorem strat_ne {τ σ : Strat} (h : τ ≠ σ) : τ.owner ≠ σ.owner ∨ τ.intruder ≠ σ.intruder := by
  by_contra hc
  push Not at hc
  exact h (by cases τ; cases σ; simp_all)

/-- **Bourgeois is a strict Nash strategy iff `V < C`** (`V > 0`). -/
theorem bourgeois_strict_iff {V C : ℝ} (hV : 0 < V) : StrictNash V C bourgeois ↔ V < C := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := h ⟨1, 1⟩ (by simp [Valid]) (by simp [bourgeois])
    simp only [payoff, hd, bourgeois] at this
    nlinarith
  · intro hVC τ hv hne
    obtain ⟨⟨ho0, ho1⟩, ⟨hi0, hi1⟩⟩ := hv
    simp only [payoff, hd, bourgeois]
    rcases strat_ne hne with h | h
    · have : τ.owner < 1 := lt_of_le_of_ne ho1 (by simpa [bourgeois] using h)
      nlinarith [mul_nonneg hi0 (by linarith : (0 : ℝ) ≤ C - V)]
    · have : 0 < τ.intruder := lt_of_le_of_ne hi0 (by simpa [bourgeois, eq_comm] using h)
      nlinarith [mul_pos this (by linarith : (0 : ℝ) < C - V)]

theorem bourgeois_ess {V C : ℝ} (hV : 0 < V) (hVC : V < C) : ESS V C bourgeois :=
  strict_imp_ess ((bourgeois_strict_iff hV).2 hVC)

/-- **Anti-bourgeois is a strict Nash strategy iff `V < C`** (`V > 0`). -/
theorem antibourgeois_strict_iff {V C : ℝ} (hV : 0 < V) :
    StrictNash V C antibourgeois ↔ V < C := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have := h ⟨1, 1⟩ (by simp [Valid]) (by simp [antibourgeois])
    simp only [payoff, hd, antibourgeois] at this
    nlinarith
  · intro hVC τ hv hne
    obtain ⟨⟨ho0, ho1⟩, ⟨hi0, hi1⟩⟩ := hv
    simp only [payoff, hd, antibourgeois]
    rcases strat_ne hne with h | h
    · have : 0 < τ.owner := lt_of_le_of_ne ho0 (by simpa [antibourgeois, eq_comm] using h)
      nlinarith [mul_pos this (by linarith : (0 : ℝ) < C - V)]
    · have : τ.intruder < 1 := lt_of_le_of_ne hi1 (by simpa [antibourgeois] using h)
      nlinarith [mul_nonneg ho0 (by linarith : (0 : ℝ) ≤ C - V)]

theorem antibourgeois_ess {V C : ℝ} (hV : 0 < V) (hVC : V < C) : ESS V C antibourgeois :=
  strict_imp_ess ((antibourgeois_strict_iff hV).2 hVC)

/-- Both conventions give each person `V/2`. -/
theorem conventions_payoff_equal (V C : ℝ) :
    payoff V C bourgeois bourgeois = V / 2 ∧ payoff V C antibourgeois antibourgeois = V / 2 := by
  simp only [payoff, hd, bourgeois, antibourgeois]; constructor <;> ring

/-- **Without the role cue, no pure strategy is stable** (`0 < V < C`): against all-Hawk, Dove
does better; against all-Dove, Hawk does better. -/
theorem symmetric_no_pure_ess {V C : ℝ} (hV : 0 < V) (hVC : V < C) :
    hd V C 1 1 < hd V C 0 1 ∧ hd V C 0 0 < hd V C 1 0 := by
  simp only [hd]; constructor <;> nlinarith

end Unification.Anthro.Property.Bourgeois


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
