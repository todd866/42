/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.List.Basic

set_option linter.unusedSectionVars false

/-!
# Selten's chain-store paradox

One incumbent faces `N` entrants in sequence, with complete information. In each round the
entrant stays out or enters; after entry the incumbent fights or accommodates. Stage payoffs:
the incumbent gets `pOut` if the entrant stays out, `pAcc` if it accommodates and `pFight` if it
fights, with `pFight < pAcc`; the entrant gets `0` out, `eAcc > 0` if accommodated, `eFight < 0` if
fought. Each entrant cares only about its own round; the incumbent sums its stage payoffs.

Strategies are functions of the whole history. `IsSPE` here means the one-shot condition: at
every history before the last round, neither player gains by deviating once, against the
profile's own continuation. Its equivalence with Nash equilibrium in every subgame is not proved
for this encoding. `OneShotDeviation` (module `OneShot`) proves the one-shot deviation principle
in a separate `2N`-move encoding of the same game and proves the chain-store result there on the
standard definition (`OneShotDeviation.chain_store_spe`); the two encodings are not formally
linked.

* `chain_store`: in every subgame-perfect profile, at every history, the entrant enters and the
  incumbent accommodates. Fighting to deter later entrants never pays, however many there are.
* `accommodate_spe`: that profile is subgame perfect.

## References
* R. Selten, *The chain store paradox*, Theory and Decision 9 (1978), 127–159.
-/

namespace Unification.Signalling.GameTheory.ChainStore

/-- DEFINITION. Outcome of one round. -/
inductive Outcome
  | out
  | acc
  | fight
  deriving DecidableEq

/-- DEFINITION. Stage payoffs. -/
structure Payoffs where
  pOut : ℝ
  pAcc : ℝ
  pFight : ℝ
  eAcc : ℝ
  eFight : ℝ

variable (P : Payoffs)

/-- DEFINITION. A profile: the entrant enters at a history (`true`), and the incumbent fights
after entry at a history (`true`). -/
structure Profile where
  enter : List Outcome → Bool
  fight : List Outcome → Bool

/-- DEFINITION. Incumbent's stage payoff. -/
def incPay : Outcome → ℝ
  | .out => P.pOut
  | .acc => P.pAcc
  | .fight => P.pFight

/-- DEFINITION. Entrant's payoff from entering, given the incumbent's response. -/
def entPay (fight : Bool) : ℝ := if fight then P.eFight else P.eAcc

/-- DEFINITION. The incumbent's response after entry. -/
def resp (f : Bool) : Outcome := if f then .fight else .acc

/-- DEFINITION. The round's outcome under the profile. -/
def outcome (σ : Profile) (h : List Outcome) : Outcome :=
  if σ.enter h then resp (σ.fight h) else .out

/-- DEFINITION. The incumbent's total payoff over the last `r` rounds, from history `h`. -/
def U (σ : Profile) : ℕ → List Outcome → ℝ
  | 0, _ => 0
  | r + 1, h => incPay P (outcome σ h) + U σ r (h ++ [outcome σ h])

/-- DEFINITION. The one-shot form of subgame perfection. Its equivalence with the standard form
is not proved for this encoding; in the `2N`-move encoding of `OneShotDeviation` the one-shot
deviation principle is `OneShotDeviation.oneShot_iff`, and `OneShotDeviation.chain_store_spe`
proves the chain-store conclusion on the standard definition there. At every history `h`
before the last round (`r = N − |h|` rounds remain), the incumbent's response after entry is
at least as good as the other response, each followed by the profile; and the entrant enters
only if that is at least as good as staying out, and stays out only if that is. -/
def IsSPE (N : ℕ) (σ : Profile) : Prop :=
  ∀ h : List Outcome, h.length < N →
    (incPay P (resp (σ.fight h)) + U P σ (N - h.length - 1) (h ++ [resp (σ.fight h)]) ≥
      incPay P (resp (!σ.fight h)) + U P σ (N - h.length - 1) (h ++ [resp (!σ.fight h)])) ∧
    (σ.enter h = true → 0 ≤ entPay P (σ.fight h)) ∧
    (σ.enter h = false → entPay P (σ.fight h) ≤ 0)

variable {P}

/-- PROVED (cf. Selten 1978; the standard-definition form is `OneShotDeviation.chain_store_spe`).
In every profile satisfying `IsSPE` (one-shot form), at every history before the end, the
entrant enters and the incumbent accommodates. -/
theorem chain_store (hfa : P.pFight < P.pAcc) (heA : 0 < P.eAcc) {N : ℕ}
    {σ : Profile} (hσ : IsSPE P N σ) :
    ∀ h : List Outcome, h.length < N → σ.enter h = true ∧ σ.fight h = false := by
  -- continuation payoffs: `r` rounds left from a history of length `N − r` is `r · pAcc`
  have key : ∀ r, r ≤ N → ∀ h : List Outcome, h.length = N - r → U P σ r h = r * P.pAcc ∧
      (0 < r → σ.enter h = true ∧ σ.fight h = false) := by
    intro r
    induction r with
    | zero => intro _ h _; simp [U]
    | succ r ih =>
      intro hr h hh
      have hlt : h.length < N := by omega
      obtain ⟨hinc, hen, hout⟩ := hσ h hlt
      have hrem : N - h.length - 1 = r := by omega
      rw [hrem] at hinc
      have hlen : ∀ o : Outcome, (h ++ [o]).length = N - r := by
        intro o; simp; omega
      have hc : ∀ o, U P σ r (h ++ [o]) = r * P.pAcc := fun o => (ih (by omega) _ (hlen o)).1
      rw [hc, hc] at hinc
      have hf : σ.fight h = false := by
        by_contra hft
        simp only [Bool.not_eq_false] at hft
        simp [hft, resp, incPay] at hinc
        linarith
      have he : σ.enter h = true := by
        by_contra het
        simp only [Bool.not_eq_true] at het
        have := hout het
        simp [entPay, hf] at this
        linarith
      refine ⟨?_, fun _ => ⟨he, hf⟩⟩
      simp only [U, outcome, he, hf, ↓reduceIte, resp, Bool.false_eq_true, incPay]
      rw [hc]
      push_cast
      ring
  intro h hh
  have := key (N - h.length) (by omega) h (by omega)
  exact this.2 (by omega)

/-- DEFINITION. Always enter, always accommodate. -/
def accommodate : Profile := ⟨fun _ => true, fun _ => false⟩

/-- PROVED. Always entering and always accommodating is subgame perfect. -/
theorem accommodate_spe (hfa : P.pFight < P.pAcc) (heA : 0 < P.eAcc) (N : ℕ) :
    IsSPE P N accommodate := by
  have hU : ∀ r h, U P accommodate r h = r * P.pAcc := by
    intro r
    induction r with
    | zero => intro h; simp [U]
    | succ r ih =>
      intro h
      simp only [U]
      rw [ih]
      simp [outcome, accommodate, resp, incPay]
      ring
  intro h _
  refine ⟨?_, fun _ => ?_, fun h' => absurd h' (by simp [accommodate])⟩
  · have h1 := hU (N - h.length - 1) (h ++ [Outcome.acc])
    have h2 := hU (N - h.length - 1) (h ++ [Outcome.fight])
    have e1 : accommodate.fight h = false := rfl
    rw [e1]
    simp only [Bool.not_false, resp, Bool.false_eq_true, ↓reduceIte, incPay, h1, h2]
    linarith
  · simp [entPay, accommodate]; linarith

end Unification.Signalling.GameTheory.ChainStore

#print axioms Unification.Signalling.GameTheory.ChainStore.chain_store
#print axioms Unification.Signalling.GameTheory.ChainStore.accommodate_spe
