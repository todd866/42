/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.unusedSectionVars false

/-!
# Lewis signalling games: signalling systems are the strict equilibria

A sender observes one of `n` states, drawn from a prior `p` with full support, and
sends one of `n` signals. A receiver sees the signal and chooses one of `n` acts.
Both individuals receive `1` when the act matches the state and `0` otherwise (common
interest). Pure strategies are maps `f : state → signal` and `g : signal → act`; the
common expected payoff is `∑ s, p s · [g (f s) = s]`.

A signalling system is a profile with `g (f s) = s` for every state.

* `isStrictNash_iff_isSignallingSystem`: with a full-support prior, a pure profile is a
  strict Nash equilibrium (every unilateral pure deviation strictly lowers the
  deviator's payoff) iff it is a signalling system.
* `pooling_nash_not_strict`: with `n ≥ 2` and the uniform prior, the profile that
  sends one signal in every state and always takes one act is a Nash equilibrium and is
  not a signalling system, so the word "strict" carries weight.

Scope. Profiles are pure. A strict Nash equilibrium in mixed strategies is necessarily
pure, and for a pure profile strictness against mixed deviations is equivalent to
strictness against pure ones, so the restriction loses nothing; that equivalence is
standard and not formalised here.

## References
* D. Lewis, *Convention: A Philosophical Study*, Harvard University Press (1969).
* B. Skyrms, *Signals: Evolution, Learning, and Information*, Oxford University Press
  (2010). [verify: the statement that signalling systems are exactly the strict Nash
  equilibria in the n-state, n-signal, n-act game appears there]
* K. Wärneryd, *Cheap talk, coordination, and evolutionary stability*, Games and
  Economic Behavior 5 (1993), 532–546. [verify]
-/

open Finset
open scoped BigOperators

namespace Unification.Signalling.GameTheory.Lewis

noncomputable section

variable {n : ℕ}

/-- DEFINITION. Common expected payoff of a pure profile under prior `p`. -/
def payoff (p : Fin n → ℝ) (f g : Fin n → Fin n) : ℝ :=
  ∑ s : Fin n, if g (f s) = s then p s else 0

/-- DEFINITION. A signalling system: the receiver's act recovers every state. -/
def IsSignallingSystem (f g : Fin n → Fin n) : Prop :=
  ∀ s, g (f s) = s

/-- DEFINITION. Nash equilibrium of the pure profile `(f, g)`. -/
def IsNash (p : Fin n → ℝ) (f g : Fin n → Fin n) : Prop :=
  (∀ f', payoff p f' g ≤ payoff p f g) ∧ (∀ g', payoff p f g' ≤ payoff p f g)

/-- DEFINITION. Strict Nash equilibrium: every unilateral deviation to a different pure
strategy strictly lowers the (common) payoff. -/
def IsStrictNash (p : Fin n → ℝ) (f g : Fin n → Fin n) : Prop :=
  (∀ f', f' ≠ f → payoff p f' g < payoff p f g) ∧
    (∀ g', g' ≠ g → payoff p f g' < payoff p f g)

theorem term_le {p : Fin n → ℝ} (hp : ∀ s, 0 < p s) (g f : Fin n → Fin n) (s : Fin n) :
    (if g (f s) = s then p s else 0) ≤ p s := by
  split_ifs
  · exact le_rfl
  · exact (hp s).le

/-- A signalling system earns the full prior mass, and any profile earns at most that. -/
theorem payoff_le_total {p : Fin n → ℝ} (hp : ∀ s, 0 < p s) (f g : Fin n → Fin n) :
    payoff p f g ≤ ∑ s, p s :=
  Finset.sum_le_sum fun s _ => term_le hp g f s

theorem payoff_signalling {p : Fin n → ℝ} {f g : Fin n → Fin n} (h : IsSignallingSystem f g) :
    payoff p f g = ∑ s, p s := by
  unfold payoff
  exact Finset.sum_congr rfl fun s _ => by simp [h s]

/-- Missing one state strictly lowers the payoff below the full prior mass. -/
theorem payoff_lt_total {p : Fin n → ℝ} (hp : ∀ s, 0 < p s) (f g : Fin n → Fin n)
    {s₀ : Fin n} (hs₀ : g (f s₀) ≠ s₀) : payoff p f g < ∑ s, p s := by
  unfold payoff
  apply Finset.sum_lt_sum (fun s _ => term_le hp g f s)
  exact ⟨s₀, Finset.mem_univ _, by simp [hs₀, hp s₀]⟩

/-- BRIDGE. With a full-support prior, a pure profile of the `n`-state, `n`-signal,
`n`-act Lewis game is a strict Nash equilibrium iff it is a signalling system. -/
theorem isStrictNash_iff_isSignallingSystem {p : Fin n → ℝ} (hp : ∀ s, 0 < p s)
    (f g : Fin n → Fin n) : IsStrictNash p f g ↔ IsSignallingSystem f g := by
  constructor
  · rintro ⟨_, hg⟩
    -- Step 1: the sender's map is injective.
    have hinj : Function.Injective f := by
      by_contra hni
      have hns : ¬ Function.Surjective f := fun hs =>
        hni (Finite.injective_iff_surjective.mpr hs)
      simp only [Function.Surjective, not_forall, not_exists] at hns
      obtain ⟨m, hm⟩ := hns
      -- `n ≥ 2`, so some act differs from `g m`.
      obtain ⟨s₁, s₂, _, hne⟩ : ∃ s₁ s₂, f s₁ = f s₂ ∧ s₁ ≠ s₂ := by
        unfold Function.Injective at hni
        push Not at hni
        obtain ⟨a, b, hab, hne⟩ := hni
        exact ⟨a, b, hab, hne⟩
      obtain ⟨a, ha⟩ : ∃ a : Fin n, a ≠ g m := by
        by_cases h1 : s₁ = g m
        · exact ⟨s₂, fun h => hne (h1.trans h.symm)⟩
        · exact ⟨s₁, h1⟩
      set g' := Function.update g m a
      have hg'ne : g' ≠ g := by
        intro h
        have := congrFun h m
        simp [g'] at this
        exact ha this
      have hsame : payoff p f g' = payoff p f g := by
        unfold payoff
        refine Finset.sum_congr rfl fun s _ => ?_
        have : f s ≠ m := hm s
        simp [g', Function.update_of_ne this]
      have := hg g' hg'ne
      linarith
    -- Step 2: given an injective sender, the receiver must invert it.
    intro s₀
    by_contra hs₀
    set g' := Function.update g (f s₀) s₀
    have hg'ne : g' ≠ g := by
      intro h
      have := congrFun h (f s₀)
      simp [g'] at this
      exact hs₀ this.symm
    have hgt : payoff p f g < payoff p f g' := by
      unfold payoff
      apply Finset.sum_lt_sum
      · intro s _
        by_cases hs : s = s₀
        · subst hs; simp [g', hs₀, (hp s).le]
        · have : f s ≠ f s₀ := fun h => hs (hinj h)
          simp [g', Function.update_of_ne this]
      · exact ⟨s₀, Finset.mem_univ _, by simp [g', hs₀, hp s₀]⟩
    have := hg g' hg'ne
    linarith
  · intro hsys
    have hfinj : Function.Injective f := fun a b hab => by
      have := congrArg g hab
      rwa [hsys a, hsys b] at this
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
    have hginj : Function.Injective g := fun m₁ m₂ h => by
      obtain ⟨s₁, rfl⟩ := hfsurj m₁
      obtain ⟨s₂, rfl⟩ := hfsurj m₂
      rw [hsys s₁, hsys s₂] at h
      rw [h]
    rw [IsStrictNash, payoff_signalling hsys]
    constructor
    · intro f' hf'
      obtain ⟨s₀, hs₀⟩ : ∃ s₀, f' s₀ ≠ f s₀ := by
        by_contra h
        push Not at h
        exact hf' (funext h)
      refine payoff_lt_total hp f' g (s₀ := s₀) ?_
      intro h
      apply hs₀
      apply hginj
      rw [h, hsys s₀]
    · intro g' hg'
      obtain ⟨m, hm⟩ : ∃ m, g' m ≠ g m := by
        by_contra h
        push Not at h
        exact hg' (funext h)
      obtain ⟨s₀, rfl⟩ := hfsurj m
      refine payoff_lt_total hp f g' (s₀ := s₀) ?_
      rwa [hsys s₀] at hm

/-- ILLUSTRATION. With at least two states and the uniform prior, always sending signal
`0` and always taking act `0` is a Nash equilibrium that is not a signalling system. -/
theorem pooling_nash_not_strict (hn : 2 ≤ n) :
    let z : Fin n := ⟨0, by omega⟩
    let p : Fin n → ℝ := fun _ => (n : ℝ)⁻¹
    IsNash p (fun _ => z) (fun _ => z) ∧ ¬ IsSignallingSystem (fun _ => z) (fun _ => z) ∧
      ¬ IsStrictNash p (fun _ => z) (fun _ => z) := by
  intro z p
  have hpos : ∀ s, 0 < p s := fun _ => by
    have : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact inv_pos.mpr this
  -- Every profile in which the receiver always takes act `z` earns `p z`.
  have hrecv : ∀ f' : Fin n → Fin n, payoff p f' (fun _ => z) = p z := by
    intro f'
    unfold payoff
    rw [Finset.sum_ite_eq (Finset.univ) z]
    simp
  -- Against a constant sender, every receiver strategy earns `p` of a single state.
  have hsend : ∀ g' : Fin n → Fin n, payoff p (fun _ => z) g' = p (g' z) := by
    intro g'
    unfold payoff
    simp only
    rw [Finset.sum_ite_eq (Finset.univ) (g' z)]
    simp
  have hnotsys : ¬ IsSignallingSystem (fun _ => z) (fun _ => z) := by
    intro h
    have := h ⟨1, by omega⟩
    simp [z] at this
  refine ⟨⟨fun f' => by rw [hrecv, hrecv], fun g' => by rw [hsend, hsend]⟩, hnotsys, ?_⟩
  intro h
  exact hnotsys ((isStrictNash_iff_isSignallingSystem hpos _ _).mp h)

end

end Unification.Signalling.GameTheory.Lewis

#print axioms Unification.Signalling.GameTheory.Lewis.payoff_signalling
#print axioms Unification.Signalling.GameTheory.Lewis.payoff_lt_total
#print axioms Unification.Signalling.GameTheory.Lewis.isStrictNash_iff_isSignallingSystem
#print axioms Unification.Signalling.GameTheory.Lewis.pooling_nash_not_strict
