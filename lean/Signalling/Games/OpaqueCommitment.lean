/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Signalling.Games.Commitment
import Unification.Signalling.SelfOpaque

set_option linter.unusedSectionVars false

/-!
# Commitment seen through an imperfect record loses its value (pure strategies)

The leader chooses an action `a`; the follower does not see `a` but a signal `s` drawn from a
channel `κ.kernel a` (upstream `SelfOpaque.SelfChannel`), and chooses `σ s`. Payoffs are
expected over the signal. A pure equilibrium is a leader action `a` and a follower rule `σ`
from which neither gains by deviating.

* `follower_best_reply`: in a pure equilibrium the follower's choice after every signal that
  can occur is a best reply to the leader's equilibrium action.
* `opaque_collapse` (unobserved commitment): if the channel is opaque (upstream
  `SelfOpaque.IsOpaque`: its law does not depend on the action) and that best reply `b` is
  unique, `(a, b)` is a pure Nash equilibrium of the simultaneous game and the leader earns
  `u₁ a b`.
* `fullSupport_collapse` (imperfectly observed commitment, Bagwell): the same conclusion when
  every signal has positive probability under every action, however informative the channel;
  then the follower plays `b` after every signal. `simultaneous_to_imperfect` is the converse: every pure Nash equilibrium of the
  simultaneous game is a pure equilibrium of the imperfectly observed game, whatever the channel.
* `example_observed`, `example_opaque`, `example_fullSupport`: in `Commitment.exGame`, with the
  identity channel (the follower sees the action) the leader has a pure equilibrium paying
  `2`; with any opaque channel, and with any full-support channel, every pure equilibrium pays
  her `1`, the simultaneous-game payoff.

So a full-support imperfect record of the commitment returns the leader to the simultaneous game,
in pure strategies. Not formalised: mixed-strategy equilibria of the imperfectly observed game, which can
approximate the commitment payoff (van Damme & Hurkens 1997).

## References
* K. Bagwell, *Commitment and observability in games*, Games Econ. Behav. 8 (1995), 271–280.
* E. van Damme & S. Hurkens, *Games with imperfectly observable commitment*, Games Econ.
  Behav. 21 (1997), 282–308.
-/

open Finset Unification.Landauer Unification.Signalling.SelfOpaque

namespace Unification.Signalling.GameTheory.OpaqueCommitment

noncomputable section

variable {A B ι : Type*} [Fintype A] [Fintype ι] [DecidableEq ι]

/-- DEFINITION. Expected payoff when the leader plays `a` and the follower uses `σ` on the
signal. -/
def U (κ : SelfChannel A ι) (u : A → B → ℝ) (a : A) (σ : ι → B) : ℝ :=
  ∑ s, (κ.kernel a).prob s * u a (σ s)

/-- DEFINITION. Pure equilibrium of the imperfectly observed leader game. -/
def IsPureEq (κ : SelfChannel A ι) (u₁ u₂ : A → B → ℝ) (a : A) (σ : ι → B) : Prop :=
  (∀ a', U κ u₁ a' σ ≤ U κ u₁ a σ) ∧ (∀ σ', U κ u₂ a σ' ≤ U κ u₂ a σ)

/-- DEFINITION. Every signal has positive probability under every action. -/
def FullSupport (κ : SelfChannel A ι) : Prop := ∀ a s, 0 < (κ.kernel a).prob s

theorem U_const (κ : SelfChannel A ι) (u : A → B → ℝ) (a : A) (b : B) :
    U κ u a (fun _ => b) = u a b := by
  unfold U
  rw [← Finset.sum_mul, (κ.kernel a).sum_eq_one, one_mul]

/-- BRIDGE. After every signal that has positive probability under the equilibrium action,
the follower best-replies to that action. -/
theorem follower_best_reply {κ : SelfChannel A ι} {u₁ u₂ : A → B → ℝ}
    {a : A} {σ : ι → B} (h : IsPureEq κ u₁ u₂ a σ) {s : ι} (hpos : 0 < (κ.kernel a).prob s)
    (b : B) :
    u₂ a b ≤ u₂ a (σ s) := by
  have hdev := h.2 (Function.update σ s b)
  have hdiff : U κ u₂ a (Function.update σ s b) - U κ u₂ a σ =
      (κ.kernel a).prob s * (u₂ a b - u₂ a (σ s)) := by
    unfold U
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
    · rw [Function.update_self]; ring
    · intro t _ hts
      rw [Function.update_of_ne hts]; ring
    · intro hs; exact absurd (Finset.mem_univ s) hs
  by_contra hlt
  push Not at hlt
  have : 0 < (κ.kernel a).prob s * (u₂ a b - u₂ a (σ s)) := mul_pos hpos (by linarith)
  linarith

/-- BRIDGE (Bagwell 1995, pure strategies). With full support and a unique best reply `b` to
the equilibrium action, the follower plays `b` after every signal, `(a, b)` is a pure Nash
equilibrium of the simultaneous game, and the leader earns `u₁ a b`. -/
theorem fullSupport_collapse {κ : SelfChannel A ι} (hfs : FullSupport κ) {u₁ u₂ : A → B → ℝ}
    {a : A} {σ : ι → B} (h : IsPureEq κ u₁ u₂ a σ) {b : B}
    (huniq : ∀ b', b' ≠ b → u₂ a b' < u₂ a b) :
    σ = (fun _ => b) ∧ ((∀ a', u₁ a' b ≤ u₁ a b) ∧ (∀ b', u₂ a b' ≤ u₂ a b)) ∧
      U κ u₁ a σ = u₁ a b := by
  have hσ : σ = fun _ => b := by
    funext s
    by_contra hne
    linarith [huniq (σ s) hne, follower_best_reply h (hfs a s) b]
  subst hσ
  refine ⟨rfl, ⟨fun a' => ?_, fun b' => ?_⟩, U_const κ u₁ a b⟩
  · have := h.1 a'
    rwa [U_const, U_const] at this
  · by_cases hb : b' = b
    · rw [hb]
    · exact (huniq b' hb).le

/-- BRIDGE. Every pure Nash equilibrium of the simultaneous game is a pure equilibrium of the
imperfectly observed game, for every channel. -/
theorem simultaneous_to_imperfect (κ : SelfChannel A ι) {u₁ u₂ : A → B → ℝ} {a : A} {b : B}
    (h₁ : ∀ a', u₁ a' b ≤ u₁ a b) (h₂ : ∀ b', u₂ a b' ≤ u₂ a b) :
    IsPureEq κ u₁ u₂ a (fun _ => b) := by
  refine ⟨fun a' => by rw [U_const, U_const]; exact h₁ a', fun σ' => ?_⟩
  rw [U_const]
  unfold U
  calc ∑ s, (κ.kernel a).prob s * u₂ a (σ' s) ≤ ∑ s, (κ.kernel a).prob s * u₂ a b :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h₂ _) ((κ.kernel a).nonneg s)
    _ = u₂ a b := by rw [← Finset.sum_mul, (κ.kernel a).sum_eq_one, one_mul]

/-- A rule that plays `b` on the support of a signal law gives payoff `f b`. -/
theorem sum_on_support (p : ProbDist ι) (f : B → ℝ) {σ : ι → B} {b : B}
    (hσ : ∀ s, 0 < p.prob s → σ s = b) : ∑ s, p.prob s * f (σ s) = f b := by
  calc ∑ s, p.prob s * f (σ s) = ∑ s, p.prob s * f b := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rcases (p.nonneg s).lt_or_eq with hs | hs
        · rw [hσ s hs]
        · rw [← hs, zero_mul, zero_mul]
    _ = f b := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

/-- BRIDGE (unobserved commitment). If the channel is opaque (its law does not depend on the
leader's action, upstream `SelfOpaque.IsOpaque`) and the follower's best reply `b` to the
equilibrium action is unique, then in every pure equilibrium the follower plays `b` after every
signal that can occur, `(a, b)` is a pure Nash equilibrium of the simultaneous game, and the
leader earns `u₁ a b`. -/
theorem opaque_collapse {κ : SelfChannel A ι} (hop : IsOpaque κ) {u₁ u₂ : A → B → ℝ}
    {a : A} {σ : ι → B} (h : IsPureEq κ u₁ u₂ a σ) {b : B}
    (huniq : ∀ b', b' ≠ b → u₂ a b' < u₂ a b) :
    (∀ s, 0 < (κ.kernel a).prob s → σ s = b) ∧
      ((∀ a', u₁ a' b ≤ u₁ a b) ∧ (∀ b', u₂ a b' ≤ u₂ a b)) ∧ U κ u₁ a σ = u₁ a b := by
  have hsupp : ∀ s, 0 < (κ.kernel a).prob s → σ s = b := by
    intro s hs
    by_contra hne
    linarith [huniq (σ s) hne, follower_best_reply h hs b]
  have hU : ∀ a', U κ u₁ a' σ = u₁ a' b := by
    intro a'
    unfold U
    rw [hop a' a]
    exact sum_on_support (κ.kernel a) (u₁ a') hsupp
  refine ⟨hsupp, ⟨fun a' => ?_, fun b' => ?_⟩, hU a⟩
  · have := h.1 a'
    rwa [hU, hU] at this
  · by_cases hb : b' = b
    · rw [hb]
    · exact (huniq b' hb).le

/-! ### The example -/

open Commitment in
/-- PROVED. With the identity channel (the follower sees the action), "down" with the
follower matching what it sees is a pure equilibrium paying the leader `2`. -/
theorem example_observed :
    IsPureEq (identityChannel : SelfChannel (Fin 2) (Fin 2)) exGame.u₁ exGame.u₂ 1 id ∧
      U (identityChannel : SelfChannel (Fin 2) (Fin 2)) exGame.u₁ 1 id = 2 := by
  have hU : ∀ (u : Fin 2 → Fin 2 → ℝ) (a : Fin 2) (σ : Fin 2 → Fin 2),
      U (identityChannel : SelfChannel (Fin 2) (Fin 2)) u a σ = u a (σ a) := by
    intro u a σ
    simp [U, identityChannel, ProbDist.pointMass]
  refine ⟨⟨fun a' => ?_, fun σ' => ?_⟩, ?_⟩
  · rw [hU, hU]; fin_cases a' <;> simp [exGame]
  · rw [hU, hU]; simp only [id, exGame]; split_ifs <;> norm_num
  · rw [hU]; simp [exGame]

open Commitment in
/-- PROVED. With any full-support channel, every pure equilibrium of the imperfectly observed game has the
leader playing "up" and earning `1`, the payoff of the simultaneous game. -/
theorem example_fullSupport {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : SelfChannel (Fin 2) ι}
    (hfs : FullSupport κ) {a : Fin 2} {σ : ι → Fin 2} (h : IsPureEq κ exGame.u₁ exGame.u₂ a σ) :
    a = 0 ∧ U κ exGame.u₁ a σ = 1 := by
  have huniq : ∀ b', b' ≠ a → exGame.u₂ a b' < exGame.u₂ a a := by
    intro b' hb'
    simp [exGame, Ne.symm hb']
  obtain ⟨_, ⟨h₁, _⟩, hU⟩ := fullSupport_collapse hfs h huniq
  have ha : a = 0 := by
    by_contra ha
    have ha1 : a = 1 := by fin_cases a <;> simp_all
    subst ha1
    have := h₁ 0
    simp [exGame] at this
    linarith
  subst ha
  exact ⟨rfl, by rw [hU]; simp [exGame]⟩

open Commitment in
/-- PROVED (non-vacuity). The channel that reports a uniformly random bit whatever the action
has full support, and "up" with the follower always playing "left" is a pure equilibrium of
the imperfectly observed game under it. -/
theorem example_fullSupport_exists :
    FullSupport (⟨fun _ => ProbDist.uniform⟩ : SelfChannel (Fin 2) (Fin 2)) ∧
      IsPureEq (⟨fun _ => ProbDist.uniform⟩ : SelfChannel (Fin 2) (Fin 2)) exGame.u₁ exGame.u₂ 0
        (fun _ => 0) := by
  refine ⟨fun a s => ?_, simultaneous_to_imperfect _ (fun a' => ?_) (fun b' => ?_)⟩
  · show (0 : ℝ) < (Fintype.card (Fin 2) : ℝ)⁻¹
    norm_num
  · fin_cases a' <;> simp [exGame]
  · fin_cases b' <;> simp [exGame]

open Commitment in
/-- PROVED. With any opaque channel, every pure equilibrium has the leader playing "up" and
earning `1`, the payoff of the simultaneous game. -/
theorem example_opaque {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : SelfChannel (Fin 2) ι}
    (hop : IsOpaque κ) {a : Fin 2} {σ : ι → Fin 2} (h : IsPureEq κ exGame.u₁ exGame.u₂ a σ) :
    a = 0 ∧ U κ exGame.u₁ a σ = 1 := by
  have huniq : ∀ b', b' ≠ a → exGame.u₂ a b' < exGame.u₂ a a := by
    intro b' hb'
    simp [exGame, Ne.symm hb']
  obtain ⟨_, ⟨h₁, _⟩, hU⟩ := opaque_collapse hop h huniq
  have ha : a = 0 := by
    by_contra ha
    have ha1 : a = 1 := by fin_cases a <;> simp_all
    subst ha1
    have := h₁ 0
    simp [exGame] at this
    linarith
  subst ha
  exact ⟨rfl, by rw [hU]; simp [exGame]⟩

open Commitment in
/-- PROVED (non-vacuity). Under the opaque channel that always reports `0`, "up" with the
follower always playing "left" is a pure equilibrium. -/
theorem example_opaque_exists :
    IsOpaque (opaquePointChannel 0 : SelfChannel (Fin 2) (Fin 2)) ∧
      IsPureEq (opaquePointChannel 0 : SelfChannel (Fin 2) (Fin 2)) exGame.u₁ exGame.u₂ 0
        (fun _ => 0) := by
  refine ⟨opaquePointChannel_opaque 0, simultaneous_to_imperfect _ (fun a' => ?_) (fun b' => ?_)⟩
  · fin_cases a' <;> simp [exGame]
  · fin_cases b' <;> simp [exGame]

end

end Unification.Signalling.GameTheory.OpaqueCommitment

#print axioms Unification.Signalling.GameTheory.OpaqueCommitment.follower_best_reply
#print axioms Unification.Signalling.GameTheory.OpaqueCommitment.fullSupport_collapse
#print axioms Unification.Signalling.GameTheory.OpaqueCommitment.opaque_collapse
#print axioms Unification.Signalling.GameTheory.OpaqueCommitment.simultaneous_to_imperfect
#print axioms Unification.Signalling.GameTheory.OpaqueCommitment.example_observed
#print axioms Unification.Signalling.GameTheory.OpaqueCommitment.example_fullSupport
#print axioms Unification.Signalling.GameTheory.OpaqueCommitment.example_opaque
#print axioms Unification.Signalling.GameTheory.OpaqueCommitment.example_fullSupport_exists
#print axioms Unification.Signalling.GameTheory.OpaqueCommitment.example_opaque_exists
