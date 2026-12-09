/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Logic.Function.Basic
import Mathlib.Data.List.Basic

set_option linter.unusedSectionVars false

/-!
# The one-shot deviation principle, and the chain store on the standard definition

**General part.** A finite-horizon game of perfect information with pure strategies and a fixed
action set `A`: a history is a list of moves; at a history `h` with `|h| < N` the player
`turn h` moves; after `N` moves player `i` receives `u i h`. A profile `σ : List A → A` names the
move at every history. `val N u σ i h` is player `i`'s payoff when play starts at `h` and follows
`σ`.

* `IsSPE` (the standard definition): at every history, no player gains from any strategy that
  differs from `σ` at any number of that player's own histories.
* `OneShot`: at every history before the end, the player to move does not gain by changing the
  move at that history alone.
* `oneShot_iff` (BRIDGE): the two are equivalent.

**Chain store.** Selten's chain store as such a game: `2N` moves, the entrant of round `k` moves
at even length `2k` (`true` = enter), the incumbent at odd length (`true` = fight). After "stay
out" the incumbent still makes a move, which affects no payoff; nothing is claimed about the
move there.

* `chain_store_spe` (BRIDGE): if `pFight < pAcc` and `0 < eAcc`, in every subgame-perfect
  profile, at every entrant history, the entrant enters and the incumbent, after entry,
  accommodates.
* `accommodate_isSPE` (PROVED): if `pFight ≤ pAcc` and `0 ≤ eAcc`, the profile "always enter,
  always accommodate" is subgame perfect, so the previous result is not vacuous.

## References
* D. Fudenberg & J. Tirole, *Game Theory*, MIT Press (1991) (one-stage deviation principle for
  finite-horizon games).
* R. Selten, *The chain store paradox*, Theory and Decision 9 (1978), 127–159.
-/

namespace Unification.Signalling.GameTheory.OneShotDeviation

section General

variable {ι A : Type*}

/-- DEFINITION. Play `r` more moves from `h` under `σ`. -/
def play (σ : List A → A) : ℕ → List A → List A
  | 0, h => h
  | r + 1, h => play σ r (h ++ [σ h])

/-- DEFINITION. Player `i`'s payoff from history `h` under `σ`, in a game of `N` moves. -/
def val (N : ℕ) (u : ι → List A → ℝ) (σ : List A → A) (i : ι) (h : List A) : ℝ :=
  u i (play σ (N - h.length) h)

/-- DEFINITION. `τ` differs from `σ` only at histories where `i` moves. -/
def Deviation (turn : List A → ι) (i : ι) (σ τ : List A → A) : Prop :=
  ∀ g, turn g ≠ i → τ g = σ g

/-- DEFINITION. Subgame perfection: at every history, no player gains from any deviation. -/
def IsSPE (N : ℕ) (turn : List A → ι) (u : ι → List A → ℝ) (σ : List A → A) : Prop :=
  ∀ h : List A, h.length ≤ N → ∀ i τ, Deviation turn i σ τ → val N u τ i h ≤ val N u σ i h

open Classical in
/-- DEFINITION. No profitable one-shot deviation: changing the move at a single history `h` does
not help the player who moves there. -/
def OneShot (N : ℕ) (turn : List A → ι) (u : ι → List A → ℝ) (σ : List A → A) : Prop :=
  ∀ h : List A, h.length < N → ∀ a : A,
    val N u (Function.update σ h a) (turn h) h ≤ val N u σ (turn h) h

/-- PROVED. Play from `h` depends only on the profile at histories at least as long as `h`. -/
theorem play_congr {σ τ : List A → A} : ∀ (r : ℕ) (h : List A),
    (∀ g : List A, h.length ≤ g.length → τ g = σ g) → play τ r h = play σ r h
  | 0, _, _ => rfl
  | r + 1, h, hag => by
    simp only [play]
    rw [hag h le_rfl]
    refine play_congr r _ fun g hg => hag g ?_
    simp only [List.length_append, List.length_singleton] at hg
    omega

/-- PROVED. Play extends the history. -/
theorem play_prefix (σ : List A → A) : ∀ (r : ℕ) (h : List A), ∃ t, play σ r h = h ++ t
  | 0, h => ⟨[], by simp [play]⟩
  | r + 1, h => by
    obtain ⟨t, ht⟩ := play_prefix σ r (h ++ [σ h])
    exact ⟨[σ h] ++ t, by simp [play, ht]⟩

/-- PROVED. One step of play. -/
theorem val_succ {N : ℕ} {u : ι → List A → ℝ} {σ : List A → A} {i : ι} {h : List A}
    (hh : h.length < N) : val N u σ i h = val N u σ i (h ++ [σ h]) := by
  unfold val
  have : N - h.length = (N - (h ++ [σ h]).length) + 1 := by
    simp only [List.length_append, List.length_singleton]; omega
  rw [this]
  rfl

open Classical in
/-- PROVED. A one-shot deviation to `a` at `h` is worth what `σ` gives from `h ++ [a]`. -/
theorem val_update {N : ℕ} {u : ι → List A → ℝ} {σ : List A → A} {i : ι} {h : List A}
    (hh : h.length < N) (a : A) :
    val N u (Function.update σ h a) i h = val N u σ i (h ++ [a]) := by
  rw [val_succ hh, Function.update_self]
  unfold val
  congr 1
  apply play_congr
  intro g hg
  have hne : g ≠ h := by
    rintro rfl
    simp only [List.length_append, List.length_singleton] at hg
    omega
  exact Function.update_of_ne hne _ _

open Classical in
/-- PROVED. The one-shot condition, read as a comparison of continuations. -/
theorem OneShot.apply {N : ℕ} {turn : List A → ι} {u : ι → List A → ℝ} {σ : List A → A}
    (hO : OneShot N turn u σ) {h : List A} (hh : h.length < N) (a : A) :
    val N u σ (turn h) (h ++ [a]) ≤ val N u σ (turn h) h := by
  have := hO h hh a
  rwa [val_update hh] at this

open Classical in
/-- BRIDGE (one-shot deviation principle). In a finite-horizon game of perfect information, a
profile is subgame perfect iff no one-shot deviation is profitable. -/
theorem oneShot_iff {N : ℕ} {turn : List A → ι} {u : ι → List A → ℝ} {σ : List A → A} :
    IsSPE N turn u σ ↔ OneShot N turn u σ := by
  constructor
  · intro hS h hh a
    apply hS h hh.le
    intro g hg
    have hne : g ≠ h := by rintro rfl; exact hg rfl
    exact Function.update_of_ne hne _ _
  · intro hO
    have key : ∀ (r : ℕ) (h : List A), h.length + r = N → ∀ i τ, Deviation turn i σ τ →
        val N u τ i h ≤ val N u σ i h := by
      intro r
      induction r with
      | zero =>
        intro h hh i τ _
        unfold val
        rw [show N - h.length = 0 by omega]
        exact le_rfl
      | succ r ih =>
        intro h hh i τ hτ
        have hlt : h.length < N := by omega
        rw [val_succ (σ := τ) hlt]
        have hlen : ∀ x, (h ++ [x]).length + r = N := by
          intro x; simp only [List.length_append, List.length_singleton]; omega
        refine le_trans (ih _ (hlen _) i τ hτ) ?_
        by_cases hi : turn h = i
        · subst hi
          exact hO.apply hlt (τ h)
        · rw [hτ h hi, ← val_succ hlt]
    intro h hh i τ hτ
    exact key (N - h.length) h (by omega) i τ hτ

end General

section ChainStore

/-- DEFINITION. Players: the incumbent and the entrant of each round. -/
inductive Pl
  | inc
  | ent (k : ℕ)

/-- DEFINITION. Stage payoffs, as in `ChainStore`. -/
structure Payoffs where
  pOut : ℝ
  pAcc : ℝ
  pFight : ℝ
  eAcc : ℝ
  eFight : ℝ

variable (P : Payoffs)

/-- DEFINITION. Entrant `k` moves at length `2k`; the incumbent at odd lengths. -/
def turn (h : List Bool) : Pl := if h.length % 2 = 0 then .ent (h.length / 2) else .inc

/-- DEFINITION. The incumbent's payoff from one round (entry `e`, fight `f`). -/
def stage (e f : Bool) : ℝ := if e then (if f then P.pFight else P.pAcc) else P.pOut

/-- DEFINITION. The incumbent's total over the rounds of a history. -/
def incTotal : List Bool → ℝ
  | e :: f :: t => stage P e f + incTotal t
  | _ => 0

/-- DEFINITION. Entrant `k`'s payoff: `0` out, `eAcc` if accommodated, `eFight` if fought. -/
def entTotal (k : ℕ) (h : List Bool) : ℝ :=
  if h.getD (2 * k) false then (if h.getD (2 * k + 1) false then P.eFight else P.eAcc) else 0

/-- DEFINITION. Terminal payoffs. -/
def u : Pl → List Bool → ℝ
  | .inc, h => incTotal P h
  | .ent k, h => entTotal P k h

theorem getD_mid (h t : List Bool) (x : Bool) : (h ++ x :: t).getD h.length false = x := by
  induction h with
  | nil => simp
  | cons y h _ => simp

theorem incTotal_append : ∀ (n : ℕ) (h g : List Bool), h.length = 2 * n →
    incTotal P (h ++ g) = incTotal P h + incTotal P g
  | 0, [], g, _ => by simp [incTotal]
  | 0, _ :: _, _, hh => by simp only [List.length_cons] at hh; omega
  | n + 1, [], _, hh => by simp only [List.length_nil] at hh; omega
  | n + 1, [_], _, hh => by simp only [List.length_singleton] at hh; omega
  | n + 1, e :: f :: t, g, hh => by
    simp only [List.cons_append, incTotal]
    rw [incTotal_append n t g (by simp only [List.length_cons] at hh; omega)]
    ring

theorem incTotal_pair (h : List Bool) (hh : h.length % 2 = 0) (e f : Bool) (t : List Bool) :
    incTotal P (h ++ [e, f] ++ t) = incTotal P h + stage P e f + incTotal P t := by
  have h1 := incTotal_append P (h.length / 2) h [e, f] (by omega)
  have h2 := incTotal_append P (h.length / 2 + 1) (h ++ [e, f]) t (by simp; omega)
  rw [h2, h1]
  simp [incTotal]

theorem entTotal_at (h : List Bool) (hh : h.length % 2 = 0) (e f : Bool) (t : List Bool) :
    entTotal P (h.length / 2) (h ++ [e, f] ++ t) =
      if e then (if f then P.eFight else P.eAcc) else 0 := by
  have h2 : 2 * (h.length / 2) = h.length := by omega
  have ea : (h ++ [e, f] ++ t).getD h.length false = e := by
    simp
  have fa : (h ++ [e, f] ++ t).getD (h.length + 1) false = f := by
    simp
  unfold entTotal
  rw [h2, ea, fa]

variable {P}

/-- BRIDGE (Selten 1978), on the standard definition of subgame perfection. If fighting pays
the incumbent less than accommodating and accommodated entry pays the entrant, then in every
subgame-perfect profile of the `N`-round chain store, at every history where an entrant moves,
the entrant enters and the incumbent, after that entry, accommodates. -/
theorem chain_store_spe (hfa : P.pFight < P.pAcc) (heA : 0 < P.eAcc) {N : ℕ}
    {σ : List Bool → Bool} (hσ : IsSPE (2 * N) turn (u P) σ) (h : List Bool)
    (hh : h.length < 2 * N) (he : h.length % 2 = 0) :
    σ h = true ∧ σ (h ++ [true]) = false := by
  have hO := oneShot_iff.mp hσ
  have key : ∀ r, r ≤ N → ∀ h : List Bool, h.length = 2 * N - 2 * r →
      val (2 * N) (u P) σ .inc h = incTotal P h + r * P.pAcc ∧
        (0 < r → σ h = true ∧ σ (h ++ [true]) = false) := by
    intro r
    induction r with
    | zero =>
      intro _ h hh
      refine ⟨?_, fun h0 => absurd h0 (lt_irrefl 0)⟩
      unfold val
      rw [show 2 * N - h.length = 0 by omega]
      simp [play, u]
    | succ r ih =>
      intro hr h hh
      have hev : h.length % 2 = 0 := by omega
      -- continuation values after a complete round
      have hc : ∀ e f : Bool, val (2 * N) (u P) σ .inc (h ++ [e, f]) =
          incTotal P h + stage P e f + r * P.pAcc := by
        intro e f
        rw [(ih (by omega) (h ++ [e, f]) (by simp; omega)).1]
        have := incTotal_pair P h hev e f []
        simp only [List.append_nil] at this
        rw [this]
        simp [incTotal]
      -- the incumbent's node after entry
      have hinc_turn : turn (h ++ [true]) = .inc := by
        have : ¬ ((h.length + 1) % 2 = 0) := by omega
        simp [turn, this]
      have hlt1 : (h ++ [true]).length < 2 * N := by simp; omega
      have hf : σ (h ++ [true]) = false := by
        by_contra hft
        simp only [Bool.not_eq_false] at hft
        have hos := hO.apply hlt1 false
        rw [hinc_turn, val_succ hlt1, hft] at hos
        simp only [List.append_assoc, List.singleton_append] at hos
        rw [hc, hc] at hos
        simp [stage] at hos
        linarith
      -- the entrant's node
      set k := h.length / 2 with hk
      have hent_turn : turn h = .ent k := by simp [turn, hev, hk]
      have hlt0 : h.length < 2 * N := by omega
      have vout : val (2 * N) (u P) σ (.ent k) (h ++ [false]) = 0 := by
        unfold val
        obtain ⟨t, ht⟩ := play_prefix σ (2 * N - (h ++ [false]).length) (h ++ [false])
        rw [ht]
        simp only [u, entTotal]
        have : 2 * k = h.length := by omega
        rw [this]
        have := getD_mid h t false
        simp only [List.append_assoc, List.singleton_append]
        rw [this]
        simp
      have vin : val (2 * N) (u P) σ (.ent k) (h ++ [true]) = P.eAcc := by
        rw [val_succ hlt1, hf]
        unfold val
        obtain ⟨t, ht⟩ := play_prefix σ (2 * N - (h ++ [true] ++ [false]).length)
          (h ++ [true] ++ [false])
        rw [ht]
        simp only [u]
        have := entTotal_at P h hev true false t
        simp only [List.append_assoc, List.singleton_append] at this ⊢
        rw [hk, this]
        simp
      have hen : σ h = true := by
        by_contra het
        simp only [Bool.not_eq_true] at het
        have hos := hO.apply hlt0 true
        rw [hent_turn, val_succ hlt0, het, vin, vout] at hos
        linarith
      refine ⟨?_, fun _ => ⟨hen, hf⟩⟩
      rw [val_succ hlt0, hen, val_succ hlt1, hf]
      simp only [List.append_assoc, List.singleton_append]
      rw [hc]
      simp [stage]
      ring
  have := key (N - h.length / 2) (by omega) h (by omega)
  exact this.2 (by omega)

/-- DEFINITION. Always enter, always accommodate (`true` at even lengths, `false` at odd). -/
def accommodate (h : List Bool) : Bool := decide (h.length % 2 = 0)

/-- DEFINITION. `r` rounds of entry and accommodation. -/
def rep : ℕ → List Bool
  | 0 => []
  | r + 1 => true :: false :: rep r

theorem rep_length (r : ℕ) : (rep r).length = 2 * r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [rep, ih]; ring

theorem play_acc_even : ∀ (r : ℕ) (h : List Bool), h.length % 2 = 0 →
    play accommodate (2 * r) h = h ++ rep r
  | 0, h, _ => by simp [play, rep]
  | r + 1, h, hh => by
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring]
    simp only [play]
    have e1 : accommodate h = true := by simp [accommodate, hh]
    have e2 : accommodate (h ++ [true]) = false := by
      have : ¬ ((h.length + 1) % 2 = 0) := by omega
      simp [accommodate, this]
    rw [e1, e2, play_acc_even r _ (by simp; omega)]
    simp [rep]

theorem play_acc_odd (r : ℕ) (h : List Bool) (hh : h.length % 2 = 0) (e : Bool) :
    play accommodate (2 * r + 1) (h ++ [e]) = h ++ [e, false] ++ rep r := by
  simp only [play]
  have e2 : accommodate (h ++ [e]) = false := by
    have : ¬ ((h.length + 1) % 2 = 0) := by omega
    simp [accommodate, this]
  rw [e2, play_acc_even r _ (by simp; omega)]
  simp

theorem incTotal_rep (r : ℕ) : incTotal P (rep r) = r * P.pAcc := by
  induction r with
  | zero => simp [rep, incTotal]
  | succ r ih => simp only [rep, incTotal, stage, ih]; simp; ring

/-- PROVED. Always entering and always accommodating is subgame perfect (standard definition). -/
theorem accommodate_isSPE (hfa : P.pFight ≤ P.pAcc) (heA : 0 ≤ P.eAcc) (N : ℕ) :
    IsSPE (2 * N) turn (u P) accommodate := by
  rw [oneShot_iff]
  intro h hh a
  rw [val_update hh]
  rcases Nat.mod_two_eq_zero_or_one h.length with hev | hodd
  · -- an entrant moves
    have ht : turn h = .ent (h.length / 2) := by simp [turn, hev]
    rw [ht, val_succ hh]
    have hacc : accommodate h = true := by simp [accommodate, hev]
    rw [hacc]
    have hv : ∀ x : Bool, val (2 * N) (u P) accommodate (.ent (h.length / 2)) (h ++ [x]) =
        if x then P.eAcc else 0 := by
      intro x
      unfold val
      have hr : 2 * N - (h ++ [x]).length = 2 * (N - h.length / 2 - 1) + 1 := by simp; omega
      rw [hr, play_acc_odd _ h hev x]
      simp only [u]
      rw [entTotal_at P h hev x false]
      cases x <;> simp
    rw [hv, hv]
    cases a <;> simp [heA]
  · -- the incumbent moves
    have hne : h ≠ [] := by rintro rfl; simp at hodd
    obtain ⟨g, e, rfl⟩ : ∃ g e, h = g ++ [e] := ⟨h.dropLast, h.getLast hne,
      (List.dropLast_append_getLast hne).symm⟩
    have hg : g.length % 2 = 0 := by simp at hodd; omega
    have ht : turn (g ++ [e]) = .inc := by
      have : ¬ ((g.length + 1) % 2 = 0) := by omega
      simp [turn, this]
    rw [ht, val_succ hh]
    have hacc : accommodate (g ++ [e]) = false := by
      have : ¬ ((g.length + 1) % 2 = 0) := by omega
      simp [accommodate, this]
    rw [hacc]
    have hv : ∀ x : Bool, val (2 * N) (u P) accommodate .inc (g ++ [e] ++ [x]) =
        incTotal P g + stage P e x + (N - g.length / 2 - 1 : ℕ) * P.pAcc := by
      intro x
      unfold val
      have hr : 2 * N - (g ++ [e] ++ [x]).length = 2 * (N - g.length / 2 - 1) := by
        simp at hh ⊢; omega
      rw [hr, List.append_assoc, List.singleton_append,
        play_acc_even _ _ (by simp; omega)]
      simp only [u]
      rw [show g ++ [e, x] ++ rep (N - g.length / 2 - 1) = g ++ [e, x] ++ rep _ from rfl,
        incTotal_pair P g hg e x _, incTotal_rep]
    rw [hv, hv]
    cases e <;> cases a <;> simp [stage, hfa]

end ChainStore

end Unification.Signalling.GameTheory.OneShotDeviation

#print axioms Unification.Signalling.GameTheory.OneShotDeviation.oneShot_iff
#print axioms Unification.Signalling.GameTheory.OneShotDeviation.chain_store_spe
#print axioms Unification.Signalling.GameTheory.OneShotDeviation.accommodate_isSPE
