/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Pointwise
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.unusedSectionVars false

/-!
# Rubinstein's alternating-offers bargaining: the subgame-perfect equilibrium is unique

`Rubinstein` characterises the stationary profile and leaves the derivation from subgame
perfection unformalised. This module proves it on the game itself, for all history-dependent
pure strategies. The game has an infinite horizon, so the one-shot principle of `OneShot`
(finite horizons) is not used; subgame perfection is stated directly, with deviations at any
number of nodes.

Two players, `false` (who proposes first) and `true`, split a surplus of `1`. Proposals alternate:
at a history `h` of rejected offers, player `prop h` proposes (`false` at even length). An offer
`x` is the proposer's own share (shares outside `[0, 1]` are clipped). The responder accepts or
rejects; after a rejection the other player proposes. Agreement after `k` rejections is worth
`δ_i^k` times player `i`'s share; perpetual disagreement is worth `0`. `0 < δ_i < 1`.

A profile names an offer at every history and a response to every offer at every history: all
pure strategies, depending on the whole history. `Un σ i n h` is player `i`'s payoff from `h`
when only the first `n` proposals can end the game; `U = ⨆ n, Un` is the payoff (agreement is
reached at some step and then `Un` is constant, or never and `Un = 0`). `W` is the payoff at a
response node. Subgame perfection (`IsSPE`): at every proposal node and every response node, no
player gains from any deviation at any number of its own nodes.

* `spe_value` (BRIDGE, Rubinstein 1982, by the argument of Shaked & Sutton 1984): in every
  subgame-perfect profile, at every history, the proposer's payoff is
  `xs p = (1 − δ_q)/(1 − δ_p δ_q)`; for the first proposer, `(1 − δ₂)/(1 − δ₁δ₂)`.
* `spe_unique` (BRIDGE): there is exactly one subgame-perfect profile, `stationary`: the proposer
  asks `xs p`, and the responder accepts exactly the offers that leave it at least `δ_q xs q`.
  Agreement is immediate. `stationary_isSPE` gives existence.
* `x1_strictMono_left`, `x1_strictAnti_right`: the first proposer's share rises with its own
  patience and falls with the other's. `x1_equal`, `x1_equal_tendsto`: with equal discounting the
  first proposer gets `1/(1 + δ)`, which tends to `1/2` as `δ → 1`.

## References
* A. Rubinstein, *Perfect equilibrium in a bargaining model*, Econometrica 50 (1982), 97–109.
* A. Shaked & J. Sutton, *Involuntary unemployment as a perfect equilibrium in a bargaining
  model*, Econometrica 52 (1984), 1351–1364.
-/

open Set Filter Topology

namespace Unification.Signalling.GameTheory.RubinsteinSPE

noncomputable section

/-- DEFINITION. The proposer at a history of rejected offers: `false` at even length. -/
def prop (h : List ℝ) : Bool := decide (h.length % 2 = 1)

/-- DEFINITION. A profile: an offer (the proposer's own share) at every history and a response
(`true` = accept) to every offer at every history. -/
structure Profile where
  offer : List ℝ → ℝ
  acc : List ℝ → ℝ → Bool

/-- DEFINITION. Shares are clipped to `[0, 1]`. -/
def clip (x : ℝ) : ℝ := max 0 (min 1 x)

/-- DEFINITION. Player `i`'s share when offer `x` made at `h` is accepted. -/
def share (i : Bool) (h : List ℝ) (x : ℝ) : ℝ := if i = prop h then clip x else 1 - clip x

variable (δ : Bool → ℝ)

/-- DEFINITION. Player `i`'s payoff from `h` when only the first `n` proposals can end the game. -/
def Un (σ : Profile) (i : Bool) : ℕ → List ℝ → ℝ
  | 0, _ => 0
  | n + 1, h => if σ.acc h (σ.offer h) then share i h (σ.offer h)
      else δ i * Un σ i n (h ++ [σ.offer h])

/-- DEFINITION. Player `i`'s payoff from the proposal node `h`. -/
def U (σ : Profile) (i : Bool) (h : List ℝ) : ℝ := ⨆ n, Un δ σ i n h

/-- DEFINITION. Player `i`'s payoff at the response node where `x` has been offered at `h`. -/
def W (σ : Profile) (i : Bool) (h : List ℝ) (x : ℝ) : ℝ :=
  if σ.acc h x then share i h x else δ i * U δ σ i (h ++ [x])

/-- DEFINITION. `τ` differs from `σ` only at player `i`'s nodes: its proposals, and its responses
(to offers made at histories where the other player proposes). -/
def Dev (i : Bool) (σ τ : Profile) : Prop :=
  (∀ h, prop h ≠ i → τ.offer h = σ.offer h) ∧ (∀ h x, prop h = i → τ.acc h x = σ.acc h x)

/-- DEFINITION. Subgame perfection: no profitable deviation at any proposal or response node. -/
def IsSPE (σ : Profile) : Prop :=
  ∀ i τ, Dev i σ τ → ∀ h, U δ τ i h ≤ U δ σ i h ∧ ∀ x, W δ τ i h x ≤ W δ σ i h x

/-- DEFINITION. The proposer's share in the equilibrium. -/
def xs (i : Bool) : ℝ := (1 - δ (!i)) / (1 - δ i * δ (!i))

/-- DEFINITION. The stationary profile. -/
def stationary : Profile where
  offer h := xs δ (prop h)
  acc h x := decide (δ (!prop h) * xs δ (!prop h) ≤ 1 - clip x)

variable {δ}

/-- PROVED. Auxiliary step. -/
theorem prop_append (h : List ℝ) (x : ℝ) : prop (h ++ [x]) = !prop h := by
  unfold prop
  simp only [List.length_append, List.length_singleton]
  rcases Nat.mod_two_eq_zero_or_one h.length with e | e
  · have : (h.length + 1) % 2 = 1 := by omega
    simp [e, this]
  · have : (h.length + 1) % 2 = 0 := by omega
    simp [e, this]

/-- PROVED. Auxiliary step. -/
theorem clip_mem (x : ℝ) : 0 ≤ clip x ∧ clip x ≤ 1 := by
  unfold clip
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- PROVED. Auxiliary step. -/
theorem clip_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clip x = x := by
  unfold clip; rw [min_eq_right h1, max_eq_right h0]

/-- PROVED. Auxiliary step. -/
theorem eq_of_clip {x : ℝ} (h0 : 0 < clip x) (h1 : clip x < 1) : x = clip x := by
  unfold clip at *
  by_cases hx1 : x ≤ 1
  · rw [min_eq_right hx1] at h0 h1 ⊢
    by_cases hx0 : 0 ≤ x
    · rw [max_eq_right hx0]
    · rw [max_eq_left (le_of_lt (not_le.mp hx0))] at h0; exact absurd h0 (lt_irrefl 0)
  · rw [min_eq_left (le_of_lt (not_le.mp hx1)), max_eq_right zero_le_one] at h1
    exact absurd h1 (lt_irrefl 1)

/-- PROVED. Auxiliary step. -/
theorem share_mem (i : Bool) (h : List ℝ) (x : ℝ) : 0 ≤ share i h x ∧ share i h x ≤ 1 := by
  have := clip_mem x
  unfold share; split_ifs <;> constructor <;> linarith

/-- PROVED. Auxiliary step. -/
theorem share_add (h : List ℝ) (x : ℝ) : share false h x + share true h x = 1 := by
  unfold share
  cases hp : prop h <;> simp

/-- PROVED. Auxiliary step. -/
theorem bool_ne {i p : Bool} (h : i ≠ p) : i = !p := by
  cases i <;> cases p <;> simp_all

/-- PROVED. Auxiliary step. -/
theorem share_prop {h : List ℝ} {p : Bool} (hp : prop h = p) (x : ℝ) :
    share p h x = clip x := by
  simp [share, hp]

/-- PROVED. Auxiliary step. -/
theorem share_not {h : List ℝ} {p : Bool} (hp : prop h = p) (x : ℝ) :
    share (!p) h x = 1 - clip x := by
  subst hp; simp [share]

/-- PROVED. Auxiliary step. -/
theorem prop_append' {h : List ℝ} {p : Bool} (hp : prop h = p) (x : ℝ) :
    prop (h ++ [x]) = !p := by
  rw [prop_append, hp]

/-- PROVED. Auxiliary step. -/
theorem eq_of_clip' {x c : ℝ} (hx : clip x = c) (h0 : 0 < c) (h1 : c < 1) : x = c := by
  rw [← hx]
  exact eq_of_clip (by rw [hx]; exact h0) (by rw [hx]; exact h1)

/-- PROVED. Auxiliary step. -/
theorem Un_succ (σ : Profile) (i : Bool) (n : ℕ) (h : List ℝ) :
    Un δ σ i (n + 1) h = if σ.acc h (σ.offer h) then share i h (σ.offer h)
      else δ i * Un δ σ i n (h ++ [σ.offer h]) := rfl

variable (hδ : ∀ i, 0 < δ i ∧ δ i < 1)
include hδ

/-- PROVED. Auxiliary step. -/
theorem Un_mem (σ : Profile) (i : Bool) : ∀ n h, 0 ≤ Un δ σ i n h ∧ Un δ σ i n h ≤ 1
  | 0, _ => by simp [Un]
  | n + 1, h => by
    have ih := Un_mem σ i n (h ++ [σ.offer h])
    have := hδ i
    simp only [Un]
    split_ifs
    · exact share_mem i h _
    · constructor <;> nlinarith

/-- PROVED. Auxiliary step. -/
theorem Un_mono (σ : Profile) (i : Bool) : ∀ n h, Un δ σ i n h ≤ Un δ σ i (n + 1) h
  | 0, h => (Un_mem hδ σ i 1 h).1
  | n + 1, h => by
    have ih := Un_mono σ i n (h ++ [σ.offer h])
    have := hδ i
    rw [Un_succ (n := n + 1) (h := h), Un_succ (n := n) (h := h)]
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left ih this.1.le

/-- PROVED. Auxiliary step. -/
theorem Un_sum (σ : Profile) : ∀ n h, Un δ σ false n h + Un δ σ true n h ≤ 1
  | 0, _ => by simp [Un]
  | n + 1, h => by
    have ih := Un_sum σ n (h ++ [σ.offer h])
    have a := Un_mem hδ σ false n (h ++ [σ.offer h])
    have b := Un_mem hδ σ true n (h ++ [σ.offer h])
    have := hδ false
    have := hδ true
    simp only [Un]
    split_ifs
    · rw [share_add]
    · nlinarith

/-- PROVED. Auxiliary step. -/
theorem bdd (σ : Profile) (i : Bool) (h : List ℝ) : BddAbove (range fun n => Un δ σ i n h) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (Un_mem hδ σ i n h).2⟩

/-- PROVED. Auxiliary step. -/
theorem le_U (σ : Profile) (i : Bool) (n : ℕ) (h : List ℝ) : Un δ σ i n h ≤ U δ σ i h :=
  le_ciSup (bdd hδ σ i h) n

/-- PROVED. Auxiliary step. -/
theorem U_mem (σ : Profile) (i : Bool) (h : List ℝ) : 0 ≤ U δ σ i h ∧ U δ σ i h ≤ 1 :=
  ⟨by simpa [Un] using le_U hδ σ i 0 h, ciSup_le fun n => (Un_mem hδ σ i n h).2⟩

/-- PROVED. Auxiliary step. -/
theorem U_sum (σ : Profile) (h : List ℝ) : U δ σ false h + U δ σ true h ≤ 1 := by
  have hmono : ∀ i, Monotone fun n => Un δ σ i n h :=
    fun i => monotone_nat_of_le_succ fun n => Un_mono hδ σ i n h
  have key : ∀ m n, Un δ σ false m h + Un δ σ true n h ≤ 1 := by
    intro m n
    have := Un_sum hδ σ (max m n) h
    have := hmono false (le_max_left m n)
    have := hmono true (le_max_right m n)
    linarith
  have hT : ∀ m, U δ σ true h ≤ 1 - Un δ σ false m h :=
    fun m => ciSup_le fun n => by linarith [key m n]
  have : U δ σ false h ≤ 1 - U δ σ true h :=
    ciSup_le fun m => by linarith [hT m]
  linarith

/-- PROVED. Auxiliary step. -/
theorem U_sum' (σ : Profile) (p : Bool) (h : List ℝ) : U δ σ p h + U δ σ (!p) h ≤ 1 := by
  cases p
  · exact U_sum hδ σ h
  · have := U_sum hδ σ h; simp only [Bool.not_true]; linarith

/-- PROVED. The payoff at a proposal node is the payoff at the response node its offer creates. -/
theorem U_eq (σ : Profile) (i : Bool) (h : List ℝ) :
    U δ σ i h = W δ σ i h (σ.offer h) := by
  have hshift : U δ σ i h = ⨆ n, Un δ σ i (n + 1) h := by
    have hb1 : BddAbove (range fun n => Un δ σ i (n + 1) h) :=
      ⟨1, by rintro _ ⟨n, rfl⟩; exact (Un_mem hδ σ i (n + 1) h).2⟩
    apply le_antisymm
    · apply ciSup_le
      intro n
      cases n with
      | zero =>
        exact le_trans (Un_mono hδ σ i 0 h) (le_ciSup hb1 0)
      | succ k => exact le_ciSup hb1 k
    · exact ciSup_le fun n => le_U hδ σ i (n + 1) h
  rw [hshift]
  unfold W
  simp only [Un]
  split_ifs
  · exact ciSup_const
  · unfold U
    rw [Real.mul_iSup_of_nonneg (hδ i).1.le]

/-- PROVED. Payoffs from `h` depend only on the profile at histories at least as long as `h`. -/
theorem U_congr {σ τ : Profile} {h : List ℝ}
    (hag : ∀ g : List ℝ, h.length ≤ g.length → τ.offer g = σ.offer g ∧ ∀ x, τ.acc g x = σ.acc g x)
    (i : Bool) : U δ τ i h = U δ σ i h := by
  have key : ∀ n (g : List ℝ), h.length ≤ g.length → Un δ τ i n g = Un δ σ i n g := by
    intro n
    induction n with
    | zero => intro g _; rfl
    | succ n ih =>
      intro g hg
      simp only [Un]
      rw [(hag g hg).1, (hag g hg).2]
      rw [ih _ (by simp; omega)]
  unfold U
  congr 1
  funext n
  exact key n h le_rfl

open Classical in
/-- DEFINITION. Change the response at `(h, x)` to `v`. -/
def flipAcc (σ : Profile) (h : List ℝ) (x : ℝ) (v : Bool) : Profile where
  offer := σ.offer
  acc g y := if g = h ∧ y = x then v else σ.acc g y

open Classical in
/-- DEFINITION. Change the offer at `h` to `x`. -/
def setOffer (σ : Profile) (h : List ℝ) (x : ℝ) : Profile where
  offer g := if g = h then x else σ.offer g
  acc := σ.acc

omit hδ in
/-- PROVED. Auxiliary step. -/
theorem flipAcc_dev (σ : Profile) (h : List ℝ) (x : ℝ) (v : Bool) :
    Dev (!prop h) σ (flipAcc σ h x v) := by
  refine ⟨fun _ _ => rfl, fun g y hg => ?_⟩
  have : g ≠ h := by rintro rfl; cases hp : prop g <;> simp [hp] at hg
  simp [flipAcc, this]

omit hδ in
/-- PROVED. Auxiliary step. -/
theorem setOffer_dev (σ : Profile) (h : List ℝ) (x : ℝ) : Dev (prop h) σ (setOffer σ h x) := by
  refine ⟨fun g hg => ?_, fun _ _ _ => rfl⟩
  have : g ≠ h := by rintro rfl; exact hg rfl
  simp [setOffer, this]

/-- PROVED. Auxiliary step. -/
theorem W_flipAcc (σ : Profile) (i : Bool) (h : List ℝ) (x : ℝ) (v : Bool) :
    W δ (flipAcc σ h x v) i h x = if v then share i h x else δ i * U δ σ i (h ++ [x]) := by
  unfold W
  have hacc : (flipAcc σ h x v).acc h x = v := by simp [flipAcc]
  rw [hacc]
  congr 1
  rw [U_congr hδ]
  intro g hg
  have : g ≠ h := by rintro rfl; simp at hg
  refine ⟨rfl, fun y => ?_⟩
  simp [flipAcc, this]

/-- PROVED. Auxiliary step. -/
theorem U_setOffer_acc (σ : Profile) (i : Bool) (h : List ℝ) (x : ℝ) (hacc : σ.acc h x = true) :
    U δ (setOffer σ h x) i h = share i h x := by
  rw [U_eq hδ]
  have ho : (setOffer σ h x).offer h = x := by simp [setOffer]
  rw [ho]
  unfold W
  have : (setOffer σ h x).acc h x = true := hacc
  simp [this]

/-- PROVED. Auxiliary step. -/
theorem xs_pos (i : Bool) : 0 < xs δ i := by
  unfold xs
  have := hδ i
  have := hδ (!i)
  apply div_pos <;> nlinarith

/-- PROVED. Auxiliary step. -/
theorem xs_lt_one (i : Bool) : xs δ i < 1 := by
  unfold xs
  have := hδ i
  have := hδ (!i)
  rw [div_lt_one (by nlinarith)]
  nlinarith

/-- PROVED. `1 − xs p = δ_q xs q`: the responder is offered exactly its discounted proposer
share. -/
theorem xs_id (p : Bool) : 1 - xs δ p = δ (!p) * xs δ (!p) := by
  unfold xs
  rw [Bool.not_not]
  have := hδ p
  have := hδ (!p)
  have h1 : 1 - δ p * δ (!p) ≠ 0 := by nlinarith
  have h2 : 1 - δ (!p) * δ p ≠ 0 := by nlinarith
  field_simp
  ring

section Unique

/-- DEFINITION. Player `q`'s payoffs at the histories where it proposes. -/
def vals (δ : Bool → ℝ) (σ : Profile) (q : Bool) : Set ℝ :=
  {v | ∃ h, prop h = q ∧ U δ σ q h = v}

omit hδ in
/-- PROVED. Auxiliary step. -/
theorem vals_nonempty (σ : Profile) (q : Bool) : (vals δ σ q).Nonempty := by
  cases q
  · exact ⟨_, [], rfl, rfl⟩
  · exact ⟨_, [0], rfl, rfl⟩

/-- PROVED. Auxiliary step. -/
theorem vals_bdd (σ : Profile) (q : Bool) : BddAbove (vals δ σ q) ∧ BddBelow (vals δ σ q) := by
  refine ⟨⟨1, ?_⟩, ⟨0, ?_⟩⟩ <;> rintro _ ⟨h, _, rfl⟩
  · exact (U_mem hδ σ q h).2
  · exact (U_mem hδ σ q h).1

/-- PROVED. Auxiliary step. -/
theorem le_M {σ : Profile} {q : Bool} {h : List ℝ} (hp : prop h = q) :
    U δ σ q h ≤ sSup (vals δ σ q) :=
  le_csSup (vals_bdd hδ σ q).1 ⟨h, hp, rfl⟩

/-- PROVED. Auxiliary step. -/
theorem m_le {σ : Profile} {q : Bool} {h : List ℝ} (hp : prop h = q) :
    sInf (vals δ σ q) ≤ U δ σ q h :=
  csInf_le (vals_bdd hδ σ q).2 ⟨h, hp, rfl⟩

/-- PROVED. Auxiliary step. -/
theorem m_mem (σ : Profile) (q : Bool) : 0 ≤ sInf (vals δ σ q) ∧ sInf (vals δ σ q) ≤ 1 := by
  refine ⟨le_csInf (vals_nonempty σ q) ?_, ?_⟩
  · rintro _ ⟨h, _, rfl⟩; exact (U_mem hδ σ q h).1
  · obtain ⟨v, h, hp, rfl⟩ := vals_nonempty (δ := δ) σ q
    exact le_trans (m_le hδ hp) (U_mem hδ σ q h).2

/-- PROVED. Auxiliary step. -/
theorem M_mem (σ : Profile) (q : Bool) : 0 ≤ sSup (vals δ σ q) ∧ sSup (vals δ σ q) ≤ 1 := by
  refine ⟨?_, csSup_le (vals_nonempty σ q) (by rintro _ ⟨h, _, rfl⟩; exact (U_mem hδ σ q h).2)⟩
  obtain ⟨v, h, hp, rfl⟩ := vals_nonempty (δ := δ) σ q
  exact le_trans (U_mem hδ σ q h).1 (le_M hδ hp)

variable {σ : Profile} (hσ : IsSPE δ σ)
include hσ

omit hδ in
/-- PROVED. Auxiliary step. -/
theorem dev_flip {h : List ℝ} {p : Bool} (hp : prop h = p) (x : ℝ) (v : Bool) :
    Dev (!p) σ (flipAcc σ h x v) := by
  rw [← hp]; exact flipAcc_dev σ h x v

/-- PROVED. The proposer gets at least `1 − δ_q M_q`, `M_q` the largest payoff of the other
player `q` as proposer. -/
theorem lower {h : List ℝ} {p : Bool} (hp : prop h = p) :
    1 - δ (!p) * sSup (vals δ σ (!p)) ≤ U δ σ p h := by
  have hM := M_mem hδ σ (!p)
  have hq := hδ (!p)
  have hu0 := (U_mem hδ σ p h).1
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((1 - δ (!p) * sSup (vals δ σ (!p))) + U δ σ p h) / 2 :=
    ⟨_, rfl⟩
  have hc1 : 1 - δ (!p) * sSup (vals δ σ (!p)) ≤ 1 := by nlinarith
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  have hx1 : x ≤ 1 := by rw [hx]; linarith
  have hclip : clip x = x := clip_of_mem hx0 hx1
  have hacc : σ.acc h x = true := by
    by_contra hrej
    simp only [Bool.not_eq_true] at hrej
    have hS := (hσ (!p) _ (dev_flip hσ hp x true) h).2 x
    rw [W_flipAcc hδ] at hS
    unfold W at hS
    rw [hrej] at hS
    simp only [↓reduceIte, Bool.false_eq_true, share_not hp, hclip] at hS
    have hle := le_M hδ (σ := σ) (prop_append' hp x)
    have : δ (!p) * U δ σ (!p) (h ++ [x]) ≤ δ (!p) * sSup (vals δ σ (!p)) :=
      mul_le_mul_of_nonneg_left hle hq.1.le
    linarith
  have hS := (hσ p (setOffer σ h x) (by rw [← hp]; exact setOffer_dev σ h x) h).1
  rw [U_setOffer_acc hδ σ p h x hacc, share_prop hp, hclip] at hS
  linarith

/-- PROVED. The proposer gets at most `1 − δ_q m_q`, `m_q` the smallest payoff of the other
player `q` as proposer. -/
theorem upper {h : List ℝ} {p : Bool} (hp : prop h = p) :
    U δ σ p h ≤ 1 - δ (!p) * sInf (vals δ σ (!p)) := by
  have hm := m_mem hδ σ (!p)
  have hq := hδ (!p)
  have hpδ := hδ p
  rw [U_eq hδ]
  obtain ⟨x, hx⟩ : ∃ x, σ.offer h = x := ⟨_, rfl⟩
  rw [hx]
  have hmle := m_le hδ (σ := σ) (prop_append' hp x)
  have hcl := clip_mem x
  by_cases hacc : σ.acc h x = true
  · have hS := (hσ (!p) _ (dev_flip hσ hp x false) h).2 x
    rw [W_flipAcc hδ] at hS
    unfold W at hS ⊢
    rw [hacc] at hS ⊢
    simp only [↓reduceIte, Bool.false_eq_true, share_not hp, share_prop hp] at hS ⊢
    have : δ (!p) * sInf (vals δ σ (!p)) ≤ δ (!p) * U δ σ (!p) (h ++ [x]) :=
      mul_le_mul_of_nonneg_left hmle hq.1.le
    linarith
  · simp only [Bool.not_eq_true] at hacc
    unfold W
    rw [hacc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hs := U_sum' hδ σ p (h ++ [x])
    have hU := (U_mem hδ σ p (h ++ [x])).1
    have e1 : δ p * U δ σ p (h ++ [x]) ≤ U δ σ p (h ++ [x]) := by nlinarith
    have e2 : δ (!p) * sInf (vals δ σ (!p)) ≤ sInf (vals δ σ (!p)) := by nlinarith
    linarith

/-- BRIDGE (Rubinstein 1982; the argument of Shaked–Sutton 1984). In every subgame-perfect
profile, at every history, the proposer's payoff is `xs p = (1 − δ_q)/(1 − δ_p δ_q)`. -/
theorem spe_value {h : List ℝ} {p : Bool} (hp : prop h = p) : U δ σ p h = xs δ p := by
  have bounds : ∀ p : Bool,
      1 - δ (!p) * sSup (vals δ σ (!p)) ≤ sInf (vals δ σ p) ∧
        sSup (vals δ σ p) ≤ 1 - δ (!p) * sInf (vals δ σ (!p)) := by
    intro p
    constructor
    · apply le_csInf (vals_nonempty σ p)
      rintro _ ⟨g, hg, rfl⟩
      exact lower hδ hσ hg
    · apply csSup_le (vals_nonempty σ p)
      rintro _ ⟨g, hg, rfl⟩
      exact upper hδ hσ hg
  obtain ⟨b1, a1⟩ := bounds p
  obtain ⟨b2, a2⟩ := bounds (!p)
  rw [Bool.not_not] at b2 a2
  have hpd := hδ p
  have hqd := hδ (!p)
  have hden : 0 < 1 - δ p * δ (!p) := by nlinarith
  have h1 := le_M hδ (σ := σ) hp
  have h2 := m_le hδ (σ := σ) hp
  have hMp : sSup (vals δ σ p) ≤ xs δ p := by
    unfold xs
    rw [le_div_iff₀ hden]
    nlinarith
  have hmp : xs δ p ≤ sInf (vals δ σ p) := by
    unfold xs
    rw [div_le_iff₀ hden]
    nlinarith
  linarith

/-- PROVED. On the path of every subgame-perfect profile the offer is `xs p` and is accepted. -/
theorem spe_offer {h : List ℝ} {p : Bool} (hp : prop h = p) :
    σ.acc h (σ.offer h) = true ∧ σ.offer h = xs δ p := by
  have hv := spe_value hδ hσ hp
  rw [U_eq hδ] at hv
  have hx := xs_pos hδ p
  have hx1 := xs_lt_one hδ p
  by_cases hacc : σ.acc h (σ.offer h) = true
  · unfold W at hv
    rw [hacc] at hv
    simp only [↓reduceIte, share_prop hp] at hv
    exact ⟨hacc, eq_of_clip' hv hx hx1⟩
  · exfalso
    simp only [Bool.not_eq_true] at hacc
    unfold W at hv
    rw [hacc] at hv
    simp only [Bool.false_eq_true, ↓reduceIte] at hv
    have hs := U_sum' hδ σ p (h ++ [σ.offer h])
    have hq := spe_value hδ hσ (prop_append' hp (σ.offer h))
    have hid := xs_id hδ (!p)
    rw [Bool.not_not] at hid
    have hpδ := hδ p
    have h1 : U δ σ p (h ++ [σ.offer h]) ≤ δ p * xs δ p := by linarith
    have h2 : xs δ p ≤ δ p * (δ p * xs δ p) :=
      calc xs δ p = δ p * U δ σ p (h ++ [σ.offer h]) := hv.symm
        _ ≤ δ p * (δ p * xs δ p) := mul_le_mul_of_nonneg_left h1 hpδ.1.le
    have : δ p * δ p < 1 := by nlinarith
    nlinarith

/-- PROVED. Every subgame-perfect profile responds as `stationary` does. -/
theorem spe_acc {h : List ℝ} {p : Bool} (hp : prop h = p) (x : ℝ) :
    σ.acc h x = decide (δ (!p) * xs δ (!p) ≤ 1 - clip x) := by
  have hcont : U δ σ (!p) (h ++ [x]) = xs δ (!p) := spe_value hδ hσ (prop_append' hp x)
  rcases lt_trichotomy (δ (!p) * xs δ (!p)) (1 - clip x) with hlt | heq | hgt
  · rw [decide_eq_true hlt.le]
    by_contra hrej
    simp only [Bool.not_eq_true] at hrej
    have hS := (hσ (!p) _ (dev_flip hσ hp x true) h).2 x
    rw [W_flipAcc hδ] at hS
    unfold W at hS
    rw [hrej, hcont] at hS
    simp only [↓reduceIte, Bool.false_eq_true, share_not hp] at hS
    linarith
  · rw [decide_eq_true heq.le]
    have hcl : clip x = xs δ p := by have := xs_id hδ p; linarith
    have hxe : x = xs δ p := eq_of_clip' hcl (xs_pos hδ p) (xs_lt_one hδ p)
    obtain ⟨hacc, hoff⟩ := spe_offer hδ hσ hp
    rw [hxe, ← hoff]
    exact hacc
  · rw [decide_eq_false (not_le.mpr hgt)]
    by_contra hacc
    simp only [Bool.not_eq_false] at hacc
    have hS := (hσ (!p) _ (dev_flip hσ hp x false) h).2 x
    rw [W_flipAcc hδ, hcont] at hS
    unfold W at hS
    rw [hacc] at hS
    simp only [↓reduceIte, Bool.false_eq_true, share_not hp] at hS
    linarith

/-- BRIDGE (Rubinstein 1982). The subgame-perfect profile is unique: it is `stationary`. -/
theorem spe_unique : σ = stationary δ := by
  have ho : σ.offer = (stationary δ).offer :=
    funext fun h => (spe_offer hδ hσ (rfl : prop h = prop h)).2
  have ha : σ.acc = (stationary δ).acc :=
    funext fun h => funext fun x => spe_acc hδ hσ (rfl : prop h = prop h) x
  cases σ
  simp only at ho ha
  subst ho ha
  rfl

end Unique

/-- DEFINITION. The stationary profile's payoffs. -/
def V (δ : Bool → ℝ) (i : Bool) (h : List ℝ) : ℝ :=
  if prop h = i then xs δ i else δ i * xs δ i

/-- PROVED. Auxiliary step. -/
theorem V_nonneg (i : Bool) (h : List ℝ) : 0 ≤ V δ i h := by
  have := xs_pos hδ i
  have := hδ i
  unfold V
  split_ifs
  · linarith
  · exact mul_nonneg (by linarith) (by linarith)

/-- PROVED. Auxiliary step. -/
theorem stationary_acc_path (h : List ℝ) :
    (stationary δ).acc h ((stationary δ).offer h) = true := by
  simp only [stationary]
  rw [clip_of_mem (xs_pos hδ _).le (xs_lt_one hδ _).le, xs_id hδ (prop h)]
  simp

/-- PROVED. Auxiliary step. -/
theorem U_stationary (i : Bool) (h : List ℝ) : U δ (stationary δ) i h = V δ i h := by
  obtain ⟨p, hp⟩ : ∃ p, prop h = p := ⟨_, rfl⟩
  rw [U_eq hδ]
  unfold W
  rw [stationary_acc_path hδ]
  have hoff : (stationary δ).offer h = xs δ p := by simp [stationary, hp]
  rw [hoff]
  simp only [↓reduceIte, V, hp]
  have hcl : clip (xs δ p) = xs δ p := clip_of_mem (xs_pos hδ _).le (xs_lt_one hδ _).le
  by_cases hi : p = i
  · subst hi
    rw [share_prop hp, hcl]
    simp
  · have hiq : i = !p := bool_ne (Ne.symm hi)
    subst hiq
    rw [share_not hp, hcl, xs_id hδ p]
    simp

/-- BRIDGE (Rubinstein 1982). The stationary profile is subgame perfect. -/
theorem stationary_isSPE : IsSPE δ (stationary δ) := by
  intro i τ hτ
  have hi := hδ i
  have bound : ∀ n h, Un δ τ i n h ≤ V δ i h := by
    intro n
    induction n with
    | zero => intro h; exact V_nonneg hδ i h
    | succ n ih =>
      intro h
      rw [Un_succ]
      by_cases hp : prop h = i
      · have hacc : τ.acc h (τ.offer h) = (stationary δ).acc h (τ.offer h) := hτ.2 h _ hp
        have hVh : V δ i h = xs δ i := by simp [V, hp]
        have hnext : V δ i (h ++ [τ.offer h]) = δ i * xs δ i := by
          simp [V, prop_append' hp]
        rw [hVh]
        split_ifs with ha
        · rw [hacc] at ha
          simp only [stationary, decide_eq_true_eq, hp] at ha
          rw [share_prop hp]
          have := xs_id hδ i
          linarith
        · have := ih (h ++ [τ.offer h])
          rw [hnext] at this
          have : δ i * Un δ τ i n (h ++ [τ.offer h]) ≤ δ i * (δ i * xs δ i) :=
            mul_le_mul_of_nonneg_left this hi.1.le
          have hx := xs_pos hδ i
          have e1 : δ i * xs δ i ≤ xs δ i := mul_le_of_le_one_left hx.le hi.2.le
          have e2 : δ i * (δ i * xs δ i) ≤ δ i * xs δ i :=
            mul_le_of_le_one_left (mul_nonneg hi.1.le hx.le) hi.2.le
          linarith
      · obtain ⟨p, hpp⟩ : ∃ p, prop h = p := ⟨_, rfl⟩
        have hiq : i = !p := by rw [← hpp]; exact bool_ne (Ne.symm hp)
        subst hiq
        have hoff : τ.offer h = xs δ p := by rw [hτ.1 h hp]; simp [stationary, hpp]
        have hVh : V δ (!p) h = δ (!p) * xs δ (!p) := by simp [V, hpp]
        have hnext : V δ (!p) (h ++ [τ.offer h]) = xs δ (!p) := by
          simp [V, prop_append' hpp]
        rw [hVh]
        split_ifs with ha
        · rw [share_not hpp, hoff, clip_of_mem (xs_pos hδ _).le (xs_lt_one hδ _).le, xs_id hδ p]
        · have := ih (h ++ [τ.offer h])
          rw [hnext] at this
          exact mul_le_mul_of_nonneg_left this hi.1.le
  have hU : ∀ h, U δ τ i h ≤ V δ i h := fun h => ciSup_le fun n => bound n h
  intro h
  refine ⟨by rw [U_stationary hδ]; exact hU h, fun x => ?_⟩
  unfold W
  by_cases hp : prop h = i
  · rw [hτ.2 h x hp]
    split_ifs
    · exact le_rfl
    · rw [U_stationary hδ]
      exact mul_le_mul_of_nonneg_left (hU _) hi.1.le
  · obtain ⟨p, hpp⟩ : ∃ p, prop h = p := ⟨_, rfl⟩
    have hiq : i = !p := by rw [← hpp]; exact bool_ne (Ne.symm hp)
    subst hiq
    have hnext : U δ (stationary δ) (!p) (h ++ [x]) = xs δ (!p) := by
      rw [U_stationary hδ]; simp [V, prop_append' hpp]
    have hτn : δ (!p) * U δ τ (!p) (h ++ [x]) ≤ δ (!p) * xs δ (!p) := by
      have := hU (h ++ [x])
      simp [V, prop_append' hpp] at this
      exact mul_le_mul_of_nonneg_left this hi.1.le
    have hacc_s : (stationary δ).acc h x = decide (δ (!p) * xs δ (!p) ≤ 1 - clip x) := by
      simp [stationary, hpp]
    rw [hacc_s, hnext, share_not hpp]
    by_cases hc : δ (!p) * xs δ (!p) ≤ 1 - clip x
    · rw [decide_eq_true hc]
      split_ifs <;> first | exact le_rfl | exact hτn | linarith | simp_all
    · rw [decide_eq_false hc]
      split_ifs <;> first | exact le_rfl | exact hτn | linarith | simp_all

omit hδ

/-- DEFINITION. The first proposer's share as a function of the two discount factors. -/
def x1 (d1 d2 : ℝ) : ℝ := (1 - d2) / (1 - d1 * d2)

/-- PROVED. `x1` is the first proposer's equilibrium share: `xs δ false = x1 (δ false) (δ true)`,
so by `spe_value` it is the first proposer's payoff in every subgame-perfect profile. -/
theorem xs_false_eq_x1 : xs δ false = x1 (δ false) (δ true) := rfl

/-- BRIDGE (Rubinstein 1982). The first proposer's share rises with its own patience. -/
theorem x1_strictMono_left {d1 d1' d2 : ℝ} (h1 : 0 ≤ d1) (h1' : d1' < 1) (h2 : 0 < d2)
    (h2' : d2 < 1) (hlt : d1 < d1') : x1 d1 d2 < x1 d1' d2 := by
  unfold x1
  have a : 0 < 1 - d1 * d2 := by nlinarith
  have b : 0 < 1 - d1' * d2 := by nlinarith
  rw [div_lt_div_iff₀ a b]
  nlinarith [mul_pos (sub_pos.mpr h2') (mul_pos (sub_pos.mpr hlt) h2)]

/-- BRIDGE (Rubinstein 1982). The first proposer's share falls with the other's patience. -/
theorem x1_strictAnti_right {d1 d2 d2' : ℝ} (h1 : 0 ≤ d1) (h1' : d1 < 1)
    (h2' : d2' < 1) (hlt : d2 < d2') : x1 d1 d2' < x1 d1 d2 := by
  unfold x1
  have a : 0 < 1 - d1 * d2 := by nlinarith
  have b : 0 < 1 - d1 * d2' := by nlinarith
  rw [div_lt_div_iff₀ b a]
  nlinarith

/-- BRIDGE (Rubinstein 1982). With equal discounting the first proposer gets `1/(1 + δ)`. -/
theorem x1_equal {d : ℝ} (hd0 : 0 ≤ d) (hd : d < 1) : x1 d d = 1 / (1 + d) := by
  unfold x1
  have : 1 - d ≠ 0 := by linarith
  have h2 : 1 + d ≠ 0 := by nlinarith
  rw [show 1 - d * d = (1 - d) * (1 + d) by ring, div_mul_cancel_left₀ this]
  rw [one_div]

/-- BRIDGE (Rubinstein 1982). As the common discount factor tends to `1`, the split tends to `1/2`. -/
theorem x1_equal_tendsto : Tendsto (fun d : ℝ => x1 d d) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  have : Tendsto (fun d : ℝ => 1 / (1 + d)) (𝓝 1) (𝓝 (1 / (1 + 1))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by norm_num)
  norm_num at this
  have h : Tendsto (fun d : ℝ => 1 / (1 + d)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
    simpa using this.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with d hd
  exact (x1_equal hd.1.le hd.2).symm

end

end Unification.Signalling.GameTheory.RubinsteinSPE

#print axioms Unification.Signalling.GameTheory.RubinsteinSPE.spe_value
#print axioms Unification.Signalling.GameTheory.RubinsteinSPE.spe_unique
#print axioms Unification.Signalling.GameTheory.RubinsteinSPE.stationary_isSPE
#print axioms Unification.Signalling.GameTheory.RubinsteinSPE.x1_equal_tendsto
