/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.unusedSectionVars false

/-!
# Commitment as a priced record: the exact threshold

Timeline. (1) Player 1 may buy a commitment device at cost `κ`: a public record that she will
forfeit a bond `β` if she later plays anything other than a target action `a_c`. (2) Player 2
sees whether the device was bought and chooses `b`. (3) Player 1 sees `b` and chooses `a`.
Payoffs `u₁ a b` and `u₂ a b`; with the device, player 1's stage-3 payoff is
`u₁ a b − β·[a ≠ a_c]`. This is the setting of `SelfForecast`, where the bond `c` of `bondLaw`
turns a sender whose later action is not fixed into one whose later action is; here the bond's
effect on the other player's response is priced.

Premises about the game (generic payoffs, stated as hypotheses, not conclusions):
* without the device, player 1's best reply to each `b` is unique, `r₀ b`;
* player 2's best choice against `r₀` is unique, `b₀`, and against `a_c` is unique, `b_c`;
* the bond is large enough to make `a_c` the strict best reply to every `b`.

Results:
* `reply_without`, `reply_with`: in every subgame-perfect play, player 1's later reply is `r₀`
  without the device and the constant `a_c` with it; the device changes the reply to `b`
  exactly when `r₀ b ≠ a_c`.
* `choice_without`, `choice_with`: player 2 then chooses `b₀`, respectively `b_c`.
* `buy_iff`: player 1 strictly prefers buying the device iff
  `κ < Δ = u₁ a_c b_c − u₁ (r₀ b₀) b₀`, and is indifferent iff `κ = Δ`. The bond is never paid
  on the path; only the set-up cost `κ` is.
* `example_threshold`: in the 2 × 2 game of `Commitment.exGame`, with player 1 moving last, the
  premises hold for target `down` and bond `2`, the device changes player 1's reply, and
  `Δ = 1`.

Author's reading (THESIS, not proved here): a commitment is a recorded, priced change to one's
own future payoffs; the price `κ` is what such a record costs to write, and a Landauer-style
reading of that cost is not carried by any theorem in this file.

## References
* T. C. Schelling, *The Strategy of Conflict*, Harvard University Press (1960).
* A. Dixit, *The role of investment in entry-deterrence*, Econ. J. 90 (1980), 95–106. [verify]
-/

namespace Unification.Signalling.GameTheory.PricedRecord

variable {A B : Type*} (u₁ u₂ : A → B → ℝ)

/-- DEFINITION. Player 1's stage-3 payoff, with or without a device `(a_c, β)`. -/
def later [DecidableEq A] : Option (A × ℝ) → A → B → ℝ
  | none, a, b => u₁ a b
  | some (ac, β), a, b => u₁ a b - if a = ac then 0 else β

/-- DEFINITION. `ρ` is a stage-3 best-reply rule for player 1. -/
def IsReply1 [DecidableEq A] (dev : Option (A × ℝ)) (ρ : B → A) : Prop :=
  ∀ b a, later u₁ dev a b ≤ later u₁ dev (ρ b) b

/-- DEFINITION. `b` is a best stage-2 choice for player 2 against the rule `ρ`. -/
def IsChoice2 (ρ : B → A) (b : B) : Prop := ∀ b', u₂ (ρ b') b' ≤ u₂ (ρ b) b

variable {u₁ u₂} [DecidableEq A]

/-- PROVED. Without the device, the stage-3 reply is `r₀`. -/
theorem reply_without {r₀ : B → A} (hr₀ : ∀ b a, a ≠ r₀ b → u₁ a b < u₁ (r₀ b) b)
    {ρ : B → A} (h : IsReply1 u₁ none ρ) : ρ = r₀ := by
  funext b
  by_contra hne
  have := hr₀ b (ρ b) hne
  have := h b (r₀ b)
  simp only [later] at this
  linarith

/-- PROVED. With a large enough bond on `a_c`, the stage-3 reply is `a_c` whatever player 2
did. -/
theorem reply_with {ac : A} {β : ℝ} (hβ : ∀ a b, a ≠ ac → u₁ a b - β < u₁ ac b)
    {ρ : B → A} (h : IsReply1 u₁ (some (ac, β)) ρ) : ρ = fun _ => ac := by
  funext b
  by_contra hne
  have h1 := h b ac
  simp only [later, hne, ↓reduceIte, sub_zero] at h1
  linarith [hβ (ρ b) b hne]

/-- PROVED. Player 2 then chooses `b₀` without the device. -/
theorem choice_without {r₀ : B → A} {b₀ : B}
    (hb₀ : ∀ b, b ≠ b₀ → u₂ (r₀ b) b < u₂ (r₀ b₀) b₀) {b : B} (h : IsChoice2 u₂ r₀ b) :
    b = b₀ := by
  by_contra hne
  linarith [hb₀ b hne, h b₀]

/-- PROVED. And `b_c` with it. -/
theorem choice_with {ac : A} {bc : B} (hbc : ∀ b, b ≠ bc → u₂ ac b < u₂ ac bc) {b : B}
    (h : IsChoice2 u₂ (fun _ => ac) b) : b = bc := by
  by_contra hne
  linarith [hbc b hne, h bc]

/-- PROVED (the exact threshold). In every subgame-perfect play of the two branches, player 1
strictly prefers to buy the device iff `κ < u₁ a_c b_c − u₁ (r₀ b₀) b₀`, and is indifferent iff
equality holds. -/
theorem buy_iff {r₀ : B → A} {b₀ bc : B} {ac : A} {β κ : ℝ}
    (hr₀ : ∀ b a, a ≠ r₀ b → u₁ a b < u₁ (r₀ b) b)
    (hb₀ : ∀ b, b ≠ b₀ → u₂ (r₀ b) b < u₂ (r₀ b₀) b₀)
    (hbc : ∀ b, b ≠ bc → u₂ ac b < u₂ ac bc)
    (hβ : ∀ a b, a ≠ ac → u₁ a b - β < u₁ ac b)
    {ρ₀ ρ₁ : B → A} {x₀ x₁ : B}
    (h₀ : IsReply1 u₁ none ρ₀ ∧ IsChoice2 u₂ ρ₀ x₀)
    (h₁ : IsReply1 u₁ (some (ac, β)) ρ₁ ∧ IsChoice2 u₂ ρ₁ x₁) :
    (later u₁ none (ρ₀ x₀) x₀ < later u₁ (some (ac, β)) (ρ₁ x₁) x₁ - κ ↔
        κ < u₁ ac bc - u₁ (r₀ b₀) b₀) ∧
      (later u₁ none (ρ₀ x₀) x₀ = later u₁ (some (ac, β)) (ρ₁ x₁) x₁ - κ ↔
        κ = u₁ ac bc - u₁ (r₀ b₀) b₀) := by
  obtain rfl := reply_without hr₀ h₀.1
  obtain rfl := reply_with hβ h₁.1
  obtain rfl := choice_without hb₀ h₀.2
  obtain rfl := choice_with hbc h₁.2
  simp only [later, ↓reduceIte, sub_zero]
  constructor <;> constructor <;> intro h <;> linarith

/-! ### The example -/

/-- DEFINITION. The payoffs of `Commitment.exGame`: player 1 `0` (up) or `1` (down), player 2
`0` (left) or `1` (right). -/
def exU₁ (a b : Fin 2) : ℝ := (if a = 0 then 1 else 0) + (if b = 1 then 2 else 0)
def exU₂ (a b : Fin 2) : ℝ := if a = b then 1 else 0

/-- PROVED. With player 1 moving last, the premises hold for `r₀ = up`, `b₀ = left`, target
`a_c = down`, `b_c = right` and bond `β = 2`; the device changes player 1's reply; and the
threshold is `Δ = 1`. -/
theorem example_threshold :
    (∀ b a, a ≠ (fun _ => (0 : Fin 2)) b → exU₁ a b < exU₁ ((fun _ => (0 : Fin 2)) b) b) ∧
      (∀ b, b ≠ (0 : Fin 2) → exU₂ 0 b < exU₂ 0 0) ∧
      (∀ b, b ≠ (1 : Fin 2) → exU₂ 1 b < exU₂ 1 1) ∧
      (∀ a b, a ≠ (1 : Fin 2) → exU₁ a b - 2 < exU₁ 1 b) ∧
      (0 : Fin 2) ≠ 1 ∧
      exU₁ 1 1 - exU₁ 0 0 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, by decide, by norm_num [exU₁]⟩
  · intro b a ha; fin_cases a <;> fin_cases b <;> simp_all [exU₁]
  · intro b hb; fin_cases b <;> simp_all [exU₂]
  · intro b hb; fin_cases b <;> simp_all [exU₂]
  · intro a b ha; fin_cases a <;> fin_cases b <;> simp_all [exU₁]

/-- PROVED (non-vacuity). In the example the plays `(up always, left)` without the device and
`(down always, right)` with it are subgame perfect, and buying is strictly better iff
`κ < 1`. -/
theorem example_buy_iff (κ : ℝ) :
    (IsReply1 exU₁ none (fun _ => (0 : Fin 2)) ∧ IsChoice2 exU₂ (fun _ => (0 : Fin 2)) 0) ∧
      (IsReply1 exU₁ (some (1, 2)) (fun _ => (1 : Fin 2)) ∧
        IsChoice2 exU₂ (fun _ => (1 : Fin 2)) 1) ∧
      (later exU₁ none 0 0 < later exU₁ (some (1, 2)) 1 1 - κ ↔ κ < 1) := by
  obtain ⟨hr, hb0, hbc, hβ, -, hΔ⟩ := example_threshold
  have h₀ : IsReply1 exU₁ none (fun _ => (0 : Fin 2)) ∧ IsChoice2 exU₂ (fun _ => (0 : Fin 2)) 0 := by
    refine ⟨fun b a => ?_, fun b' => ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [later, exU₁]
    · fin_cases b' <;> simp [exU₂]
  have h₁ : IsReply1 exU₁ (some (1, 2)) (fun _ => (1 : Fin 2)) ∧
      IsChoice2 exU₂ (fun _ => (1 : Fin 2)) 1 := by
    refine ⟨fun b a => ?_, fun b' => ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [later, exU₁]
    · fin_cases b' <;> simp [exU₂]
  refine ⟨h₀, h₁, ?_⟩
  have := (buy_iff (κ := κ) hr hb0 hbc hβ h₀ h₁).1
  rw [hΔ] at this
  exact this

end Unification.Signalling.GameTheory.PricedRecord

#print axioms Unification.Signalling.GameTheory.PricedRecord.reply_without
#print axioms Unification.Signalling.GameTheory.PricedRecord.reply_with
#print axioms Unification.Signalling.GameTheory.PricedRecord.choice_without
#print axioms Unification.Signalling.GameTheory.PricedRecord.choice_with
#print axioms Unification.Signalling.GameTheory.PricedRecord.buy_iff
#print axioms Unification.Signalling.GameTheory.PricedRecord.example_threshold
#print axioms Unification.Signalling.GameTheory.PricedRecord.example_buy_iff
