/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Bilateral trade: discrete counterparts of Myerson–Satterthwaite

A seller (an individual) owns one object she values at `s`; a buyer (an individual) values
it at `b`. A direct mechanism asks both for their values and sets a trade probability `q`,
a payment `pay` made by the buyer and a receipt `receipt` received by the seller. *Budget
balance* in the weak sense (no outside subsidy) is `receipt ≤ pay`; exact balance is `receipt = pay`.

Myerson and Satterthwaite (1983) prove: with independent private values drawn from
*continuous* densities on overlapping *intervals*, no mechanism is ex post efficient,
Bayesian incentive compatible, interim individually rational and budget balanced. That
proof uses the envelope (payoff-equivalence) formula on an interval of types and is not
reproduced here. This module proves two exact discrete statements instead.

## Main results

* `no_dominant_strategy_efficient_trade`: for *any* sets of possible values containing
  `s₁ < b₁ < s₂ < b₂`, no mechanism is ex post efficient, dominant-strategy incentive
  compatible, ex post individually rational and weakly budget balanced. This is the
  dominant-strategy counterpart: IC and IR are required ex post (stronger requirements than
  Myerson–Satterthwaite's), so the impossibility is weaker than theirs, but it needs no
  prior and no continuity.
* `bayesian_efficient_trade_exists_discrete`: the Bayesian statement itself fails with
  discrete values. With buyer values `{1, 3}` and seller values `{0, 2}` (overlapping:
  `0 < 1 < 2 < 3`), each equally likely and independent, there is an ex post efficient,
  Bayesian incentive-compatible, interim individually rational, exactly budget-balanced
  mechanism. So the continuity in Myerson–Satterthwaite is doing real work.

## References

* R. B. Myerson and M. A. Satterthwaite (1983), "Efficient mechanisms for bilateral
  trading", *Journal of Economic Theory* 29(2), 265–281.
* T. Matsuo (1989), "On incentive compatible, individually rational, and ex post efficient
  mechanisms for bilateral trading", *Journal of Economic Theory* 49(1), 189–194 [verify:
  discrete possibility results].
* K. M. Hagerty and W. P. Rogerson (1987), "Robust trading mechanisms", *Journal of
  Economic Theory* 42(1), 94–107 [verify: dominant-strategy bilateral mechanisms are posted
  prices].
-/

namespace FortyTwo.Economics.BilateralTrade

/-- DEFINITION. A direct mechanism on reported values `(b, s)`. -/
structure Mechanism where
  q : ℝ → ℝ → ℝ
  pay : ℝ → ℝ → ℝ
  receipt : ℝ → ℝ → ℝ

variable (M : Mechanism) (B S : Set ℝ)

namespace Mechanism

/-- DEFINITION. Buyer's ex post utility: true value `b`, report `b'`, seller report `s`. -/
def buyerU (b b' s : ℝ) : ℝ := b * M.q b' s - M.pay b' s

/-- DEFINITION. Seller's ex post utility: true value `s`, report `s'`, buyer report `b`. -/
def sellerU (s s' b : ℝ) : ℝ := M.receipt b s' - s * M.q b s'

/-- DEFINITION. Ex post efficiency: trade for sure when the buyer values the object more,
never when he values it less. -/
def Efficient : Prop :=
  ∀ b ∈ B, ∀ s ∈ S, (s < b → M.q b s = 1) ∧ (b < s → M.q b s = 0)

/-- DEFINITION. Dominant-strategy incentive compatibility for both individuals. -/
def DSIC : Prop :=
  (∀ b ∈ B, ∀ b' ∈ B, ∀ s ∈ S, M.buyerU b b' s ≤ M.buyerU b b s) ∧
    (∀ s ∈ S, ∀ s' ∈ S, ∀ b ∈ B, M.sellerU s s' b ≤ M.sellerU s s b)

/-- DEFINITION. Ex post individual rationality. -/
def ExPostIR : Prop := ∀ b ∈ B, ∀ s ∈ S, 0 ≤ M.buyerU b b s ∧ 0 ≤ M.sellerU s s b

/-- DEFINITION. Weak budget balance: the seller never receives more than the buyer pays. -/
def WeakBB : Prop := ∀ b ∈ B, ∀ s ∈ S, M.receipt b s ≤ M.pay b s

end Mechanism

/-- PROVED (dominant-strategy counterpart of Myerson–Satterthwaite). If the possible values
contain `s₁ < b₁ < s₂ < b₂`, no mechanism is ex post efficient, dominant-strategy incentive
compatible, ex post individually rational and weakly budget balanced. -/
theorem no_dominant_strategy_efficient_trade {b₁ b₂ s₁ s₂ : ℝ}
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    (h1 : s₁ < b₁) (h2 : b₁ < s₂) (h3 : s₂ < b₂) :
    ¬ (M.Efficient B S ∧ M.DSIC B S ∧ M.ExPostIR B S ∧ M.WeakBB B S) := by
  rintro ⟨hE, ⟨hB, hS⟩, hIR, hBB⟩
  have q11 := (hE b₁ hb₁ s₁ hs₁).1 h1
  have q21 := (hE b₂ hb₂ s₁ hs₁).1 (by linarith)
  have q22 := (hE b₂ hb₂ s₂ hs₂).1 h3
  -- buyer of value `b₂` facing `s₁` does not gain by reporting `b₁`: he pays at most `p(b₁,s₁)`
  have i1 := hB b₂ hb₂ b₁ hb₁ s₁ hs₁
  -- seller of value `s₁` facing `b₂` does not gain by reporting `s₂`: she receives at least
  -- `receipt(b₂,s₂)`
  have i2 := hS s₁ hs₁ s₂ hs₂ b₂ hb₂
  have r1 := (hIR b₁ hb₁ s₁ hs₁).1
  have r2 := (hIR b₂ hb₂ s₂ hs₂).2
  have bb := hBB b₂ hb₂ s₁ hs₁
  simp only [Mechanism.buyerU, Mechanism.sellerU, q11, q21, q22] at i1 i2 r1 r2
  linarith

/-! ### The Bayesian version fails with discrete values -/

/-- DEFINITION. A two-type discrete trading problem with independent, equally likely types:
buyer values `bv 0 < bv 1`, seller values `sv 0 < sv 1`; a mechanism on reported type
indices with trade probability `q`, buyer payment `pay`, seller receipt `receipt`. -/
structure DiscreteMech where
  q : Fin 2 → Fin 2 → ℝ
  pay : Fin 2 → Fin 2 → ℝ
  receipt : Fin 2 → Fin 2 → ℝ

namespace DiscreteMech

variable (D : DiscreteMech) (bv sv : Fin 2 → ℝ)

/-- DEFINITION. Buyer's interim expected utility: true type `i`, report `j`, the seller's
type equally likely. -/
noncomputable def buyerInterim (i j : Fin 2) : ℝ :=
  ∑ k, (1 / 2 : ℝ) * (bv i * D.q j k - D.pay j k)

/-- DEFINITION. Seller's interim expected utility: true type `k`, report `l`. -/
noncomputable def sellerInterim (k l : Fin 2) : ℝ :=
  ∑ j, (1 / 2 : ℝ) * (D.receipt j l - sv k * D.q j l)

/-- DEFINITION. Ex post efficiency on the four type pairs. -/
def Efficient : Prop :=
  ∀ j k, (sv k < bv j → D.q j k = 1) ∧ (bv j < sv k → D.q j k = 0)

/-- DEFINITION. Bayesian incentive compatibility. -/
def BIC : Prop :=
  (∀ i j, D.buyerInterim bv i j ≤ D.buyerInterim bv i i) ∧
    (∀ k l, D.sellerInterim sv k l ≤ D.sellerInterim sv k k)

/-- DEFINITION. Interim individual rationality. -/
def InterimIR : Prop :=
  (∀ i, 0 ≤ D.buyerInterim bv i i) ∧ (∀ k, 0 ≤ D.sellerInterim sv k k)

/-- DEFINITION. Exact budget balance. -/
def ExactBB : Prop := ∀ j k, D.receipt j k = D.pay j k

end DiscreteMech

/-- DEFINITION. The witness mechanism: trade except when the buyer values the object at `1`
and the seller at `2`; prices `1`, `3/2`, `2` on the three trading pairs; no transfer
otherwise. -/
noncomputable def witness : DiscreteMech where
  q := ![![1, 0], ![1, 1]]
  pay := ![![1, 0], ![3 / 2, 2]]
  receipt := ![![1, 0], ![3 / 2, 2]]

/-- PROVED. With buyer values `{1, 3}` and seller values `{0, 2}`, independent and equally
likely (supports overlap: `0 < 1 < 2 < 3`), there is an ex post efficient, Bayesian
incentive-compatible, interim individually rational, exactly budget-balanced mechanism. -/
theorem bayesian_efficient_trade_exists_discrete :
    let bv : Fin 2 → ℝ := ![1, 3]
    let sv : Fin 2 → ℝ := ![0, 2]
    (sv 0 < bv 0 ∧ bv 0 < sv 1 ∧ sv 1 < bv 1) ∧
      ∃ D : DiscreteMech, D.Efficient bv sv ∧ D.BIC bv sv ∧ D.InterimIR bv sv ∧ D.ExactBB := by
  intro bv sv
  refine ⟨by norm_num [bv, sv], witness, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro j k
    fin_cases j <;> fin_cases k <;> norm_num [bv, sv, witness]
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [DiscreteMech.buyerInterim, Fin.sum_univ_two, bv, witness]
  · intro k l
    fin_cases k <;> fin_cases l <;>
      norm_num [DiscreteMech.sellerInterim, Fin.sum_univ_two, sv, witness]
  · intro i
    fin_cases i <;> norm_num [DiscreteMech.buyerInterim, Fin.sum_univ_two, bv, witness]
  · intro k
    fin_cases k <;> norm_num [DiscreteMech.sellerInterim, Fin.sum_univ_two, sv, witness]
  · intro j k
    fin_cases j <;> fin_cases k <;> rfl

end FortyTwo.Economics.BilateralTrade
