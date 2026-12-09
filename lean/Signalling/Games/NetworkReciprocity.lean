/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Data.Int.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# Network reciprocity on a line: the `k = 2` case of `b/c > k`, exactly

Nowak's rule for network reciprocity, `b/c > k` for a graph of degree `k`, comes from a pair
approximation under weak selection with death–birth updating (Ohtsuki, Hauert, Lieberman &
Nowak 2006); it is not an exact theorem about a fixed graph. This file proves an exact,
deterministic statement on the simplest regular graph, the line (and so any long cycle),
where `k = 2`.

Model. Individuals sit on the integers; each has the two neighbours `i - 1`, `i + 1`. A
cooperator pays `c` for each neighbour (`2c` in all) and each neighbour receives `b`; a
defector pays nothing. Death–birth updating with imitation of the best: when the individual at
`i` dies, the site takes the strategy of whichever neighbour has the strictly higher payoff,
and keeps its strategy if the two neighbours tie.

Start from a block of `L ≥ 3` cooperators at sites `0, …, L - 1`, defectors elsewhere.

* `block_true`, `block_false_ge`: site `i` is in the block when `0 ≤ i < L`, and outside it
  when `i ≥ L` (sites `i < 0` are not covered by these two lemmas).
* `defector_converts_iff`: if the defector at site `L`, just right of the block, dies, the site
  becomes a cooperator iff `b > 2c`.
* `cooperator_reverts_iff`: if the cooperator at site `L - 1`, the block's right edge, dies,
  the site becomes a defector iff `b < 2c`.

So, at its right edge, the cooperative block grows iff `b > 2c` and shrinks iff `b < 2c`; for
`c > 0` these read `b/c > 2 = k` and `b/c < 2`. The left edge is the mirror image and is not
stated separately. What is not proved: anything for `k > 2`, other graphs, stochastic
imitation, or weak selection.

## References
* M. A. Nowak, *Five rules for the evolution of cooperation*, Science 314 (2006), 1560–1563.
* H. Ohtsuki, C. Hauert, E. Lieberman & M. A. Nowak, *A simple rule for the evolution of
  cooperation on graphs and social networks*, Nature 441 (2006), 502–505.
-/

namespace Unification.Signalling.GameTheory.NetworkReciprocity

/-- DEFINITION. Payoff of the individual at `i` in configuration `s` (`true` = cooperator). -/
def pay (b c : ℚ) (s : ℤ → Bool) (i : ℤ) : ℚ :=
  (if s (i - 1) then b else 0) + (if s (i + 1) then b else 0) - (if s i then 2 * c else 0)

/-- DEFINITION. Death–birth updating with imitation of the best neighbour; ties keep the
strategy. -/
def update (b c : ℚ) (s : ℤ → Bool) (i : ℤ) : Bool :=
  if pay b c s (i + 1) < pay b c s (i - 1) then s (i - 1)
  else if pay b c s (i - 1) < pay b c s (i + 1) then s (i + 1)
  else s i

/-- DEFINITION. Cooperators at `0, …, L - 1`, defectors elsewhere. -/
def block (L : ℤ) (i : ℤ) : Bool := decide (0 ≤ i ∧ i < L)

/-- ILLUSTRATION (unpacks `block`). Sites `0 ≤ i < L` are cooperators. -/
theorem block_true {L i : ℤ} (h0 : 0 ≤ i) (h1 : i < L) : block L i = true := by
  simp [block, h0, h1]

/-- ILLUSTRATION (unpacks `block`). Sites `i ≥ L` are defectors. -/
theorem block_false_ge {L i : ℤ} (h : L ≤ i) : block L i = false := by
  simp [block]; intro; omega

/-- PROVED. The defector at site `L`, next to the block, becomes a cooperator iff `b > 2c`. -/
theorem defector_converts_iff {b c : ℚ} {L : ℤ} (hL : 3 ≤ L) :
    update b c (block L) L = true ↔ 2 * c < b := by
  have sm2 : block L (L - 1 - 1) = true := block_true (by omega) (by omega)
  have sm1 : block L (L - 1) = true := block_true (by omega) (by omega)
  have s0 : block L L = false := block_false_ge le_rfl
  have sp1 : block L (L + 1) = false := block_false_ge (by omega)
  have sp2 : block L (L + 1 + 1) = false := block_false_ge (by omega)
  have e1 : pay b c (block L) (L + 1) = 0 := by
    unfold pay
    rw [show L + 1 - 1 = L by ring, s0, sp2, sp1]
    simp
  have e2 : pay b c (block L) (L - 1) = b - 2 * c := by
    unfold pay
    rw [show L - 1 + 1 = L by ring, sm2, s0, sm1]
    simp
  unfold update
  rw [e1, e2]
  constructor
  · intro h
    by_contra hb
    push Not at hb
    split_ifs at h with h1 h2
    · linarith
    · rw [sp1] at h; exact absurd h (by decide)
    · rw [s0] at h; exact absurd h (by decide)
  · intro h
    have hlt : (0 : ℚ) < b - 2 * c := by linarith
    simp only [hlt, ↓reduceIte, sm1]

/-- PROVED. The cooperator at site `L - 1`, the block's edge, becomes a defector iff `b < 2c`. -/
theorem cooperator_reverts_iff {b c : ℚ} {L : ℤ} (hL : 3 ≤ L) :
    update b c (block L) (L - 1) = false ↔ b < 2 * c := by
  have sm3 : block L (L - 1 - 1 - 1) = true := block_true (by omega) (by omega)
  have sm2 : block L (L - 1 - 1) = true := block_true (by omega) (by omega)
  have sm1 : block L (L - 1) = true := block_true (by omega) (by omega)
  have s0 : block L L = false := block_false_ge le_rfl
  have sp1 : block L (L + 1) = false := block_false_ge (by omega)
  have e1 : pay b c (block L) (L - 1 + 1) = b := by
    unfold pay
    rw [show L - 1 + 1 - 1 = L - 1 by ring, show L - 1 + 1 + 1 = L + 1 by ring,
      show L - 1 + 1 = L by ring, sm1, sp1, s0]
    simp
  have e2 : pay b c (block L) (L - 1 - 1) = 2 * b - 2 * c := by
    unfold pay
    rw [show L - 1 - 1 + 1 = L - 1 by ring, sm3, sm1, sm2]
    simp; ring
  unfold update
  rw [e1, e2]
  constructor
  · intro h
    by_contra hb
    push Not at hb
    split_ifs at h with h1 h2
    · rw [sm2] at h; exact absurd h (by decide)
    · linarith
    · rw [sm1] at h; exact absurd h (by decide)
  · intro h
    have h1 : ¬ (b < 2 * b - 2 * c) := by linarith
    have h2 : 2 * b - 2 * c < b := by linarith
    simp only [h1, h2, ↓reduceIte, show L - 1 + 1 = L by ring, s0]

end Unification.Signalling.GameTheory.NetworkReciprocity

#print axioms Unification.Signalling.GameTheory.NetworkReciprocity.defector_converts_iff
#print axioms Unification.Signalling.GameTheory.NetworkReciprocity.cooperator_reverts_iff
