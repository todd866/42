/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Codes.Landau

/-!
# Measured flatness is not flatness

A group can read as flat on one dominance measure (pairwise aggression, displacement wins,
Landau's `h`) and still be strictly ordered in dimensions the measure ignores: access,
deference, coalition support, information, marriage choice.

## Model (DEFINITION)

A person's status is a vector `v : Fin d → ℝ`, ordered coordinatewise (the product order).
A measurement is any map `μ` from status vectors to some set of readings. `μ` ignores
coordinate `c` when changing `v c` never changes the reading. A coordinate projection that
omits `c` is an example (`restrict_ignores`).

## Main results (PROVED)

* `hidden_chain`: if `μ` ignores coordinate `c`, then for every `n` there are `n` people whose
  statuses form a strict chain (a linear order in the product order) and whose readings are
  all identical.
* `no_information`: if `μ` ignores `c`, every pattern of status in coordinate `c` (all tied,
  a strict chain, any depth) is compatible with the same constant reading. The reading carries
  no information about hierarchy in `c`.
* `flat_vs_chain`: in particular, a fully tied group and a strict chain of the same size give
  identical readings.
* `chain_landau_zero`: combining the two, for `n ≥ 2` a strict chain scored by such contests
  has `h = 0`.
* `draw_score_landau_zero`: if contest outcomes depend only on readings, and every contest
  hands out one point, then on such a group every contest is a draw, every score is
  `(n - 1)/2`, and Landau's `h` is `0`, although status is a total order.
* `cyclic3_landau_zero`: a balanced three-person tournament (each beats the next, cyclically)
  has `h = 0`.
* `cyclic3_with_chain` (ILLUSTRATION, a juxtaposition): if `μ` ignores `c`, there are three
  statuses in a strict chain with identical readings, and the balanced tournament on three
  people has `h = 0`. When contest outcomes are not fixed by status (only by readings or by
  other factors), the balanced result is consistent with that chain; the theorem only places
  the two facts side by side.

Why "ignores a coordinate" and not "fewer coordinates": a measurement into fewer coordinates
that is not required to be continuous or linear can be injective (`ℝ^d` and `ℝ` have the same
cardinality), so fewer readings alone do not force ties. The hypothesis used here, that some
coordinate the order depends on is not read at all, is the one that does.

THESIS (not proved): that some societies described as egalitarian are flat only on the
dimension measured (open aggression and displacement) and ordered on others.
-/

namespace Anthro.Codes.MeasuredFlatness

open Finset Anthro.Codes.Landau

noncomputable section

variable {d : ℕ} {β : Type*}

/-- DEFINITION. `μ` ignores coordinate `c`. -/
def Ignores (μ : (Fin d → ℝ) → β) (c : Fin d) : Prop :=
  ∀ v a, μ (Function.update v c a) = μ v

/-- PROVED. Restricting to a set of coordinates that omits `c` ignores `c`. -/
theorem restrict_ignores (S : Set (Fin d)) {c : Fin d} (hc : c ∉ S) :
    Ignores (fun v : Fin d → ℝ => fun s : S => v s) c := by
  intro v a
  funext s
  have : (s : Fin d) ≠ c := fun h => hc (h ▸ s.2)
  simp [Function.update_of_ne this]

/-- DEFINITION. Statuses equal to `v₀` except that coordinate `c` takes the values `h`. -/
def lift (v₀ : Fin d → ℝ) (c : Fin d) {ι : Type*} (h : ι → ℝ) (i : ι) : Fin d → ℝ :=
  Function.update v₀ c (h i)

/-- PROVED (helper). -/
lemma lift_reading {μ : (Fin d → ℝ) → β} {c : Fin d} (hμ : Ignores μ c) (v₀ : Fin d → ℝ)
    {ι : Type*} (h : ι → ℝ) (i : ι) : μ (lift v₀ c h i) = μ v₀ := hμ v₀ (h i)

/-- PROVED (helper). -/
lemma lift_lt (v₀ : Fin d → ℝ) (c : Fin d) {a b : ℝ} (hab : a < b) :
    Function.update v₀ c a < Function.update v₀ c b := by
  rw [Pi.lt_def]
  refine ⟨fun k => ?_, c, by simp [hab]⟩
  by_cases hk : k = c
  · subst hk; simp [hab.le]
  · simp [Function.update_of_ne hk]

/-- PROVED. A measurement that ignores coordinate `c` is compatible with a strict chain of any
length whose readings are all identical. -/
theorem hidden_chain {μ : (Fin d → ℝ) → β} {c : Fin d} (hμ : Ignores μ c) (v₀ : Fin d → ℝ)
    (n : ℕ) : ∃ x : Fin n → (Fin d → ℝ), StrictMono x ∧ ∀ i j, μ (x i) = μ (x j) := by
  refine ⟨lift v₀ c (fun i : Fin n => (i : ℝ)), fun i j hij => lift_lt v₀ c ?_,
    fun i j => by rw [lift_reading hμ, lift_reading hμ]⟩
  exact (show ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) from Nat.cast_lt.mpr hij)

/-- PROVED. No information: for every status pattern `h` in coordinate `c`, there are
statuses carrying exactly that pattern whose readings all equal `μ v₀`. -/
theorem no_information {μ : (Fin d → ℝ) → β} {c : Fin d} (hμ : Ignores μ c)
    (v₀ : Fin d → ℝ) {ι : Type*} (h : ι → ℝ) :
    ∃ x : ι → (Fin d → ℝ), (∀ i, x i c = h i) ∧ ∀ i, μ (x i) = μ v₀ :=
  ⟨lift v₀ c h, fun i => by simp [lift], lift_reading hμ v₀ h⟩

/-- PROVED. A fully tied group and a strict chain of the same size give identical readings. -/
theorem flat_vs_chain {μ : (Fin d → ℝ) → β} {c : Fin d} (hμ : Ignores μ c) (v₀ : Fin d → ℝ)
    (n : ℕ) :
    ∃ flat chain : Fin n → (Fin d → ℝ),
      (∀ i j, flat i = flat j) ∧ StrictMono chain ∧ ∀ i, μ (flat i) = μ (chain i) := by
  refine ⟨fun _ => v₀, lift v₀ c (fun i : Fin n => (i : ℝ)), fun _ _ => rfl,
    fun i j hij => lift_lt v₀ c (show ((i : ℕ) : ℝ) < ((j : ℕ) : ℝ) from Nat.cast_lt.mpr hij),
    fun i => ?_⟩
  rw [lift_reading hμ]

/-- DEFINITION. Score of `i` when contest points depend only on readings: `o a b` points to
the person with reading `a` against reading `b`. -/
def readingScore {n : ℕ} (o : β → β → ℝ) (r : Fin n → β) (i : Fin n) : ℝ :=
  ∑ j, if i = j then 0 else o (r i) (r j)

/-- PROVED. For `n ≥ 2` (where Landau's index is defined), if each contest hands out one point
(`o a b + o b a = 1`) and outcomes depend only on readings, then on a group with identical
readings every score is `(n - 1)/2` and Landau's `h` is `0`. Combined with `hidden_chain`, this holds for a group whose status is a strict
chain. -/
theorem draw_score_landau_zero {n : ℕ} (_hn : 2 ≤ n) {o : β → β → ℝ}
    (ho : ∀ a b, o a b + o b a = 1) {r : Fin n → β} (hr : ∀ i j, r i = r j) :
    (∀ i, readingScore o r i = ((n : ℝ) - 1) / 2) ∧ landau n (readingScore o r) = 0 := by
  have hs : ∀ i, readingScore o r i = ((n : ℝ) - 1) / 2 := by
    intro i
    have half : ∀ j, o (r i) (r j) = 1 / 2 := by
      intro j; have := ho (r i) (r i); rw [hr i j] at this ⊢; linarith
    unfold readingScore
    simp_rw [half]
    have e : ∀ j : Fin n,
        (if i = j then (0 : ℝ) else 1 / 2) = (1 / 2) * (if i = j then 0 else 1) := by
      intro j; split_ifs <;> ring
    simp_rw [e]
    rw [← mul_sum]
    have h1 : ∑ j : Fin n, (if i = j then (0 : ℝ) else 1) = n - 1 := by
      have : ∀ j : Fin n, (if i = j then (0 : ℝ) else 1) = 1 - if i = j then 1 else 0 := by
        intro j; split_ifs <;> ring
      simp_rw [this]
      rw [sum_sub_distrib, sum_ite_eq univ i]
      simp
    rw [h1]; ring
  refine ⟨hs, ?_⟩
  unfold landau
  simp [hs]

/-- PROVED. A strict chain of statuses whose contest points depend only on a measurement that
ignores coordinate `c`, with one point per contest: Landau's `h` is `0` although status is a
linear order (`n ≥ 2` people, where the index is defined). -/
theorem chain_landau_zero {μ : (Fin d → ℝ) → β} {c : Fin d} (hμ : Ignores μ c)
    (v₀ : Fin d → ℝ) {n : ℕ} (hn : 2 ≤ n) {o : β → β → ℝ} (ho : ∀ a b, o a b + o b a = 1) :
    ∃ x : Fin n → (Fin d → ℝ), StrictMono x ∧ landau n (readingScore o (μ ∘ x)) = 0 := by
  obtain ⟨x, hx, hr⟩ := hidden_chain hμ v₀ n
  exact ⟨x, hx, (draw_score_landau_zero hn ho (r := μ ∘ x) hr).2⟩

/-- DEFINITION. The cyclic three-person tournament: `i` beats `i + 1`. -/
def cyclic3 : Tournament 3 where
  beats i j := decide (j = i + 1)
  irrefl i := by revert i; decide
  asymm i j := by revert i j; decide
  total i j := by revert i j; decide

/-- PROVED. The cyclic three-person tournament has Landau's `h = 0`. -/
theorem cyclic3_landau_zero : landau 3 cyclic3.score = 0 := by
  have hs : ∀ i, cyclic3.score i = 1 := by
    intro i
    unfold Tournament.score Tournament.ind
    rw [Fin.sum_univ_three]
    fin_cases i <;> simp [cyclic3]
  unfold landau
  simp [hs]
  norm_num

/-- ILLUSTRATION (a juxtaposition). If `μ` ignores `c`, there are three statuses in a strict
chain with identical readings, and the balanced three-person tournament has `h = 0`. -/
theorem cyclic3_with_chain {μ : (Fin d → ℝ) → β} {c : Fin d} (hμ : Ignores μ c)
    (v₀ : Fin d → ℝ) :
    (∃ x : Fin 3 → (Fin d → ℝ), StrictMono x ∧ ∀ i j, μ (x i) = μ (x j)) ∧
    landau 3 cyclic3.score = 0 :=
  ⟨hidden_chain hμ v₀ 3, cyclic3_landau_zero⟩

end

end Anthro.Codes.MeasuredFlatness
