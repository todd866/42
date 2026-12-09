/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Power.Lanchester
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

/-!
# Reverse dominance hierarchy: when subordinates can suppress an aspiring dominant

C. Boehm (1993), "Egalitarian behavior and reverse dominance hierarchy", *Current Anthropology*
34(3):227–254, doi 10.1086/204166; C. Boehm (1999), *Hierarchy in the Forest: The Evolution of
Egalitarian Behavior*, Harvard University Press, doi 10.4159/9780674028449. Boehm's thesis is
that egalitarian bands are not hierarchy-free: the many hold power over any one person who tries
to dominate them. The model below is a stylised formalisation, not Boehm's own.

## Setting

An aspiring dominant has fighting strength `E > 0`. There are `n` subordinates.

* **Additive strength.** A coalition `C` suppresses the dominant iff its summed strength exceeds
  `E`. With equal strengths `e > 0` a coalition of size `k` wins iff `E < k·e`, and the minimal
  winning size is `kmin = ⌊E/e⌋₊ + 1` (`additive_winning_iff`).
* **Lanchester square strength.** If the contest is fought under the square law
  (`Anthro.Power.Lanchester`) between `k` coalition members of effectiveness `e` and the
  dominant's faction of `d` fighters of effectiveness `E`, the square-law winning inequality
  is `E·d² < e·k²`, which holds iff `d·√(E/e) < k` (`square_winning_iff`, for
  `E, d, k ≥ 0`, `e > 0`); under the square-law equations a coalition meeting it eliminates the
  faction in finite time (`coalition_eliminates_faction`). A coalition (`k ≥ 1`) that wins
  additively against a lone dominant satisfies `E < e·k²` (`additive_imp_square`).

## Participation game (equal strengths, additive)

The exact minimal size and the game below cover equal strengths only. For unequal strengths the
file proves only that some coalition can win iff all together can, and a lower bound on its size.

Each subordinate decides whether to join. Joining costs `c > 0`. If the coalition wins, nobody is
dominated; if it fails, everyone is dominated, losing `g`. A coalition of size `k ≤ n` is
*stable* if no member gains by leaving and no outsider gains by joining.

* `stable_winning_iff`: a stable winning coalition exists iff `kmin ≤ n` and `c ≤ g`; it then has
  exactly `kmin` members (`stable_winning_eq_kmin`), each of them pivotal. A larger coalition is
  never stable: a member could leave and still win.
* `empty_coalition_stable`: when `kmin ≥ 2`, the empty coalition is also stable. The
  participation game has at least two equilibria; which one is played is a coordination question the
  model does not settle.

## Coordination premise and the egalitarian equilibrium

**NAMED PREMISE (coordination).** Subordinates form a stable winning coalition whenever one exists,
and none otherwise. The model does not derive this: it assumes the subordinates can communicate,
agree on who joins, and trust one another to show up (Boehm's survey describes sanctions such
as ridicule and ostracism [verify]). The premise is the hypothesis `hcoord` of
`egalitarian_iff`.

Under that premise the dominant, who gains `G > 0` by dominating unopposed and suffers a sanction
`P > 0` if suppressed, prefers to refrain iff `kmin ≤ n ∧ c ≤ g` (`egalitarian_iff`). That is the
egalitarian equilibrium: no one dominates because the many would stop it.
-/

namespace Unification.Anthro.Power.ReverseDominance

open Finset

noncomputable section

/-! ## Heterogeneous additive strength -/

section Heterogeneous

variable {ι : Type*} [Fintype ι] (w : ι → ℝ) (E : ℝ)

/-- A coalition suppresses the dominant if its summed strength exceeds the dominant's. -/
def Suppresses (C : Finset ι) : Prop := E < ∑ i ∈ C, w i

/-- **Some coalition can suppress iff all subordinates together can** (nonnegative strengths). -/
theorem exists_suppressing_iff (hw : ∀ i, 0 ≤ w i) :
    (∃ C : Finset ι, Suppresses w E C) ↔ Suppresses w E univ := by
  constructor
  · rintro ⟨C, hC⟩
    exact lt_of_lt_of_le hC (sum_le_sum_of_subset_of_nonneg (subset_univ C)
      fun i _ _ => hw i)
  · exact fun h => ⟨univ, h⟩

omit [Fintype ι] in
/-- **Size lower bound.** If no subordinate is stronger than `m`, a suppressing coalition has more
than `E/m` members: `E < |C|·m`. -/
theorem suppressing_card_lower {m : ℝ} (hm : ∀ i, w i ≤ m) {C : Finset ι}
    (hC : Suppresses w E C) : E < C.card * m := by
  have : ∑ i ∈ C, w i ≤ ∑ _i ∈ C, m := sum_le_sum fun i _ => hm i
  rw [sum_const, nsmul_eq_mul] at this
  exact lt_of_lt_of_le hC this

end Heterogeneous

/-! ## Equal strengths -/

/-- Minimal winning coalition size under additive strength, `⌊E/e⌋₊ + 1`. -/
def kmin (E e : ℝ) : ℕ := ⌊E / e⌋₊ + 1

/-- A coalition of `k` members of strength `e` beats a dominant of strength `E`. -/
def Winning (E e : ℝ) (k : ℕ) : Prop := E < k * e

/-- **Minimal coalition size (additive).** For `E ≥ 0`, `e > 0`: `k` members win iff
`k ≥ ⌊E/e⌋₊ + 1`. -/
theorem additive_winning_iff {E e : ℝ} (hE : 0 ≤ E) (he : 0 < e) (k : ℕ) :
    Winning E e k ↔ kmin E e ≤ k := by
  unfold Winning kmin
  rw [Nat.add_one_le_iff, Nat.floor_lt (div_nonneg hE he.le), div_lt_iff₀ he]

/-- The minimal winning coalition wins and loses if any one member leaves. -/
theorem kmin_pivotal {E e : ℝ} (hE : 0 ≤ E) (he : 0 < e) :
    Winning E e (kmin E e) ∧ ¬ Winning E e (kmin E e - 1) := by
  refine ⟨(additive_winning_iff hE he _).2 le_rfl, fun h => ?_⟩
  have := (additive_winning_iff hE he _).1 h
  unfold kmin at this
  omega

/-- **Square-law winning condition.** For `k` coalition members of effectiveness `e` against a
dominant faction of `d` fighters of effectiveness `E`, the square-law winning inequality
`E·d² < e·k²` holds iff `d·√(E/e) < k`. This is an inequality, not the ODE; elimination is
`coalition_eliminates_faction`. -/
theorem square_winning_iff {E e d k : ℝ} (hE : 0 ≤ E) (he : 0 < e) (hd : 0 ≤ d) (hk : 0 ≤ k) :
    E * d ^ 2 < e * k ^ 2 ↔ d * Real.sqrt (E / e) < k := by
  have hs : 0 ≤ d * Real.sqrt (E / e) := mul_nonneg hd (Real.sqrt_nonneg _)
  have hsq : (d * Real.sqrt (E / e)) ^ 2 = E * d ^ 2 / e := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hE he.le)]
    ring
  rw [← pow_lt_pow_iff_left₀ hs hk two_ne_zero, hsq, div_lt_iff₀ he, mul_comm (k ^ 2)]

/-- **The square law favours the many.** A coalition (`k ≥ 1`) that wins under additive strength
against a lone dominant also satisfies the square-law winning inequality `E < e·k²`. -/
theorem additive_imp_square {E e : ℝ} (he : 0 < e) {k : ℕ} (hk : 1 ≤ k)
    (h : Winning E e k) : E * 1 ^ 2 < e * (k : ℝ) ^ 2 := by
  unfold Winning at h
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hkk he.le]

/-- **Example.** A dominant four times as strong as each subordinate needs five subordinates
against him under additive strength but only three under the square law. -/
theorem four_times_stronger_example :
    kmin 4 1 = 5 ∧ ¬ ((4 : ℝ) * 1 ^ 2 < 1 * 2 ^ 2) ∧ (4 : ℝ) * 1 ^ 2 < 1 * 3 ^ 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold kmin
  norm_num

/-- **Square-law coalition eliminates the dominant's faction.** If the coalition (`x`, starting at
`k > 0` members of effectiveness `e > 0`) and the faction (`y`, starting at `d > 0` fighters of
effectiveness `E > 0`) obey Lanchester's square law and `E·d² < e·k²`, the faction is eliminated
at a finite time with `√(k² - (E/e)·d²)` coalition members left. -/
theorem coalition_eliminates_faction {E e : ℝ} (hE : 0 < E) (he : 0 < e) {x y : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (-E * y t) t) (hy : ∀ t, HasDerivAt y (-e * x t) t)
    (hx0 : 0 < x 0) (hy0 : 0 < y 0) (hwin : E * y 0 ^ 2 < e * x 0 ^ 2) :
    ∃ T, 0 ≤ T ∧ y T = 0 ∧ x T = Real.sqrt (x 0 ^ 2 - E / e * y 0 ^ 2) := by
  obtain ⟨T, hT, hyT, -, hxT⟩ := square_law_winner he hE hx hy hx0 hy0 hwin
  exact ⟨T, hT, hyT, hxT⟩

/-! ## Participation game -/

/-- Game parameters: dominant strength `E`, subordinate strength `e`, number of subordinates `n`,
cost of joining `c`, loss from being dominated `g`. -/
structure Params where
  E : ℝ
  e : ℝ
  n : ℕ
  c : ℝ
  g : ℝ

variable (p : Params)

open Classical in
/-- A member's payoff in a coalition of size `k`. -/
def memberPayoff (k : ℕ) : ℝ := if Winning p.E p.e k then -p.c else -p.g - p.c

open Classical in
/-- A non-member's payoff when the coalition has size `k`. -/
def outsiderPayoff (k : ℕ) : ℝ := if Winning p.E p.e k then 0 else -p.g

/-- A coalition of size `k ≤ n` is stable: no member gains by leaving, no outsider by joining. -/
def Stable (k : ℕ) : Prop :=
  k ≤ p.n ∧ (1 ≤ k → outsiderPayoff p (k - 1) ≤ memberPayoff p k) ∧
    (k < p.n → memberPayoff p (k + 1) ≤ outsiderPayoff p k)

/-- **Stable winning coalitions have exactly `kmin` members.** -/
theorem stable_winning_eq_kmin (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c) {k : ℕ}
    (hw : Winning p.E p.e k) (hs : Stable p k) : k = kmin p.E p.e := by
  have hk := (additive_winning_iff hE he k).1 hw
  by_contra hne
  have hgt : kmin p.E p.e ≤ k - 1 := by omega
  have hw1 : Winning p.E p.e (k - 1) := (additive_winning_iff hE he _).2 hgt
  have h1 : 1 ≤ k := by unfold kmin at hk; omega
  have := hs.2.1 h1
  unfold outsiderPayoff memberPayoff at this
  simp only [hw1, hw, ↓reduceIte] at this
  linarith

/-- **Exact condition for a suppressing coalition.** With `E ≥ 0`, `e > 0`, `c > 0`, a stable
winning coalition exists iff `kmin ≤ n` and `c ≤ g`. -/
theorem stable_winning_iff (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c) :
    (∃ k, Winning p.E p.e k ∧ Stable p k) ↔ kmin p.E p.e ≤ p.n ∧ p.c ≤ p.g := by
  obtain ⟨hwk, hnw⟩ := kmin_pivotal hE he
  constructor
  · rintro ⟨k, hw, hs⟩
    have hk := stable_winning_eq_kmin p hE he hc hw hs
    subst hk
    refine ⟨hs.1, ?_⟩
    have := hs.2.1 (by unfold kmin; omega)
    unfold outsiderPayoff memberPayoff at this
    simp only [hnw, hwk, ↓reduceIte] at this
    linarith
  · rintro ⟨hn, hcg⟩
    refine ⟨kmin p.E p.e, hwk, hn, fun _ => ?_, fun _ => ?_⟩
    · unfold outsiderPayoff memberPayoff
      simp only [hnw, hwk, ↓reduceIte]
      linarith
    · have hw1 : Winning p.E p.e (kmin p.E p.e + 1) :=
        (additive_winning_iff hE he _).2 (Nat.le_succ _)
      unfold outsiderPayoff memberPayoff
      simp only [hw1, hwk, ↓reduceIte]
      linarith

/-- **The empty coalition is also stable** when at least two members are needed (`kmin ≥ 2`),
and `c ≥ 0`: a lone joiner cannot win, so nobody starts. This is the coordination
problem the premise below assumes away. -/
theorem empty_coalition_stable (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 ≤ p.c)
    (h2 : 2 ≤ kmin p.E p.e) : Stable p 0 := by
  have hn0 : ¬ Winning p.E p.e 0 := fun h => by
    have := (additive_winning_iff hE he 0).1 h; omega
  have hn1 : ¬ Winning p.E p.e 1 := fun h => by
    have := (additive_winning_iff hE he 1).1 h; omega
  refine ⟨Nat.zero_le _, fun h => absurd h (by omega), fun _ => ?_⟩
  unfold outsiderPayoff memberPayoff
  simp only [hn1, hn0, ↓reduceIte]
  linarith

/-! ## The dominant's decision under the coordination premise -/

open Classical in
/-- The dominant's payoff from trying to dominate, given whether the subordinates respond with a
coalition (`responds`): `-P` if they do, `G` if not. Refraining pays `0`. -/
def dominatePayoff (responds : Prop) (G P : ℝ) : ℝ := if responds then -P else G

/-- **Egalitarian equilibrium (CONDITIONAL on the coordination premise `hcoord`).**
NAMED PREMISE `hcoord`: the subordinates respond with a coalition iff a stable winning coalition
exists. With `E ≥ 0`, `e > 0`, `c > 0`, `G > 0`, `P > 0`: trying to dominate pays less than
refraining iff `kmin ≤ n` and `c ≤ g`. `empty_coalition_stable` shows the premise is not
automatic: doing nothing is also an equilibrium of the participation game. -/
theorem egalitarian_iff (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c) {G P : ℝ}
    (hG : 0 < G) (hP : 0 < P) {responds : Prop}
    (hcoord : responds ↔ ∃ k, Winning p.E p.e k ∧ Stable p k) :
    dominatePayoff responds G P < 0 ↔ kmin p.E p.e ≤ p.n ∧ p.c ≤ p.g := by
  rw [← stable_winning_iff p hE he hc, ← hcoord]
  unfold dominatePayoff
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by linarith⟩
  · exact ⟨fun h' => absurd h' (by linarith), fun h' => absurd h' h⟩

end

end Unification.Anthro.Power.ReverseDominance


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
