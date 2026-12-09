/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Incomplete contracts, hold-up and ownership (Grossman and Hart 1986; Hart and Moore 1990)

Two persons, `A` and `B`, will trade using one physical asset. Before trading, each makes a
relationship-specific investment, `x` (by `A`) and `y` (by `B`), at private cost `x²/2` and
`y²/2`. The investments cannot be written into a contract, so terms are bargained afterwards.
Trading inside the relationship yields `V = a x + b y` (`a, b ≥ 0` measure how much each
person's investment matters). If bargaining fails, the owner of the asset keeps the use of it
and retains a fraction `θ ∈ [0, 1]` of the value of her own investment; a non-owner retains
nothing. Ownership is a choice of the two persons before investing: `A` owns, `B` owns, or
nobody (the asset is idle without agreement).

Ex post they bargain over the gains from trade: each receives her outside option plus half the
surplus above the two outside options (the Nash bargaining solution with transferable utility,
`nash_split`).

## Main results

* `investment_equilibrium`: in each ownership structure the investment game has a unique Nash
  equilibrium: the owner invests `(1 + θ)/2` of her marginal value, a non-owner `1/2`.
* `underinvestment`: for `θ < 1` and `a, b > 0`, any equilibrium (`IsEq`) has both persons
  investing strictly less than the first best `x = a`, `y = b`: specific investment is
  underprovided.
* `ownership_gap`: total surplus with `A` owning minus with `B` owning is exactly
  `(a² - b²) θ (2 - θ)/8`.
* `owner_choice`: for `θ ∈ (0, 1]`, giving ownership to `A` yields strictly more total surplus
  than giving it to `B` iff `a > b`: the asset should go to the person whose investment matters
  more.
* `ownership_beats_none`: owning by either party beats leaving the asset unowned, by
  `a² θ (2 - θ)/8` (resp. `b² θ (2 - θ)/8`).

This complements `FortyTwo.Law.Enforcement.Holdup` (law branch: hold-up of payment after
performance); here the hold-up is of returns to investment made before trading.

## References

* S. J. Grossman and O. D. Hart (1986), "The costs and benefits of ownership: a theory of
  vertical and lateral integration", *Journal of Political Economy* 94(4), 691–719.
* O. Hart and J. Moore (1990), "Property rights and the nature of the firm", *Journal of
  Political Economy* 98(6), 1119–1158.
-/

namespace FortyTwo.Economics.PropertyRights

/-- DEFINITION. Who owns the asset. -/
inductive Owner
  | A
  | B
  | none
  deriving DecidableEq

/-- DEFINITION. `A`'s outside option. -/
def outA (θ a : ℝ) : Owner → ℝ → ℝ
  | .A, x => θ * a * x
  | _, _ => 0

/-- DEFINITION. `B`'s outside option. -/
def outB (θ b : ℝ) : Owner → ℝ → ℝ
  | .B, y => θ * b * y
  | _, _ => 0

/-- DEFINITION. Value of trade inside the relationship. -/
def value (a b x y : ℝ) : ℝ := a * x + b * y

/-- BRIDGE (Nash bargaining with transferable utility). Splitting `V` as `s` to `A` and `V - s`
to `B`, with outside options `oA`, `oB`, the Nash product `(s - oA)(V - s - oB)` is maximised
exactly at `s = oA + (V - oA - oB)/2`. -/
theorem nash_split (V oA oB s : ℝ) :
    (s - oA) * (V - s - oB) ≤
      (oA + (V - oA - oB) / 2 - oA) * (V - (oA + (V - oA - oB) / 2) - oB) ∧
    ((s - oA) * (V - s - oB) =
      (oA + (V - oA - oB) / 2 - oA) * (V - (oA + (V - oA - oB) / 2) - oB) →
        s = oA + (V - oA - oB) / 2) := by
  constructor
  · nlinarith [sq_nonneg (s - oA - (V - oA - oB) / 2)]
  · intro h
    have : (s - oA - (V - oA - oB) / 2) ^ 2 = 0 := by nlinarith
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    linarith

/-- DEFINITION. `A`'s payoff: outside option plus half the bargaining surplus, less her cost. -/
noncomputable def payA (θ a b : ℝ) (o : Owner) (x y : ℝ) : ℝ :=
  outA θ a o x + (value a b x y - outA θ a o x - outB θ b o y) / 2 - x ^ 2 / 2

/-- DEFINITION. `B`'s payoff. -/
noncomputable def payB (θ a b : ℝ) (o : Owner) (x y : ℝ) : ℝ :=
  outB θ b o y + (value a b x y - outA θ a o x - outB θ b o y) / 2 - y ^ 2 / 2

/-- DEFINITION. A Nash equilibrium of the investment game. -/
def IsEq (θ a b : ℝ) (o : Owner) (x y : ℝ) : Prop :=
  (∀ x', payA θ a b o x' y ≤ payA θ a b o x y) ∧ ∀ y', payB θ a b o x y' ≤ payB θ a b o x y

/-- DEFINITION. `A`'s equilibrium investment share: `(1 + θ)/2` if she owns, else `1/2`. -/
noncomputable def shareA (θ : ℝ) : Owner → ℝ
  | .A => (1 + θ) / 2
  | _ => 1 / 2

/-- DEFINITION. `B`'s equilibrium investment share. -/
noncomputable def shareB (θ : ℝ) : Owner → ℝ
  | .B => (1 + θ) / 2
  | _ => 1 / 2

/-- PROVED (helper). `A`'s payoff is `shareA · a · x - x²/2` plus terms not involving `x`. -/
lemma payA_eq (θ a b : ℝ) (o : Owner) (x y : ℝ) :
    payA θ a b o x y = shareA θ o * a * x - x ^ 2 / 2 + (b * y - outB θ b o y) / 2 := by
  cases o <;> simp [payA, outA, outB, shareA, value] <;> ring

/-- PROVED (helper). `B`'s payoff is `shareB · b · y - y²/2` plus terms not involving `y`. -/
lemma payB_eq (θ a b : ℝ) (o : Owner) (x y : ℝ) :
    payB θ a b o x y = shareB θ o * b * y - y ^ 2 / 2 + (a * x - outA θ a o x) / 2 := by
  cases o <;> simp [payB, outA, outB, shareB, value] <;> ring

/-- PROVED. In every ownership structure the investment game has exactly one Nash equilibrium:
`x = shareA · a`, `y = shareB · b`. -/
theorem investment_equilibrium (θ a b : ℝ) (o : Owner) (x y : ℝ) :
    IsEq θ a b o x y ↔ x = shareA θ o * a ∧ y = shareB θ o * b := by
  constructor
  · rintro ⟨hA, hB⟩
    have h1 := hA (shareA θ o * a)
    have h2 := hB (shareB θ o * b)
    rw [payA_eq, payA_eq] at h1
    rw [payB_eq, payB_eq] at h2
    constructor
    · nlinarith [sq_nonneg (x - shareA θ o * a)]
    · nlinarith [sq_nonneg (y - shareB θ o * b)]
  · rintro ⟨rfl, rfl⟩
    constructor
    · intro x'
      rw [payA_eq, payA_eq]
      nlinarith [sq_nonneg (x' - shareA θ o * a)]
    · intro y'
      rw [payB_eq, payB_eq]
      nlinarith [sq_nonneg (y' - shareB θ o * b)]

/-- DEFINITION. Total surplus: value less both investment costs (transfers cancel). -/
noncomputable def surplus (a b x y : ℝ) : ℝ := a * x + b * y - x ^ 2 / 2 - y ^ 2 / 2

/-- DEFINITION. Equilibrium total surplus under ownership structure `o`. -/
noncomputable def eqSurplus (θ a b : ℝ) (o : Owner) : ℝ :=
  surplus a b (shareA θ o * a) (shareB θ o * b)

/-- PROVED. First best: surplus is maximised exactly at `x = a`, `y = b`. -/
theorem first_best (a b x y : ℝ) :
    surplus a b x y ≤ surplus a b a b ∧ (surplus a b x y = surplus a b a b → x = a ∧ y = b) := by
  unfold surplus
  constructor
  · nlinarith [sq_nonneg (x - a), sq_nonneg (y - b)]
  · intro h
    have hx : (x - a) ^ 2 = 0 := by nlinarith [sq_nonneg (x - a), sq_nonneg (y - b)]
    have hy : (y - b) ^ 2 = 0 := by nlinarith [sq_nonneg (x - a), sq_nonneg (y - b)]
    exact ⟨by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 hx],
      by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 hy]⟩

/-- PROVED (stylised corollary of the hold-up idea of Grossman and Hart 1986). With `θ < 1` and
`a, b > 0`, in every ownership structure the equilibrium investments `x`, `y` are strictly below
the first best `a`, `b`. -/
theorem underinvestment {θ a b : ℝ} (hθ : θ < 1) (ha : 0 < a) (hb : 0 < b) (o : Owner)
    {x y : ℝ} (h : IsEq θ a b o x y) : x < a ∧ y < b := by
  rw [investment_equilibrium] at h
  obtain ⟨rfl, rfl⟩ := h
  cases o <;> simp only [shareA, shareB] <;> constructor <;> nlinarith

/-- PROVED. The exact comparison: surplus with `A` owning minus with `B` owning is
`(a² - b²) θ (2 - θ)/8`. -/
theorem ownership_gap (θ a b : ℝ) :
    eqSurplus θ a b .A - eqSurplus θ a b .B = (a ^ 2 - b ^ 2) * θ * (2 - θ) / 8 := by
  simp only [eqSurplus, surplus, shareA, shareB]; ring

/-- PROVED. Owning beats leaving the asset unowned: with `A` owning surplus rises by
`a² θ (2 - θ)/8`, with `B` owning by `b² θ (2 - θ)/8`. -/
theorem ownership_beats_none (θ a b : ℝ) :
    eqSurplus θ a b .A - eqSurplus θ a b .none = a ^ 2 * θ * (2 - θ) / 8 ∧
      eqSurplus θ a b .B - eqSurplus θ a b .none = b ^ 2 * θ * (2 - θ) / 8 := by
  constructor <;> simp only [eqSurplus, surplus, shareA, shareB] <;> ring

/-- BRIDGE (stylised Hart and Moore 1990). With `θ ∈ (0, 1]` and `a, b ≥ 0`, ownership by `A` gives
strictly more total surplus than ownership by `B` iff `a > b`: the asset should go to the person
whose investment matters more. -/
theorem owner_choice {θ a b : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    eqSurplus θ a b .B < eqSurplus θ a b .A ↔ b < a := by
  have hc : 0 < θ * (2 - θ) / 8 := by
    have : 0 < 2 - θ := by linarith
    positivity
  have hg := ownership_gap θ a b
  constructor
  · intro h
    have : 0 < (a ^ 2 - b ^ 2) * (θ * (2 - θ) / 8) := by
      have : (a ^ 2 - b ^ 2) * θ * (2 - θ) / 8 = (a ^ 2 - b ^ 2) * (θ * (2 - θ) / 8) := by ring
      linarith
    have h2 : 0 < a ^ 2 - b ^ 2 := pos_of_mul_pos_left this hc.le
    nlinarith
  · intro h
    have h2 : 0 < a ^ 2 - b ^ 2 := by nlinarith
    have : 0 < (a ^ 2 - b ^ 2) * (θ * (2 - θ) / 8) := mul_pos h2 hc
    have e : (a ^ 2 - b ^ 2) * θ * (2 - θ) / 8 = (a ^ 2 - b ^ 2) * (θ * (2 - θ) / 8) := by ring
    linarith

end FortyTwo.Economics.PropertyRights
