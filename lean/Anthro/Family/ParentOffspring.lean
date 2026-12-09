/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Unification.Spine.Concavity

/-!
# Parent–offspring conflict

Trivers (1974, *Parent–offspring conflict*, American Zoologist 14, 249–264 [verify]); the
marginal-value form follows Godfray (1995, *Evolutionary theory of parent–offspring conflict*,
Nature 376, 133–138 [verify]).

## Model (DEFINITION)

A parent gives investment `x > 0` to the current offspring. `B x` is the benefit to that
offspring's fitness and `C x` the cost to the fitness of the parent's future offspring (the
current offspring's siblings), both in offspring-fitness units. The parent is equally related
to all its offspring, so it values `x` by `B x - C x`. The current offspring is related to
itself by `1` and to each future sibling by `r` (`1/2` full siblings, `1/4` half siblings),
so it values `x` by `B x - r C x`. The parent's valuation is the case `r = 1`.

## Main results

* `first_order` (BRIDGE): at an interior maximum of `B - r C`, `B' = r C'`. For the parent
  (`r = 1`), `B' = C'`.
* `optimum_decreasing_in_relatedness` (PROVED): with `B` concave, `C` convex and `0 ≤ r < r'`,
  if `C' > 0` at the `r'` optimum, the `r` optimum is strictly larger. Corollaries:
  `offspring_prefers_more` (the offspring wants strictly more than the parent will give) and
  `half_sibs_want_more` (an offspring whose future siblings are half siblings wants strictly
  more than one whose future siblings are full siblings).
* `conflict_zone` (PROVED): given `x_parent ≤ x_offspring`, below the parent's optimum both
  valuations are non-decreasing; between the two optima the offspring's is non-decreasing and
  the parent's non-increasing; above the offspring's optimum both are non-increasing (weak
  monotonicity only).
* `quadratic_witness` (ILLUSTRATION): `B x = 2x - x²`, `C x = x`; the `r` optimum is
  `1 - r/2` (parent `1/2`, offspring with full siblings `3/4`).
-/

namespace Anthro.Family.ParentOffspring

open Set Filter Topology

noncomputable section

/-- DEFINITION. Inclusive valuation of investment `x` by an individual related by `r` to
the future offspring that bear the cost: `B x - r C x`. -/
def valuation (r : ℝ) (B C : ℝ → ℝ) (x : ℝ) : ℝ := B x - r * C x

/-- DEFINITION. `x₀ > 0` maximises `g` over positive investments. -/
def IsOptimum (g : ℝ → ℝ) (x₀ : ℝ) : Prop := 0 < x₀ ∧ ∀ x, 0 < x → g x ≤ g x₀

/-- Proof: the general lemma `Unification.Spine.Concavity.isLocalMax_of_isMaxOn_Ioi` in the upstream package `whole`. -/
lemma IsOptimum.isLocalMax {g : ℝ → ℝ} {x₀ : ℝ} (h : IsOptimum g x₀) : IsLocalMax g x₀ :=
  Unification.Spine.Concavity.isLocalMax_of_isMaxOn_Ioi h.1 h.2

/-- BRIDGE (Trivers 1974; Godfray 1995 [verify]). First-order condition `B' = r C'`.
Proof: the general lemma `Unification.Spine.Concavity.hasDerivAt_eq_zero_of_isMaxOn_Ioi` in the upstream package `whole`. -/
theorem first_order {r : ℝ} {B C : ℝ → ℝ} {x₀ b c : ℝ}
    (hopt : IsOptimum (valuation r B C) x₀) (hB : HasDerivAt B b x₀) (hC : HasDerivAt C c x₀) :
    b = r * c := by
  have hd : HasDerivAt (valuation r B C) (b - r * c) x₀ := hB.sub (hC.const_mul r)
  have := Unification.Spine.Concavity.hasDerivAt_eq_zero_of_isMaxOn_Ioi hopt.1 hopt.2 hd
  linarith

/-- Proof: the general lemma `Unification.Spine.Concavity.concaveOn_sub_smul_convexOn` in the upstream package `whole`. -/
lemma valuation_concave {r : ℝ} (hr : 0 ≤ r) {B C : ℝ → ℝ} (hB : ConcaveOn ℝ (Ioi 0) B)
    (hC : ConvexOn ℝ (Ioi 0) C) : ConcaveOn ℝ (Ioi 0) (valuation r B C) :=
  Unification.Spine.Concavity.concaveOn_sub_smul_convexOn hr hB hC

/-- A concave function on `(0, ∞)` with positive derivative at `a > 0` has every maximiser
strictly to the right of `a`.
Proof: the general lemma `Unification.Spine.Concavity.lt_of_concaveOn_hasDerivAt_pos` in the upstream package `whole`. -/
lemma lt_of_deriv_pos {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ioi 0) g) {a b d : ℝ} (ha : 0 < a)
    (hd : HasDerivAt g d a) (hdpos : 0 < d) (hb : IsOptimum g b) : a < b :=
  Unification.Spine.Concavity.lt_of_concaveOn_hasDerivAt_pos hg ha hd hdpos hb.1 hb.2

/-- PROVED. The optimum falls with relatedness to the future offspring. If `B` is concave,
`C` convex, `0 ≤ r < r'`, `x'` is the optimum for `r'` with `C'(x') > 0`, and `x` is the
optimum for `r`, then `x' < x`.
Proof: the general lemma `Unification.Spine.Concavity.argmax_strictAnti_of_concave_sub_convex` in the upstream package `whole`. -/
theorem optimum_decreasing_in_relatedness {B C : ℝ → ℝ} (hB : ConcaveOn ℝ (Ioi 0) B)
    (hC : ConvexOn ℝ (Ioi 0) C) {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r < r') {x x' b c : ℝ}
    (hx' : IsOptimum (valuation r' B C) x') (hx : IsOptimum (valuation r B C) x)
    (hBd : HasDerivAt B b x') (hCd : HasDerivAt C c x') (hc : 0 < c) : x' < x :=
  Unification.Spine.Concavity.argmax_strictAnti_of_concave_sub_convex
    hB hC hr hrr' hx'.1 hx'.2 hx.1 hx.2 hBd hCd hc

/-- BRIDGE (Trivers 1974). The offspring (relatedness `r < 1` to its future siblings) prefers strictly more
investment than the parent's optimum, provided the marginal cost to future offspring is
positive there. -/
theorem offspring_prefers_more {B C : ℝ → ℝ} (hB : ConcaveOn ℝ (Ioi 0) B)
    (hC : ConvexOn ℝ (Ioi 0) C) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {xp xo b c : ℝ}
    (hxp : IsOptimum (valuation 1 B C) xp) (hxo : IsOptimum (valuation r B C) xo)
    (hBd : HasDerivAt B b xp) (hCd : HasDerivAt C c xp) (hc : 0 < c) : xp < xo :=
  optimum_decreasing_in_relatedness hB hC hr0 hr1 hxp hxo hBd hCd hc

/-- PROVED. An offspring whose future siblings are half siblings (`r = 1/4`) wants strictly
more than one whose future siblings are full siblings (`r = 1/2`). -/
theorem half_sibs_want_more {B C : ℝ → ℝ} (hB : ConcaveOn ℝ (Ioi 0) B)
    (hC : ConvexOn ℝ (Ioi 0) C) {xfull xhalf b c : ℝ}
    (hfull : IsOptimum (valuation (1 / 2) B C) xfull)
    (hhalf : IsOptimum (valuation (1 / 4) B C) xhalf)
    (hBd : HasDerivAt B b xfull) (hCd : HasDerivAt C c xfull) (hc : 0 < c) : xfull < xhalf :=
  optimum_decreasing_in_relatedness hB hC (by norm_num) (by norm_num) hfull hhalf hBd hCd hc

/-- Proof: the general lemma `Unification.Spine.Concavity.monotoneOn_Ioc_of_concaveOn_isMaxOn` in the upstream package `whole`. -/
lemma monotoneOn_below {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ioi 0) g) {a : ℝ} (ha : IsOptimum g a) :
    MonotoneOn g (Ioc 0 a) :=
  Unification.Spine.Concavity.monotoneOn_Ioc_of_concaveOn_isMaxOn hg ha.1 ha.2

/-- Proof: the general lemma `Unification.Spine.Concavity.antitoneOn_Ici_of_concaveOn_isMaxOn` in the upstream package `whole`. -/
lemma antitoneOn_above {g : ℝ → ℝ} (hg : ConcaveOn ℝ (Ioi 0) g) {a : ℝ} (ha : IsOptimum g a) :
    AntitoneOn g (Ici a) :=
  Unification.Spine.Concavity.antitoneOn_Ici_of_concaveOn_isMaxOn hg ha.1 ha.2

/-- PROVED. The conflict zone, weak form. With `B` concave, `C` convex, `0 ≤ r`, parent optimum
`xp` and offspring optimum `xo ≥ xp`: on `(0, xp]` both valuations are non-decreasing (both
want more); on `[xp, xo]` the parent's is non-increasing and the offspring's non-decreasing
(conflict); on `[xo, ∞)` both are non-increasing (both want less). -/
theorem conflict_zone {B C : ℝ → ℝ} (hB : ConcaveOn ℝ (Ioi 0) B)
    (hC : ConvexOn ℝ (Ioi 0) C) {r : ℝ} (hr0 : 0 ≤ r) {xp xo : ℝ}
    (hxp : IsOptimum (valuation 1 B C) xp) (hxo : IsOptimum (valuation r B C) xo)
    (hle : xp ≤ xo) :
    (MonotoneOn (valuation 1 B C) (Ioc 0 xp) ∧ MonotoneOn (valuation r B C) (Ioc 0 xp)) ∧
    (AntitoneOn (valuation 1 B C) (Icc xp xo) ∧ MonotoneOn (valuation r B C) (Icc xp xo)) ∧
    (AntitoneOn (valuation 1 B C) (Ici xo) ∧ AntitoneOn (valuation r B C) (Ici xo)) := by
  have gp := valuation_concave zero_le_one hB hC
  have go := valuation_concave hr0 hB hC
  have mo := monotoneOn_below go hxo
  have ap := antitoneOn_above gp hxp
  refine ⟨⟨monotoneOn_below gp hxp, mo.mono fun x hx => ⟨hx.1, hx.2.trans hle⟩⟩,
    ⟨ap.mono fun x hx => hx.1, mo.mono fun x hx => ⟨lt_of_lt_of_le hxp.1 hx.1, hx.2⟩⟩,
    ⟨ap.mono fun x hx => le_trans hle hx, antitoneOn_above go hxo⟩⟩

/-- ILLUSTRATION. `B x = 2x - x²`, `C x = x`: for `0 ≤ r < 2` the optimum of `B - r C` over
positive investments is `1 - r/2`. Parent (`r = 1`): `1/2`; offspring with full siblings:
`3/4`; with half siblings: `7/8`. -/
theorem quadratic_witness {r : ℝ} (hr : r < 2) :
    IsOptimum (valuation r (fun x => 2 * x - x ^ 2) (fun x => x)) (1 - r / 2) := by
  refine ⟨by linarith, fun x _ => ?_⟩
  unfold valuation
  nlinarith [sq_nonneg (x - (1 - r / 2))]

end

end Anthro.Family.ParentOffspring
