/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# Crackdowns and displacement

Two locations offer opportunities for an offence. A total enforcement effort `E ≥ 0` (officers'
time) is split, a share `e` at site 1 and `1 - e` at site 2. Offenders are persons who choose
where to offend, or not to offend at all.

Model (DEFINITION). With `n_i` offenders at site `i`, the return to the marginal offender there is
`a - c·n_i - d·E_i` (`c > 0`: opportunities are used up as more people offend there; `d > 0`:
enforcement lowers the return), with `E_1 = eE`, `E_2 = (1 - e)E`. Offenders are mobile and have
an outside option `u`. In an equilibrium with offending at both sites (NAMED PREMISE: interior)
the marginal return equals `u` at each site. Write `A = a - u`.

* `equilibrium_iff` (PROVED): the equilibrium is `n_i = (A - d·E_i)/c`.
* `gap` (PROVED): `n_1 - n_2 = dE(1 - 2e)/c`; offending is higher at the less enforced site
  (`more_at_less_enforced`).
* `share` (PROVED): site 1's share of offending is `(A - d·e·E)/(2A - d·E)`; it is strictly
  decreasing in `e` (`share_strictAnti`).
* `full_displacement` (PROVED): moving enforcement share `Δ` to site 1 at fixed `E` lowers
  offending there by `d·E·Δ/c` and raises it at site 2 by exactly as much.
* `total`, `total_falls_iff` (PROVED): total offending is `(2A - dE)/c`, independent of `e`; it
  falls iff total enforcement `E` rises.

Reading (THESIS): with mobile offenders and interior equilibria, a crackdown that only
reallocates officers moves offending without reducing it.
-/

namespace FortyTwo.Law.Enforcement.Displacement

/-- **DEFINITION. Interior equilibrium**: the marginal return equals the outside option at both
sites. -/
def Equilibrium (a u c d E e n₁ n₂ : ℝ) : Prop :=
  a - c * n₁ - d * (e * E) = u ∧ a - c * n₂ - d * ((1 - e) * E) = u

/-- **PROVED. The equilibrium.** With `c ≠ 0`, `n_1 = (A - d·e·E)/c` and
`n_2 = (A - d(1 - e)E)/c`. -/
theorem equilibrium_iff {a u c d E e n₁ n₂ : ℝ} (hc : c ≠ 0) :
    Equilibrium a u c d E e n₁ n₂ ↔
      n₁ = (a - u - d * (e * E)) / c ∧ n₂ = (a - u - d * ((1 - e) * E)) / c := by
  unfold Equilibrium
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> field_simp <;> linarith
  · rintro ⟨h1, h2⟩
    subst h1 h2
    constructor <;> field_simp <;> ring

/-- **PROVED. The gap between the sites** is `dE(1 - 2e)/c`. -/
theorem gap {a u c d E e n₁ n₂ : ℝ} (hc : c ≠ 0) (h : Equilibrium a u c d E e n₁ n₂) :
    n₁ - n₂ = d * E * (1 - 2 * e) / c := by
  obtain ⟨h1, h2⟩ := (equilibrium_iff hc).mp h
  rw [h1, h2]; field_simp; ring

/-- **PROVED. Offending is higher at the less enforced site.** With `c, d, E > 0`,
`n_1 > n_2` iff `e < 1/2`. -/
theorem more_at_less_enforced {a u c d E e n₁ n₂ : ℝ} (hc : 0 < c) (hd : 0 < d) (hE : 0 < E)
    (h : Equilibrium a u c d E e n₁ n₂) : n₂ < n₁ ↔ e < 1 / 2 := by
  have hg := gap hc.ne' h
  have hdE : 0 < d * E := mul_pos hd hE
  constructor
  · intro hlt
    have : 0 < d * E * (1 - 2 * e) / c := by linarith
    rw [div_pos_iff_of_pos_right hc] at this
    have := (pos_iff_pos_of_mul_pos this).mp hdE
    linarith
  · intro he
    have : 0 < d * E * (1 - 2 * e) / c := div_pos (mul_pos hdE (by linarith)) hc
    linarith

/-- **PROVED. Site 1's share of offending** is `(A - d·e·E)/(2A - dE)`. -/
theorem share {a u c d E e n₁ n₂ : ℝ} (hc : c ≠ 0) (h : Equilibrium a u c d E e n₁ n₂) :
    n₁ / (n₁ + n₂) = (a - u - d * e * E) / (2 * (a - u) - d * E) := by
  obtain ⟨h1, h2⟩ := (equilibrium_iff hc).mp h
  rw [h1, h2]
  have : (a - u - d * (e * E)) / c + (a - u - d * ((1 - e) * E)) / c =
      (2 * (a - u) - d * E) / c := by field_simp; ring
  rw [this, div_div_div_cancel_right₀ hc]
  ring_nf

/-- **PROVED. The share falls as site 1 is enforced more.** With `d, E > 0` and total offending
positive (`2A > dE`), `(A - d·e·E)/(2A - dE)` is strictly decreasing in `e`. -/
theorem share_strictAnti {a u d E : ℝ} (hd : 0 < d) (hE : 0 < E) (htot : 0 < 2 * (a - u) - d * E)
    {e e' : ℝ} (hee : e < e') :
    (a - u - d * e' * E) / (2 * (a - u) - d * E) < (a - u - d * e * E) / (2 * (a - u) - d * E) := by
  apply div_lt_div_of_pos_right _ htot
  nlinarith [mul_pos hd hE]

/-- **PROVED. Full displacement.** Shifting share `Δ` of enforcement to site 1 at fixed `E` lowers
site 1's offending by `dEΔ/c` and raises site 2's by the same amount. -/
theorem full_displacement {a u c d E e Δ n₁ n₂ m₁ m₂ : ℝ} (hc : c ≠ 0)
    (h : Equilibrium a u c d E e n₁ n₂) (h' : Equilibrium a u c d E (e + Δ) m₁ m₂) :
    m₁ = n₁ - d * E * Δ / c ∧ m₂ = n₂ + d * E * Δ / c := by
  obtain ⟨h1, h2⟩ := (equilibrium_iff hc).mp h
  obtain ⟨h1', h2'⟩ := (equilibrium_iff hc).mp h'
  rw [h1, h2, h1', h2']
  constructor <;> field_simp <;> ring

/-- **PROVED. Total offending** is `(2A - dE)/c`, whatever the split `e`. -/
theorem total {a u c d E e n₁ n₂ : ℝ} (hc : c ≠ 0) (h : Equilibrium a u c d E e n₁ n₂) :
    n₁ + n₂ = (2 * (a - u) - d * E) / c := by
  obtain ⟨h1, h2⟩ := (equilibrium_iff hc).mp h
  rw [h1, h2]; field_simp; ring

/-- **PROVED. Total offending falls iff total enforcement rises.** Compare equilibria at total
enforcement `E` (any split `e`) and `E'` (any split `e'`): with `c, d > 0`, total offending is
lower at `E'` iff `E < E'`. -/
theorem total_falls_iff {a u c d E E' e e' n₁ n₂ m₁ m₂ : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : Equilibrium a u c d E e n₁ n₂) (h' : Equilibrium a u c d E' e' m₁ m₂) :
    m₁ + m₂ < n₁ + n₂ ↔ E < E' := by
  rw [total hc.ne' h, total hc.ne' h', div_lt_div_iff_of_pos_right hc]
  constructor <;> intro h <;> nlinarith

end FortyTwo.Law.Enforcement.Displacement
