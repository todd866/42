/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic

/-!
# A reputation for retaliation as protection where formal enforcement is weak (stylised)

R. E. Nisbett and D. Cohen (1996), *Culture of Honor: The Psychology of Violence in the South*,
Boulder, CO: Westview Press (reissued by Routledge, doi 10.4324/9780429501142). Only the incentive structure is modelled. A related decision model
(honour versus deference to the rule-tier, thresholds in enforcement reliability and
legitimacy) is `Anthro/PoliticalEconomy/HonourCulture.lean`; this module models the deterrence
of theft instead.

A herder's wealth is easily stolen. A would-be thief (a person) weighs a gain `G` against the
loss `L > 0` he suffers if caught: officials catch him with probability `p`, and he believes the
herder retaliates with probability `q` on top of that. He is deterred iff `(p + q)·L ≥ G`.

Thieves differ: their gains are spread uniformly on `[0, Ḡ]` (`Ḡ > 0`). The fraction deterred is
`min 1 ((p + q)·L/Ḡ)`. A herder who keeps a reputation for retaliation (cost `r` per period)
keeps theft losses `H` from the thieves it deters beyond formal protection.

## Results

* `deterred_iff`: a thief with gain `G` is deterred iff `G ≤ (p + q)·L` (Becker's condition with
  the believed retaliation added; DEFINITION).
* `repValue`: value of the reputation, `H·(min 1 ((p+q)L/Ḡ) - min 1 (pL/Ḡ)) - r`.
* `repValue_antitone`: the value of the reputation weakly falls as formal protection `p` rises
  (`q ≥ 0`, `H ≥ 0`).
* `repValue_of_strong_formal`: once `p·L ≥ Ḡ` formal protection deters everyone and the
  reputation is pure cost (`-r`).
* `honour_pays_iff`: for a reputation strong enough to deter every thief by itself (`q·L ≥ Ḡ`),
  `0 < r < H`, `p ≥ 0`: the reputation pays iff `p < p* = (Ḡ/L)·(1 - r/H)`.

Readings about particular regions or herding peoples are THESIS.
-/

namespace Unification.Anthro.Honour.Deterrence

noncomputable section

/-- A thief with gain `G` is deterred. -/
def Deterred (p q L G : ℝ) : Prop := G ≤ (p + q) * L

theorem deterred_iff (p q L G : ℝ) : Deterred p q L G ↔ G ≤ (p + q) * L := Iff.rfl

/-- Value of a reputation for retaliation. -/
def repValue (p q L Gbar H r : ℝ) : ℝ :=
  H * (min 1 ((p + q) * L / Gbar) - min 1 (p * L / Gbar)) - r

/-- `min 1 (x + b) - min 1 x` is antitone in `x` for `b ≥ 0`. -/
theorem min_gap_antitone {b x y : ℝ} (hb : 0 ≤ b) (hxy : x ≤ y) :
    min 1 (y + b) - min 1 y ≤ min 1 (x + b) - min 1 x := by
  simp only [min_def]
  split_ifs <;> linarith

/-- **The value of the reputation falls as formal protection rises.** -/
theorem repValue_antitone {q L Gbar H r : ℝ} (hq : 0 ≤ q) (hL : 0 < L) (hG : 0 < Gbar)
    (hH : 0 ≤ H) {p p' : ℝ} (hpp : p ≤ p') :
    repValue p' q L Gbar H r ≤ repValue p q L Gbar H r := by
  unfold repValue
  have hb : 0 ≤ q * L / Gbar := div_nonneg (mul_nonneg hq hL.le) hG.le
  have hx : p * L / Gbar ≤ p' * L / Gbar :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpp hL.le) hG.le
  have e : ∀ s, (s + q) * L / Gbar = s * L / Gbar + q * L / Gbar := fun s => by ring
  rw [e p, e p']
  have := min_gap_antitone hb hx
  nlinarith

/-- **Strong formal protection makes the reputation pure cost.** -/
theorem repValue_of_strong_formal {p q L Gbar H r : ℝ} (hq : 0 ≤ q) (hL : 0 < L) (hG : 0 < Gbar)
    (hp : Gbar ≤ p * L) : repValue p q L Gbar H r = -r := by
  unfold repValue
  have h1 : 1 ≤ p * L / Gbar := by rw [le_div_iff₀ hG]; linarith
  have h2 : 1 ≤ (p + q) * L / Gbar := by
    rw [le_div_iff₀ hG]; nlinarith [mul_nonneg hq hL.le]
  rw [min_eq_left h1, min_eq_left h2]; ring

/-- The threshold of formal protection above which honour stops paying. -/
def pStar (L Gbar H r : ℝ) : ℝ := Gbar / L * (1 - r / H)

/-- **Exact threshold.** For a reputation that alone deters every thief (`q·L ≥ Ḡ`), with
`0 < r < H` and `p ≥ 0`: the reputation pays iff `p < p*`. -/
theorem honour_pays_iff {p q L Gbar H r : ℝ} (hp : 0 ≤ p) (hL : 0 < L) (hG : 0 < Gbar)
    (hqs : Gbar ≤ q * L) (hr : 0 < r) (hrH : r < H) :
    0 < repValue p q L Gbar H r ↔ p < pStar L Gbar H r := by
  have hH : 0 < H := hr.trans hrH
  have h2 : 1 ≤ (p + q) * L / Gbar := by
    rw [le_div_iff₀ hG]; nlinarith [mul_nonneg hp hL.le]
  unfold repValue pStar
  rw [min_eq_left h2]
  have hstar : Gbar / L * (1 - r / H) = (Gbar * (H - r)) / (L * H) := by field_simp
  rw [hstar, lt_div_iff₀ (mul_pos hL hH)]
  rcases le_total 1 (p * L / Gbar) with h | h
  · rw [min_eq_left h]
    rw [le_div_iff₀ hG] at h
    constructor
    · intro hv; nlinarith
    · intro hv; nlinarith
  · rw [min_eq_right h]
    have e : H * (1 - p * L / Gbar) - r = (Gbar * (H - r) - p * (L * H)) / Gbar := by
      field_simp; ring
    rw [e, div_pos_iff_of_pos_right hG]
    constructor <;> intro hv <;> linarith

/-- Witness: `L = 1`, `Ḡ = 1`, `H = 4`, `r = 1`, `q = 1`: `p* = 3/4`; at `p = 1/2` the
reputation pays, at `p = 0.9` it does not. -/
theorem witness :
    pStar 1 1 4 1 = 3 / 4 ∧ 0 < repValue (1/2) 1 1 1 4 1 ∧ repValue (9/10) 1 1 1 4 1 < 0 := by
  unfold pStar repValue; norm_num

end

end Unification.Anthro.Honour.Deterrence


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
