/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Ethics.SemanticalEmbedding

/-!
# Gödel's Ontological Argument (Scott's Variant) in Higher-Order Modal Logic S5

Clean-room Lean 4 formalisation of Dana Scott's variant of Kurt Gödel's
ontological argument in constant-domain higher-order modal logic `S5`, together
with Jordan Howard Sobel's modal collapse theorem, from the published
mathematical literature:

* C. Benzmüller and B. Woltzenlogel Paleo (2014), *Automating Gödel's
  Ontological Proof of God's Existence with Higher-order Automated Theorem
  Provers*, ECAI 2014, Frontiers in Artificial Intelligence and Applications
  **263**, 93–98, doi `10.3233/978-1-61499-419-0-93`.
* C. Benzmüller, L. Weber, and B. Woltzenlogel Paleo (2017),
  *Computer-Assisted Analysis of the Anderson–Hájek Ontological Controversy*,
  Logica Universalis **11**, 139–151, doi `10.1007/s11787-017-0160-9`.
* J. H. Sobel (1987), *Gödel's Ontological Proof*, in *On Being and Saying:
  Essays for Richard Cartwright* (MIT Press, pp. 241–261), containing Scott's
  (1972) variant and the modal collapse derivation.

All ontological axioms (`A1`–`A5`) and the `S5` frame condition (`Equivalence R`)
are packaged as fields of `ScottGodelModel`, introducing zero global axioms.

## Main results

1. **`T1` (`pos_possibly_exemplified`)**: Every positive property is possibly
   exemplified.
2. **`C` (`godlike_possibly_exists`)**: Possibly, a God-like being exists.
3. **`T2` (`godlike_is_essence`)**: Being God-like is an essence of any
   God-like being.
4. **`T3` (`godlike_necessarily_exists`)**: Necessarily, a God-like being
   exists (and hence `godlike_exists`: exists at every world).
5. **Monotheism (`godlike_unique`)**: At any world, any two God-like beings
   are identical.
6. **Sobel's Modal Collapse (`modal_collapse`, `modal_collapse_box_iff`,
   `modal_collapse_dia_iff`)**: For every world-proposition `Φ`,
   `Φ ↔ □Φ` and `Φ ↔ ◇Φ` hold globally across every accessible world — truth,
   necessity, and possibility collapse.
7. **Consistency (`scottGodelModel_consistent`)**: Explicit 1-world,
   1-individual model witnessing consistency of Scott's axioms.
-/

namespace Unification.Ethics.GodelOntological

open Unification.Ethics.SemanticalEmbedding

/-- A world-indexed first-order property over individuals `E` and worlds `W`. -/
abbrev PropS5 (W E : Type*) := E → W → Prop

/-- A higher-order modal logic `S5` model of Scott's variant of Gödel's
ontological argument (`A1`–`A5`). -/
structure ScottGodelModel (W E : Type*) where
  /-- S5 accessibility relation on possible worlds. -/
  R : W → W → Prop
  /-- S5 frame condition: `R` is an equivalence relation. -/
  equivR : Equivalence R
  /-- Higher-order predicate of "positive" properties. -/
  Pos : PropS5 W E → W → Prop
  /-- **A1**: A property is positive iff its negation is not positive. -/
  ax1_pos_not_iff : ∀ (φ : PropS5 W E) (w : W),
    Pos (fun x v => ¬ φ x v) w ↔ ¬ Pos φ w
  /-- **A2**: Any property necessarily entailed by a positive property is positive. -/
  ax2_pos_entails : ∀ (φ ψ : PropS5 W E) (w : W),
    Pos φ w → (∀ v, R w v → ∀ x, φ x v → ψ x v) → Pos ψ w
  /-- **A3**: Being God-like (possessing every positive property) is positive. -/
  ax3_pos_godlike : ∀ w : W,
    Pos (fun x v => ∀ φ : PropS5 W E, Pos φ v → φ x v) w
  /-- **A4**: Positive properties are necessarily positive. -/
  ax4_pos_box : ∀ (φ : PropS5 W E) (w : W),
    Pos φ w → ∀ v, R w v → Pos φ v
  /-- **A5**: Necessary existence is a positive property. -/
  ax5_pos_necExist : ∀ w : W,
    Pos (fun x v => ∀ φ : PropS5 W E,
      (φ x v ∧ ∀ ψ : PropS5 W E, ψ x v → ∀ u, R v u → ∀ y, φ y u → ψ y u) →
      ∀ u, R v u → ∃ y, φ y u) w

namespace ScottGodelModel

variable {W E : Type*} (M : ScottGodelModel W E)

/-- **D1 (`Godlike`)**: `x` is God-like at world `w` iff `x` has every positive
property at `w`. -/
def Godlike : PropS5 W E :=
  fun x w => ∀ φ : PropS5 W E, M.Pos φ w → φ x w

/-- **D2 (`Essence`, Scott's variant)**: `φ` is an essence of `x` at `w` iff
`φ x w` holds and `φ` necessarily entails every property `ψ` that `x` has at `w`. -/
def Essence (φ : PropS5 W E) (x : E) (w : W) : Prop :=
  φ x w ∧ ∀ ψ : PropS5 W E, ψ x w → ∀ v, M.R w v → ∀ y, φ y v → ψ y v

/-- **D3 (`NecExist`)**: `x` has necessary existence at `w` iff every essence
of `x` at `w` is necessarily exemplified. -/
def NecExist : PropS5 W E :=
  fun x w => ∀ φ : PropS5 W E, M.Essence φ x w → ∀ v, M.R w v → ∃ y, φ y v

/-- **Theorem T1**: Every positive property is possibly exemplified
(`Pos φ → ◇(∃ x, φ x)`). -/
theorem pos_possibly_exemplified (φ : PropS5 W E) (w : W) (hPos : M.Pos φ w) :
    kDia M.R (fun v => ∃ x, φ x v) w := by
  exact Classical.byContradiction fun hNoDia => by
    have hEntailsNot : ∀ v, M.R w v → ∀ x, φ x v → ¬ φ x v := by
      intro v hRwv x hφ
      exact False.elim (hNoDia ⟨v, hRwv, x, hφ⟩)
    have hPosNot : M.Pos (fun x v => ¬ φ x v) w :=
      M.ax2_pos_entails φ (fun x v => ¬ φ x v) w hPos hEntailsNot
    exact (M.ax1_pos_not_iff φ w).mp hPosNot hPos

/-- **Corollary C**: Possibly, a God-like being exists (`◇(∃ x, Godlike x)`). -/
theorem godlike_possibly_exists (w : W) :
    kDia M.R (fun v => ∃ x, M.Godlike x v) w :=
  M.pos_possibly_exemplified M.Godlike w (M.ax3_pos_godlike w)

/-- **Theorem T2**: Being God-like is an essence of any God-like being. -/
theorem godlike_is_essence (x : E) (w : W) (hG : M.Godlike x w) :
    M.Essence M.Godlike x w := by
  refine ⟨hG, fun ψ hψ v hRwv y hGy => ?_⟩
  have hPosψ : M.Pos ψ w := Classical.byContradiction fun hNotPos => by
    have hPosNot : M.Pos (fun z u => ¬ ψ z u) w := (M.ax1_pos_not_iff ψ w).mpr hNotPos
    exact hG (fun z u => ¬ ψ z u) hPosNot hψ
  exact hGy ψ (M.ax4_pos_box ψ w hPosψ v hRwv)

/-- Helper: if a God-like being exists at `u`, then a God-like being exists at
every world accessible from `u`. -/
theorem godlike_here_imp_box (u : W) (hEx : ∃ x, M.Godlike x u) :
    kBox M.R (fun v => ∃ y, M.Godlike y v) u := by
  obtain ⟨x, hGx⟩ := hEx
  have hNE : M.NecExist x u := hGx M.NecExist (M.ax5_pos_necExist u)
  exact hNE M.Godlike (M.godlike_is_essence x u hGx)

/-- **Theorem T3**: Necessarily, a God-like being exists (`□(∃ x, Godlike x)`). -/
theorem godlike_necessarily_exists :
    wValid (kBox M.R (fun v => ∃ y, M.Godlike y v)) := by
  intro w v hRwv
  obtain ⟨u, hRwu, hExU⟩ := M.godlike_possibly_exists w
  have hRuv : M.R u v := M.equivR.trans (M.equivR.symm hRwu) hRwv
  exact M.godlike_here_imp_box u hExU v hRuv

/-- Direct consequence of `T3` and `S5` reflexivity: a God-like being exists
at every world. -/
theorem godlike_exists (w : W) : ∃ x, M.Godlike x w :=
  M.godlike_necessarily_exists w w (M.equivR.refl w)

/-- **Monotheism (uniqueness)**: at any world `w`, any two God-like beings are
identical. -/
theorem godlike_unique (w : W) {x y : E} (hx : M.Godlike x w) (hy : M.Godlike y w) :
    y = x := by
  have hEss := M.godlike_is_essence x w hx
  exact hEss.2 (fun z _ => z = x) rfl w (M.equivR.refl w) y hy

/-- **Sobel's Modal Collapse Theorem (1987)**:
In Scott's `S5` axiomatisation of Gödel's ontological argument, every true
proposition is necessarily true (`Φ → □Φ`). -/
theorem modal_collapse (Φ : WProp W) :
    wValid (wImp Φ (kBox M.R Φ)) := by
  intro w hΦw v hRwv
  obtain ⟨g, hGg⟩ := M.godlike_exists w
  have hEss := M.godlike_is_essence g w hGg
  obtain ⟨y, hGy⟩ := M.godlike_necessarily_exists w v hRwv
  exact hEss.2 (fun _ u => Φ u) hΦw v hRwv y hGy

/-- Modal collapse equivalence for necessity: `□Φ ↔ Φ` holds at every world. -/
theorem modal_collapse_box_iff (Φ : WProp W) :
    wValid (wIff (kBox M.R Φ) Φ) := by
  intro w
  exact ⟨fun hBox => hBox w (M.equivR.refl w), M.modal_collapse Φ w⟩

/-- Modal collapse equivalence for possibility: `◇Φ ↔ Φ` holds at every world. -/
theorem modal_collapse_dia_iff (Φ : WProp W) :
    wValid (wIff (kDia M.R Φ) Φ) := by
  intro w
  constructor
  · rintro ⟨v, hRwv, hΦv⟩
    exact M.modal_collapse Φ v hΦv w (M.equivR.symm hRwv)
  · intro hΦw
    exact ⟨w, M.equivR.refl w, hΦw⟩

end ScottGodelModel

section ConsistencyModel

/-- Explicit 1-world, 1-individual model witnessing consistency of Scott's
`S5` ontological axioms. -/
def trivialScottGodelModel : ScottGodelModel Unit Unit where
  R _ _ := True
  equivR := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  Pos φ _ := φ () ()
  ax1_pos_not_iff _ _ := Iff.rfl
  ax2_pos_entails _ _ _ hφ hEnt := hEnt () trivial () hφ
  ax3_pos_godlike _ := fun _ hφ => hφ
  ax4_pos_box _ _ hφ _ _ := hφ
  ax5_pos_necExist _ := fun _ hEss _ _ => ⟨(), hEss.1⟩

/-- Scott's ontological axioms (`A1`–`A5`) over `S5` are consistent. -/
theorem scottGodelModel_consistent : Nonempty (ScottGodelModel Unit Unit) :=
  ⟨trivialScottGodelModel⟩

end ConsistencyModel

end Unification.Ethics.GodelOntological
