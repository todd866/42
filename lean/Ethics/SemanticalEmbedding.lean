/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Data.Set.Basic

/-!
# Shallow Semantical Embedding of Modal and Standard Deontic Logic (KD)

Clean-room Lean 4 formalisation of the shallow semantical embedding (SSE)
methodology for modal and deontic logic over a type of possible worlds `W`,
following the published mathematical definitions of:

* C. Benzmüller and L. C. Paulson (2013), *Quantified Multimodal Logics in
  Simple Type Theory*, Logica Universalis **7**, 7–20,
  doi `10.1007/s11787-012-0052-y`.
* C. Benzmüller, X. Parent, and L. van der Torre (2020), *Designing normative
  theories for ethical and legal reasoning: LogiKEy framework, methodology,
  and tool support*, Artificial Intelligence **287**, 103348,
  doi `10.1016/j.artint.2020.103348`.
* G. H. von Wright (1951), *Deontic Logic*, Mind **60**(237), 1–15,
  doi `10.1093/mind/lx.237.1`.
* A. Ross (1944), *Imperatives and Logic*, Philosophy of Science **11**(1),
  30–46, doi `10.1086/286823`.
* R. M. Chisholm (1963), *Contrary-to-Duty Imperatives and Deontic Logic*,
  Analysis **24**(2), 33–36, doi `10.1093/analys/24.2.33`.

## Main results

1. **Kripke modal SSE (`WProp`, `kBox`, `kDia`)**: World-lifted propositional
   connectives, quantifiers, modal box/diamond, and frame-correspondence
   theorems (`axD_of_serial`, `serial_of_axD`, `axT_of_refl`, `ax4_of_trans`,
   `axB_of_symm`, `ax5_of_equiv`).
2. **Standard Deontic Logic `KD` (`SDLFrame`)**: Serial Kripke frames defining
   obligation `O`, permission `P`, and prohibition `F`, with `sdl_D`, `sdl_K`,
   `sdl_RM`, `sdl_AND`, and `sdl_not_O_bot`.
3. **Classic deontic paradoxes in SDL**:
   * **Ross's paradox (`ross_paradox`)**: `O(mail) → O(mail ∨ burn)` is valid in
     every SDL frame.
   * **Chisholm's contrary-to-duty paradox**:
     - `chisholm_sdl_inconsistent`: The standard formalisation of the four
       Chisholm sentences is inconsistent in every SDL frame.
     - `chisholm_sdl_alt_nonindependent`: Moving the deontic operator outward
       on sentence (3) makes it redundant (entailed by sentence (1) alone).
-/

namespace Unification.Ethics.SemanticalEmbedding

/-- A world-lifted proposition (truth-set of possible worlds) over `W`. -/
abbrev WProp (W : Type*) := W → Prop

/-- Truth at all possible worlds (global modal validity). -/
def wValid {W : Type*} (φ : WProp W) : Prop := ∀ w : W, φ w

/-- Lifted truth. -/
def wTop {W : Type*} : WProp W := fun _ => True

/-- Lifted falsity. -/
def wBot {W : Type*} : WProp W := fun _ => False

/-- Lifted negation. -/
def wNot {W : Type*} (φ : WProp W) : WProp W := fun w => ¬ φ w

/-- Lifted conjunction. -/
def wAnd {W : Type*} (φ ψ : WProp W) : WProp W := fun w => φ w ∧ ψ w

/-- Lifted disjunction. -/
def wOr {W : Type*} (φ ψ : WProp W) : WProp W := fun w => φ w ∨ ψ w

/-- Lifted material implication. -/
def wImp {W : Type*} (φ ψ : WProp W) : WProp W := fun w => φ w → ψ w

/-- Lifted biconditional. -/
def wIff {W : Type*} (φ ψ : WProp W) : WProp W := fun w => φ w ↔ ψ w

/-- Lifted universal quantification over a constant domain `α`. -/
def wForall {W α : Type*} (Φ : α → WProp W) : WProp W := fun w => ∀ x : α, Φ x w

/-- Lifted existential quantification over a constant domain `α`. -/
def wExists {W α : Type*} (Φ : α → WProp W) : WProp W := fun w => ∃ x : α, Φ x w

/-- Kripke necessity (`□`) for an accessibility relation `R : W → W → Prop`. -/
def kBox {W : Type*} (R : W → W → Prop) (φ : WProp W) : WProp W :=
  fun w => ∀ v, R w v → φ v

/-- Kripke possibility (`◇`) for an accessibility relation `R : W → W → Prop`. -/
def kDia {W : Type*} (R : W → W → Prop) (φ : WProp W) : WProp W :=
  fun w => ∃ v, R w v ∧ φ v

/-- S5 universal necessity (`□_S5`) over all worlds in `W`. -/
def boxS5 {W : Type*} (φ : WProp W) : WProp W := fun _ => ∀ v, φ v

/-- S5 universal possibility (`◇_S5`) over all worlds in `W`. -/
def diaS5 {W : Type*} (φ : WProp W) : WProp W := fun _ => ∃ v, φ v

/-- Seriality of an accessibility relation: every world has a successor. -/
def Serial {W : Type*} (R : W → W → Prop) : Prop := ∀ w, ∃ v, R w v

section KripkeModalLaws

variable {W : Type*} {R : W → W → Prop}

/-- Modal distribution schema `K`: `□(φ → ψ) → (□φ → □ψ)`. -/
theorem k_dist (φ ψ : WProp W) :
    wValid (wImp (kBox R (wImp φ ψ)) (wImp (kBox R φ) (kBox R ψ))) := by
  intro _ hImp hφ v hRv
  exact hImp v hRv (hφ v hRv)

/-- Modal necessitation rule `Nec`: valid propositions are necessary. -/
theorem k_nec {φ : WProp W} (h : wValid φ) : wValid (kBox R φ) :=
  fun _ v _ => h v

/-- Modal monotonicity `RM`: entailment lifts under `□`. -/
theorem k_mono {φ ψ : WProp W} (h : wValid (wImp φ ψ)) :
    wValid (wImp (kBox R φ) (kBox R ψ)) :=
  fun _ hφ v hRv => h v (hφ v hRv)

/-- Conjunction distribution under `□`: `□(φ ∧ ψ) ↔ □φ ∧ □ψ`. -/
theorem k_and_iff (φ ψ : WProp W) :
    wValid (wIff (kBox R (wAnd φ ψ)) (wAnd (kBox R φ) (kBox R ψ))) := by
  intro _
  constructor
  · intro h
    exact ⟨fun v hRv => (h v hRv).1, fun v hRv => (h v hRv).2⟩
  · rintro ⟨hφ, hψ⟩ v hRv
    exact ⟨hφ v hRv, hψ v hRv⟩

/-- Classical duality: `◇φ ↔ ¬□¬φ`. -/
theorem k_dia_iff_not_box_not (φ : WProp W) :
    wValid (wIff (kDia R φ) (wNot (kBox R (wNot φ)))) := by
  intro w
  constructor
  · rintro ⟨v, hRv, hφ⟩ hBox
    exact hBox v hRv hφ
  · intro hNotBox
    exact Classical.byContradiction fun hNoDia =>
      hNotBox fun v hRv hφ => hNoDia ⟨v, hRv, hφ⟩

/-- Classical duality: `□φ ↔ ¬◇¬φ`. -/
theorem k_box_iff_not_dia_not (φ : WProp W) :
    wValid (wIff (kBox R φ) (wNot (kDia R (wNot φ)))) := by
  intro w
  constructor
  · rintro hBox ⟨v, hRv, hNotφ⟩
    exact hNotφ (hBox v hRv)
  · intro hNotDia v hRv
    exact Classical.byContradiction fun hNotφ =>
      hNotDia ⟨v, hRv, hNotφ⟩

/-- Frame correspondence for schema `D`: seriality implies `□φ → ◇φ`. -/
theorem axD_of_serial (hSer : Serial R) (φ : WProp W) :
    wValid (wImp (kBox R φ) (kDia R φ)) := by
  intro w hBox
  obtain ⟨v, hRv⟩ := hSer w
  exact ⟨v, hRv, hBox v hRv⟩

/-- Converse correspondence for schema `D`: validity of `□⊤ → ◇⊤` implies seriality. -/
theorem serial_of_axD (hD : wValid (wImp (kBox R wTop) (kDia R wTop))) : Serial R := by
  intro w
  obtain ⟨v, hRv, _⟩ := hD w (fun _ _ => trivial)
  exact ⟨v, hRv⟩

/-- Frame correspondence for schema `T`: reflexivity implies `□φ → φ`. -/
theorem axT_of_refl (hRefl : ∀ w, R w w) (φ : WProp W) :
    wValid (wImp (kBox R φ) φ) :=
  fun w hBox => hBox w (hRefl w)

/-- Frame correspondence for schema `4`: transitivity implies `□φ → □□φ`. -/
theorem ax4_of_trans (hTrans : ∀ u v w, R u v → R v w → R u w) (φ : WProp W) :
    wValid (wImp (kBox R φ) (kBox R (kBox R φ))) :=
  fun _ hBox _ hRv _ hRu => hBox _ (hTrans _ _ _ hRv hRu)

/-- Frame correspondence for schema `B`: symmetry implies `φ → □◇φ`. -/
theorem axB_of_symm (hSymm : ∀ u v, R u v → R v u) (φ : WProp W) :
    wValid (wImp φ (kBox R (kDia R φ))) :=
  fun w hφ _ hRv => ⟨w, hSymm _ _ hRv, hφ⟩

/-- Frame correspondence for schema `5`: an equivalence relation validates `◇φ → □◇φ`. -/
theorem ax5_of_equiv (hEq : Equivalence R) (φ : WProp W) :
    wValid (wImp (kDia R φ) (kBox R (kDia R φ))) := by
  rintro w ⟨u, hRwu, hφu⟩ v hRwv
  exact ⟨u, hEq.trans (hEq.symm hRwv) hRwu, hφu⟩

end KripkeModalLaws

section StandardDeonticLogic

/-- A Kripke frame for Standard Deontic Logic (`SDL` = modal logic `KD`):
a world accessibility relation `R` (identifying deontically ideal alternatives)
that is serial. -/
structure SDLFrame (W : Type*) where
  R : W → W → Prop
  serial : Serial R

namespace SDLFrame

variable {W : Type*} (F : SDLFrame W)

/-- SDL obligation `O φ`: `φ` holds in all deontically ideal alternatives. -/
def O (φ : WProp W) : WProp W := kBox F.R φ

/-- SDL permission `P φ`: `φ` holds in at least one deontically ideal alternative. -/
def P (φ : WProp W) : WProp W := kDia F.R φ

/-- SDL prohibition `F φ`: `¬φ` holds in all deontically ideal alternatives. -/
def Forbid (φ : WProp W) : WProp W := kBox F.R (wNot φ)

/-- Schema `D` in SDL: obligation implies permission (`O φ → P φ`). -/
theorem sdl_D (φ : WProp W) : wValid (wImp (F.O φ) (F.P φ)) :=
  axD_of_serial F.serial φ

/-- Conflict freedom in SDL: `¬(O φ ∧ O ¬φ)`. -/
theorem sdl_no_conflict (φ : WProp W) :
    wValid (wNot (wAnd (F.O φ) (F.O (wNot φ)))) := by
  rintro w ⟨hOφ, hOnotφ⟩
  obtain ⟨v, hRv, hφ⟩ := F.sdl_D φ w hOφ
  exact hOnotφ v hRv hφ

/-- Distribution `K` in SDL: `O(φ → ψ) → O φ → O ψ`. -/
theorem sdl_K (φ ψ : WProp W) :
    wValid (wImp (F.O (wImp φ ψ)) (wImp (F.O φ) (F.O ψ))) :=
  k_dist φ ψ

/-- Monotonicity / inheritance `RM` in SDL. -/
theorem sdl_RM {φ ψ : WProp W} (h : wValid (wImp φ ψ)) :
    wValid (wImp (F.O φ) (F.O ψ)) :=
  k_mono h

/-- Aggregation `AND` in SDL: `O φ ∧ O ψ ↔ O(φ ∧ ψ)`. -/
theorem sdl_AND (φ ψ : WProp W) :
    wValid (wIff (F.O (wAnd φ ψ)) (wAnd (F.O φ) (F.O ψ))) :=
  k_and_iff φ ψ

/-- Necessitation in SDL: every tautology is obligatory. -/
theorem sdl_nec {φ : WProp W} (h : wValid φ) : wValid (F.O φ) :=
  k_nec h

/-- Contradictions are never obligatory in SDL: `¬ O ⊥`. -/
theorem sdl_not_O_bot : wValid (wNot (F.O wBot)) := by
  intro w hBot
  obtain ⟨v, hRv⟩ := F.serial w
  exact hBot v hRv

/-- **Ross's paradox** (Ross 1941/1944) as an SDL theorem:
if you ought to mail the letter (`O mail`), SDL forces that you ought to
mail-or-burn the letter (`O (mail ∨ burn)`), for any proposition `burn`. -/
theorem ross_paradox (mail burn : WProp W) :
    wValid (wImp (F.O mail) (F.O (wOr mail burn))) :=
  F.sdl_RM (fun _ h => Or.inl h)

/-- **Chisholm's contrary-to-duty paradox (inconsistency horn)** (Chisholm 1963):
In any SDL frame `F`, the four Chisholm sentences at a world `w`:
1. `O a` (ought to go to the assistance of the neighbours),
2. `O (a → t)` (ought that if going, then tell them),
3. `¬a → O (¬t)` (if not going, ought not to tell them),
4. `¬a` (actually does not go)
are jointly inconsistent. -/
theorem chisholm_sdl_inconsistent (a t : WProp W) (w : W)
    (h1 : F.O a w)
    (h2 : F.O (wImp a t) w)
    (h3 : wImp (wNot a) (F.O (wNot t)) w)
    (h4 : wNot a w) : False := by
  have hOt : F.O t w := F.sdl_K a t w h2 h1
  have hOnotT : F.O (wNot t) w := h3 h4
  exact F.sdl_no_conflict t w ⟨hOt, hOnotT⟩

/-- **Chisholm's contrary-to-duty paradox (non-independence horn)**:
If sentence (3) is instead formalised with wide-scope `O (¬a → ¬t)` to restore
consistency with `O a` and `¬a`, it ceases to be logically independent: `O a`
alone already entails `O (¬a → ¬t)` in every SDL frame. -/
theorem chisholm_sdl_alt_nonindependent (a t : WProp W) (w : W)
    (h1 : F.O a w) : F.O (wImp (wNot a) (wNot t)) w :=
  fun v hRv hNotA => absurd (h1 v hRv) hNotA

end SDLFrame

end StandardDeonticLogic

end Unification.Ethics.SemanticalEmbedding
