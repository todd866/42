/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Ethics.SemanticalEmbedding

/-!
# Dyadic Deontic Logics: Åqvist's System E and Carmo–Jones DDL

Clean-room Lean 4 shallow semantical embedding of two dyadic deontic logics
designed to resolve contrary-to-duty (CTD) paradoxes:

1. **Åqvist's System E (preference-based dyadic deontic logic)**, following:
   * L. Åqvist (2002), *Deontic Logic*, in *Handbook of Philosophical Logic*
     (2nd ed., vol. 8), pp. 147–264, doi `10.1007/978-94-010-0387-2_3`.
   * C. Benzmüller, A. Farjami, and X. Parent (2018), *Åqvist's Dyadic Deontic
     Logic E in HOL*, EasyChair Preprints, doi `10.29007/t29j`; and
     *Dyadic Deontic Logic in HOL: Faithful Embedding and Meta-Theoretical
     Experiments* (2022), Logic, Argumentation & Reasoning, pp. 353–377,
     doi `10.1007/978-3-030-70084-3_14`.
2. **Carmo and Jones's Dyadic Deontic Logic (CJ-DDL)**, following:
   * J. Carmo and A. J. I. Jones (2002), *Deontic Logic and Contrary-to-Duties*,
     in *Handbook of Philosophical Logic* (2nd ed., vol. 8), pp. 265–343,
     doi `10.1007/978-94-010-0387-2_4`.
   * C. Benzmüller, X. Parent, and L. van der Torre (2020), *Designing normative
     theories for ethical and legal reasoning: LogiKEy framework, methodology,
     and tool support*, Artificial Intelligence **287**, 103348,
     doi `10.1016/j.artint.2020.103348`.

## Main results

* **Åqvist E**: `aqvistE_K`, `aqvistE_Id`, `aqvistE_And`, `aqvistE_Ext`,
  `aqvistE_D_of_limited`, countermodels for strengthening of the antecedent and
  unrestricted factual detachment, and an explicit 4-world total-preorder
  model (`chisholm_aqvistE_consistent`) proving that Chisholm's four CTD
  sentences are jointly consistent and non-trivial.
* **Carmo–Jones DDL**: semantic conditions 5(a)–5(d) with the Carmo–Jones
  conditional obligation operator `O⟨φ | σ⟩` plus actual (`O_a`) and ideal
  (`O_i`) obligations; `cj_ob_nonempty` (Kant's Law / ought implies can),
  `cj_boxP_imp_boxA`, `cj_O_ideal_imp_diaP`, `cj_O_actual_imp_diaA`,
  `cj_14a`, `cj_14p`, and an explicit 4-world model
  (`chisholm_cjddl_consistent`) in which all four Chisholm sentences hold, the
  ideal primary obligation `O_i a` holds, the actual contrary-to-duty
  obligation `O_a (¬t)` detaches, and neither `O_a t` nor `O_i (¬a)` holds.
-/

namespace Unification.Ethics.DyadicDeontic

open Unification.Ethics.SemanticalEmbedding

section AqvistSystemE

/-- A preference model for Åqvist's dyadic deontic logic `E`:
`pref u v` means world `u` is at least as good (betterness-ranked) as world `v`. -/
structure AqvistEModel (W : Type*) where
  pref : W → W → Prop

namespace AqvistEModel

variable {W : Type*} (M : AqvistEModel W)

/-- World `w` is an optimal (`best`) `A`-world: `A w` holds and `w` is at least
as good as every `A`-world. -/
def opt (A : WProp W) : WProp W :=
  fun w => A w ∧ ∀ v, A v → M.pref w v

/-- Dyadic conditional obligation `O(φ | ψ)` in Åqvist's System E:
`φ` holds in every optimal `ψ`-world. -/
def O (φ ψ : WProp W) : WProp W :=
  fun _ => ∀ w, M.opt ψ w → φ w

/-- Unconditional obligation `O(φ | ⊤)`. -/
def Ouncond (φ : WProp W) : WProp W := M.O φ wTop

/-- Limitedness (stopperedness / existence of optimal worlds for every
satisfiable condition), characteristic of stronger Åqvist systems (F/G). -/
def Limited : Prop :=
  ∀ ψ : WProp W, (∃ w, ψ w) → ∃ w, M.opt ψ w

/-- Conditional distribution `K`: `O(φ → χ | ψ) → O(φ | ψ) → O(χ | ψ)`. -/
theorem aqvistE_K (φ χ ψ : WProp W) :
    wValid (wImp (M.O (wImp φ χ) ψ) (wImp (M.O φ ψ) (M.O χ ψ))) :=
  fun _ hImp hφ v hOpt => hImp v hOpt (hφ v hOpt)

/-- Conditional identity `Id`: `O(ψ | ψ)`. -/
theorem aqvistE_Id (ψ : WProp W) : wValid (M.O ψ ψ) :=
  fun _ _ hOpt => hOpt.1

/-- Conditional aggregation `AND`: `O(φ | ψ) ∧ O(χ | ψ) ↔ O(φ ∧ χ | ψ)`. -/
theorem aqvistE_And (φ χ ψ : WProp W) :
    wValid (wIff (M.O (wAnd φ χ) ψ) (wAnd (M.O φ ψ) (M.O χ ψ))) := by
  intro w
  constructor
  · intro h
    exact ⟨fun v hOpt => (h v hOpt).1, fun v hOpt => (h v hOpt).2⟩
  · rintro ⟨hφ, hχ⟩ v hOpt
    exact ⟨hφ v hOpt, hχ v hOpt⟩

/-- Extensionality in both consequent and antecedent under S5 equivalence. -/
theorem aqvistE_Ext (φ₁ φ₂ ψ₁ ψ₂ : WProp W) :
    wValid (wImp (wAnd (boxS5 (wIff φ₁ φ₂)) (boxS5 (wIff ψ₁ ψ₂)))
                 (wIff (M.O φ₁ ψ₁) (M.O φ₂ ψ₂))) := by
  rintro w ⟨hφ, hψ⟩
  constructor
  · intro hO v ⟨hψ₂v, hBest⟩
    have hOpt₁ : M.opt ψ₁ v :=
      ⟨(hψ v).mpr hψ₂v, fun u hψ₁u => hBest u ((hψ u).mp hψ₁u)⟩
    exact (hφ v).mp (hO v hOpt₁)
  · intro hO v ⟨hψ₁v, hBest⟩
    have hOpt₂ : M.opt ψ₂ v :=
      ⟨(hψ v).mp hψ₁v, fun u hψ₂u => hBest u ((hψ u).mpr hψ₂u)⟩
    exact (hφ v).mpr (hO v hOpt₂)

/-- Absoluteness of dyadic obligations in Åqvist E: `O(φ | ψ) → □_S5 O(φ | ψ)`. -/
theorem aqvistE_abs (φ ψ : WProp W) :
    wValid (wImp (M.O φ ψ) (boxS5 (M.O φ ψ))) :=
  fun _ h _ => h

/-- Conditional conflict-freedom (`D*`) under limitedness:
if `ψ` is satisfiable (`◇_S5 ψ`), then `¬(O(φ | ψ) ∧ O(¬φ | ψ))`. -/
theorem aqvistE_D_of_limited (hLim : M.Limited) (φ ψ : WProp W) :
    wValid (wImp (diaS5 ψ) (wNot (wAnd (M.O φ ψ) (M.O (wNot φ) ψ)))) := by
  rintro _ hSat ⟨hOφ, hOnotφ⟩
  obtain ⟨v, hOpt⟩ := hLim ψ hSat
  exact hOnotφ v hOpt (hOφ v hOpt)

end AqvistEModel

/-- Canonical 4-world Chisholm preference model over `Fin 4`:
* `0`: `a ∧ t` (best: helps and tells)
* `1`: `a ∧ ¬t` (second: helps without telling)
* `2`: `¬a ∧ ¬t` (third: does not help and does not tell)
* `3`: `¬a ∧ t` (worst: does not help yet tells)
Lower index means strictly better: `pref u v ↔ u.val ≤ v.val`. -/
def chisholmAqvistModel : AqvistEModel (Fin 4) where
  pref u v := u.val ≤ v.val

/-- World proposition `a`: goes to assist the neighbours (worlds 0 and 1). -/
def chisholmA : WProp (Fin 4) := fun w => w.val = 0 ∨ w.val = 1

/-- World proposition `t`: tells the neighbours they are coming (worlds 0 and 3). -/
def chisholmT : WProp (Fin 4) := fun w => w.val = 0 ∨ w.val = 3

/-- The 4-world Chisholm preference order is a reflexive, transitive, total
preorder satisfying limitedness (an Åqvist system G model). -/
theorem chisholmAqvistModel_properties :
    (∀ u : Fin 4, chisholmAqvistModel.pref u u) ∧
    (∀ u v w : Fin 4, chisholmAqvistModel.pref u v → chisholmAqvistModel.pref v w →
      chisholmAqvistModel.pref u w) ∧
    (∀ u v : Fin 4, chisholmAqvistModel.pref u v ∨ chisholmAqvistModel.pref v u) ∧
    chisholmAqvistModel.Limited := by
  refine ⟨fun _ => Nat.le_refl _, fun _ _ _ => Nat.le_trans, fun u v => Nat.le_total u.val v.val, ?_⟩
  intro ψ ⟨w, hw⟩
  by_cases h0 : ψ 0
  · exact ⟨0, h0, fun v _ => Nat.zero_le v.val⟩
  · by_cases h1 : ψ 1
    · refine ⟨1, h1, fun v hv => ?_⟩
      rcases v with ⟨n, hn⟩
      match n with
      | 0 => exact absurd hv h0
      | 1 => exact Nat.le_refl 1
      | 2 => exact show 1 ≤ 2 by omega
      | 3 => exact show 1 ≤ 3 by omega
    · by_cases h2 : ψ 2
      · refine ⟨2, h2, fun v hv => ?_⟩
        rcases v with ⟨n, hn⟩
        match n with
        | 0 => exact absurd hv h0
        | 1 => exact absurd hv h1
        | 2 => exact Nat.le_refl 2
        | 3 => exact show 2 ≤ 3 by omega
      · refine ⟨3, ?_, fun v hv => ?_⟩
        · rcases w with ⟨n, hn⟩
          match n with
          | 0 => exact absurd hw h0
          | 1 => exact absurd hw h1
          | 2 => exact absurd hw h2
          | 3 => exact hw
        · rcases v with ⟨n, hn⟩
          match n with
          | 0 => exact absurd hv h0
          | 1 => exact absurd hv h1
          | 2 => exact absurd hv h2
          | 3 => exact Nat.le_refl 3

/-- **Chisholm's CTD set is consistent and non-trivial in Åqvist's System E/G**:
At the actual world `w = 2` (`¬a ∧ ¬t`), all four Chisholm sentences hold
simultaneously without contradiction, and the obligations are non-trivial. -/
theorem chisholm_aqvistE_consistent :
    let M := chisholmAqvistModel
    let w : Fin 4 := 2
    M.Ouncond chisholmA w ∧
    M.O chisholmT chisholmA w ∧
    M.O (wNot chisholmT) (wNot chisholmA) w ∧
    wNot chisholmA w ∧
    ¬ M.Ouncond (wNot chisholmA) w ∧
    ¬ M.O chisholmT (wNot chisholmA) w := by
  have h2notA : wNot chisholmA (2 : Fin 4) := by
    rintro (h | h) <;> cases h
  refine ⟨?_, ?_, ?_, h2notA, ?_, ?_⟩
  · -- (1) Unconditionally ought to help: optimal world is 0, where a holds.
    intro v ⟨_, hBest⟩
    have hv0 : v.val = 0 := Nat.eq_zero_of_le_zero (hBest 0 trivial)
    exact Or.inl hv0
  · -- (2) Given helping, ought to tell: optimal a-world is 0, where t holds.
    intro v ⟨_, hBest⟩
    have hv0 : v.val = 0 := Nat.eq_zero_of_le_zero (hBest 0 (Or.inl rfl))
    exact Or.inl hv0
  · -- (3) Given not helping, ought not to tell: optimal ¬a-world is 2, where ¬t holds.
    intro v ⟨hNotA, hBest⟩ hT
    have hle : v.val ≤ 2 := hBest 2 h2notA
    rcases hT with h0 | h3
    · exact hNotA (Or.inl h0)
    · omega
  · -- Non-triviality: ¬ O(¬a | ⊤), witnessed by optimal world 0.
    intro hO
    have hOpt0 : chisholmAqvistModel.opt wTop (0 : Fin 4) :=
      ⟨trivial, fun v _ => Nat.zero_le v.val⟩
    exact hO 0 hOpt0 (Or.inl rfl)
  · -- Non-triviality: ¬ O(t | ¬a), witnessed by optimal ¬a-world 2.
    intro hO
    have hOpt2 : chisholmAqvistModel.opt (wNot chisholmA) (2 : Fin 4) := by
      refine ⟨h2notA, fun v hv => ?_⟩
      rcases v with ⟨n, hn⟩
      match n with
      | 0 => exact absurd (Or.inl rfl) hv
      | 1 => exact absurd (Or.inr rfl) hv
      | 2 => exact Nat.le_refl 2
      | 3 => exact show 2 ≤ 3 by omega
    rcases hO 2 hOpt2 with h | h <;> cases h

/-- **Defeasibility in Åqvist E**: strengthening the antecedent fails in general,
witnessed by the Chisholm model (`O(t | ⊤)` holds while `O(t | ¬a)` fails). -/
theorem aqvistE_no_strengthening_antecedent :
    ∃ (M : AqvistEModel (Fin 4)) (φ ψ χ : WProp (Fin 4)) (w : Fin 4),
      M.O φ ψ w ∧ ¬ M.O φ (wAnd ψ χ) w := by
  refine ⟨chisholmAqvistModel, chisholmT, wTop, wNot chisholmA, 2, ?_, ?_⟩
  · intro v ⟨_, hBest⟩
    have hv0 : v.val = 0 := Nat.eq_zero_of_le_zero (hBest 0 trivial)
    exact Or.inl hv0
  · intro hO
    have h2notA : wNot chisholmA (2 : Fin 4) := by
      rintro (h | h) <;> cases h
    have hOpt2 : chisholmAqvistModel.opt (wAnd wTop (wNot chisholmA)) (2 : Fin 4) := by
      refine ⟨⟨trivial, h2notA⟩, fun v ⟨_, hv⟩ => ?_⟩
      rcases v with ⟨n, hn⟩
      match n with
      | 0 => exact absurd (Or.inl rfl) hv
      | 1 => exact absurd (Or.inr rfl) hv
      | 2 => exact Nat.le_refl 2
      | 3 => exact show 2 ≤ 3 by omega
    rcases hO 2 hOpt2 with h | h <;> cases h

/-- **No unrestricted factual detachment in Åqvist E**:
`¬a ∧ O(¬t | ¬a)` does NOT force unconditional `O(¬t | ⊤)`, preventing the
Chisholm clash with `O(t | ⊤)`. -/
theorem aqvistE_no_factual_detachment :
    ∃ (M : AqvistEModel (Fin 4)) (φ ψ : WProp (Fin 4)) (w : Fin 4),
      ψ w ∧ M.O φ ψ w ∧ ¬ M.Ouncond φ w := by
  refine ⟨chisholmAqvistModel, wNot chisholmT, wNot chisholmA, 2, ?_, ?_, ?_⟩
  · rintro (h | h) <;> cases h
  · exact chisholm_aqvistE_consistent.2.2.1
  · intro hO
    have hOpt0 : chisholmAqvistModel.opt wTop (0 : Fin 4) :=
      ⟨trivial, fun v _ => Nat.zero_le v.val⟩
    exact hO 0 hOpt0 (Or.inl rfl)

end AqvistSystemE

section CarmoJonesDDL

/-- A semantic model of Carmo and Jones's Dyadic Deontic Logic (`CJ-DDL`),
following Carmo & Jones (2002, §4.2, conditions 5(a)–5(d)):
* `av w` is the set of open (actually reachable) alternatives of world `w`.
* `pv w` is the set of possible (potentially reachable) alternatives of `w`.
* `ob X Y` states that proposition `Y` is obligatory in context set `X`. -/
structure CJDDLModel (W : Type*) where
  av : W → WProp W
  pv : W → WProp W
  ob : WProp W → WProp W → Prop
  av_serial : ∀ w, ∃ v, av w v
  av_sub_pv : ∀ w v, av w v → pv w v
  pv_refl : ∀ w, pv w w
  ob_not_bot : ∀ X, ¬ ob X wBot
  ob_ext : ∀ X Y Z, (∀ w, (X w ∧ Y w) ↔ (X w ∧ Z w)) → (ob X Y ↔ ob X Z)
  ob_and : ∀ X Y Z, (∃ w, X w ∧ Y w ∧ Z w) → ob X Y → ob X Z → ob X (wAnd Y Z)
  ob_mon_ctx : ∀ X Y Z, (∀ w, Y w → X w) → ob X Y → (∀ w, X w → Z w) →
    ob Z (wOr (wAnd Z (wNot X)) Y)

namespace CJDDLModel

variable {W : Type*} (M : CJDDLModel W)

/-- Open-alternative necessity `□_a φ`. -/
def boxA (φ : WProp W) : WProp W := kBox M.av φ

/-- Open-alternative possibility `◇_a φ`. -/
def diaA (φ : WProp W) : WProp W := kDia M.av φ

/-- Possible-alternative necessity `□_p φ`. -/
def boxP (φ : WProp W) : WProp W := kBox M.pv φ

/-- Possible-alternative possibility `◇_p φ`. -/
def diaP (φ : WProp W) : WProp W := kDia M.pv φ

/-- Carmo–Jones conditional obligation `O⟨φ | σ⟩` (Carmo & Jones 2002, §4.2):
`σ ∩ φ` is non-empty, and `φ` is obligatory in every sub-context `X ⊆ σ` that
remains compatible with `φ`. -/
def Ocond (φ σ : WProp W) : WProp W :=
  fun _ => (∃ w, σ w ∧ φ w) ∧ ∀ X : WProp W, (∀ w, X w → σ w) → (∃ w, X w ∧ φ w) → M.ob X φ

/-- Actual obligation `O_a φ`: `φ` is obligatory among the open alternatives
`av w` and is genuinely violable among them (`∃ v, av w v ∧ ¬ φ v`). -/
def Oactual (φ : WProp W) : WProp W :=
  fun w => M.ob (M.av w) φ ∧ ∃ v, M.av w v ∧ ¬ φ v

/-- Ideal (potential) obligation `O_i φ`: `φ` is obligatory among the possible
alternatives `pv w` and is genuinely violable among them. -/
def Oideal (φ : WProp W) : WProp W :=
  fun w => M.ob (M.pv w) φ ∧ ∃ v, M.pv w v ∧ ¬ φ v

/-- Semantic consequence of `ob_not_bot` and `ob_ext` (Kant's Law at the
neighbourhood level): any obligatory proposition `Y` in context `X` must be
satisfiable within `X`. -/
theorem cj_ob_nonempty {X Y : WProp W} (h : M.ob X Y) : ∃ w, X w ∧ Y w :=
  Classical.byContradiction fun hEmpty => by
    have hEq : ∀ w, (X w ∧ Y w) ↔ (X w ∧ wBot w) := fun w =>
      ⟨fun hXY => absurd ⟨w, hXY⟩ hEmpty, fun hBot => False.elim hBot.2⟩
    exact M.ob_not_bot X ((M.ob_ext X Y wBot hEq).mp h)

/-- Conditional obligation implies `ob` on the full condition set. -/
theorem cj_Ocond_imp_ob (φ σ : WProp W) :
    wValid (wImp (M.Ocond φ σ) (fun _ => M.ob σ φ)) :=
  fun _ h => h.2 σ (fun _ hx => hx) h.1

/-- Possible necessity implies open necessity (`CJ_3`): `□_p φ → □_a φ`. -/
theorem cj_boxP_imp_boxA (φ : WProp W) : wValid (wImp (M.boxP φ) (M.boxA φ)) :=
  fun w hP v hAv => hP v (M.av_sub_pv w v hAv)

/-- Kant's Law for ideal obligation: `O_i φ → ◇_p φ`. -/
theorem cj_O_ideal_imp_diaP (φ : WProp W) : wValid (wImp (M.Oideal φ) (M.diaP φ)) :=
  fun _ h => M.cj_ob_nonempty h.1

/-- Kant's Law for actual obligation: `O_a φ → ◇_a φ`. -/
theorem cj_O_actual_imp_diaA (φ : WProp W) : wValid (wImp (M.Oactual φ) (M.diaA φ)) :=
  fun _ h => M.cj_ob_nonempty h.1

/-- Necessary truths cannot be actually obligatory (`CJ_12a`): `□_a φ → ¬ O_a φ`. -/
theorem cj_boxA_imp_not_Oactual (φ : WProp W) :
    wValid (wImp (M.boxA φ) (wNot (M.Oactual φ))) := by
  rintro w hBox ⟨_, v, hAv, hNotφ⟩
  exact hNotφ (hBox v hAv)

/-- Bridge from conditional obligation to actual obligation (`CJ_14a`):
`O⟨B | A⟩ ∧ □_a A ∧ ◇_a B ∧ ◇_a ¬B → O_a B`. -/
theorem cj_14a (A B : WProp W) :
    wValid (wImp (wAnd (M.Ocond B A) (wAnd (M.boxA A) (wAnd (M.diaA B) (M.diaA (wNot B)))))
                 (M.Oactual B)) := by
  rintro w ⟨hCond, hBoxA, hDiaB, hDiaNotB⟩
  exact ⟨hCond.2 (M.av w) hBoxA hDiaB, hDiaNotB⟩

/-- Bridge from conditional obligation to ideal obligation (`CJ_14p`):
`O⟨B | A⟩ ∧ □_p A ∧ ◇_p B ∧ ◇_p ¬B → O_i B`. -/
theorem cj_14p (A B : WProp W) :
    wValid (wImp (wAnd (M.Ocond B A) (wAnd (M.boxP A) (wAnd (M.diaP B) (M.diaP (wNot B)))))
                 (M.Oideal B)) := by
  rintro w ⟨hCond, hBoxP, hDiaB, hDiaNotB⟩
  exact ⟨hCond.2 (M.pv w) hBoxP hDiaB, hDiaNotB⟩

end CJDDLModel

/-- Explicit 4-world Carmo–Jones DDL model for Chisholm's CTD scenario, built on
the linear preference ranking `0 (a∧t) < 1 (a∧¬t) < 2 (¬a∧¬t) < 3 (¬a∧t)`:
* At worlds `2, 3` (`¬a` is settled), open alternatives are `{2, 3}`; at worlds
  `0, 1`, all 4 worlds are open.
* All 4 worlds are potentially possible (`pv w _ = True`).
* `ob X Y` holds iff `X` has an optimal world and every optimal `X`-world satisfies `Y`. -/
def cjChisholmModel : CJDDLModel (Fin 4) where
  av w v := if w.val = 2 ∨ w.val = 3 then (v.val = 2 ∨ v.val = 3) else True
  pv _ _ := True
  ob X Y := (∃ u, chisholmAqvistModel.opt X u) ∧ ∀ u, chisholmAqvistModel.opt X u → Y u
  av_serial w := by
    by_cases h : w.val = 2 ∨ w.val = 3
    · exact ⟨2, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  av_sub_pv _ _ _ := trivial
  pv_refl _ := trivial
  ob_not_bot X := by
    rintro ⟨⟨u, hOpt⟩, hAll⟩
    exact hAll u hOpt
  ob_ext X Y Z hEq := by
    constructor
    · rintro ⟨hEx, hAll⟩
      exact ⟨hEx, fun u hOpt => ((hEq u).mp ⟨hOpt.1, hAll u hOpt⟩).2⟩
    · rintro ⟨hEx, hAll⟩
      exact ⟨hEx, fun u hOpt => ((hEq u).mpr ⟨hOpt.1, hAll u hOpt⟩).2⟩
  ob_and X Y Z _ hY hZ :=
    ⟨hY.1, fun u hOpt => ⟨hY.2 u hOpt, hZ.2 u hOpt⟩⟩
  ob_mon_ctx X Y Z _ hXY hXZ := by
    obtain ⟨⟨u, hOptU⟩, hAllY⟩ := hXY
    have hLim := chisholmAqvistModel_properties.2.2.2
    obtain ⟨z, hOptZ⟩ := hLim Z ⟨u, hXZ u hOptU.1⟩
    refine ⟨⟨z, hOptZ⟩, fun v hOptV => ?_⟩
    by_cases hXv : X v
    · exact Or.inr (hAllY v ⟨hXv, fun w hXw => hOptV.2 w (hXZ w hXw)⟩)
    · exact Or.inl ⟨hOptV.1, hXv⟩

/-- **Chisholm's CTD resolution in Carmo–Jones DDL**:
At the actual world `w = 2` (`¬a ∧ ¬t`, where `¬a` is already settled as
`□_a (¬a)`):
1. All four Chisholm conditions hold (`O⟨a | ⊤⟩`, `O⟨t | a⟩`, `O⟨¬t | ¬a⟩`, `¬a`).
2. The primary ideal obligation `O_i a` holds (helping remains ideally obligatory).
3. The contrary-to-duty actual obligation `O_a (¬t)` detaches via `cj_14a`
   (given that not helping is settled, you actually ought not to tell).
4. Neither `O_a t` nor `O_i (¬a)` holds (conflict-free and non-trivial). -/
theorem chisholm_cjddl_consistent :
    let M := cjChisholmModel
    let w : Fin 4 := 2
    M.Ocond chisholmA wTop w ∧
    M.Ocond chisholmT chisholmA w ∧
    M.Ocond (wNot chisholmT) (wNot chisholmA) w ∧
    wNot chisholmA w ∧
    M.Oideal chisholmA w ∧
    M.Oactual (wNot chisholmT) w ∧
    ¬ M.Oactual chisholmT w ∧
    ¬ M.Oideal (wNot chisholmA) w := by
  have hLim := chisholmAqvistModel_properties.2.2.2
  have h2notA : wNot chisholmA (2 : Fin 4) := by
    rintro (h | h) <;> cases h
  have hOcondA : cjChisholmModel.Ocond chisholmA wTop 2 := by
    refine ⟨⟨0, trivial, Or.inl rfl⟩, ?_⟩
    intro X _ ⟨u, hXu, hAu⟩
    obtain ⟨m, hOptM⟩ := hLim X ⟨u, hXu⟩
    refine ⟨⟨m, hOptM⟩, fun v hOptV => ?_⟩
    have hle : v.val ≤ u.val := hOptV.2 u hXu
    rcases hAu with hu0 | hu1
    · exact Or.inl (Nat.eq_zero_of_le_zero (hu0 ▸ hle))
    · have : v.val ≤ 1 := hu1 ▸ hle
      show v.val = 0 ∨ v.val = 1
      omega
  have hOcondTA : cjChisholmModel.Ocond chisholmT chisholmA 2 := by
    refine ⟨⟨0, Or.inl rfl, Or.inl rfl⟩, ?_⟩
    intro X hXA ⟨u, hXu, hTu⟩
    obtain ⟨m, hOptM⟩ := hLim X ⟨u, hXu⟩
    refine ⟨⟨m, hOptM⟩, fun v hOptV => ?_⟩
    have hu0 : u.val = 0 := by
      rcases hXA u hXu with h | h <;> rcases hTu with ht | ht <;> omega
    have hle : v.val ≤ 0 := hu0 ▸ hOptV.2 u hXu
    exact Or.inl (Nat.eq_zero_of_le_zero hle)
  have hOcondNotTNotA : cjChisholmModel.Ocond (wNot chisholmT) (wNot chisholmA) 2 := by
    refine ⟨⟨2, h2notA, by rintro (h | h) <;> cases h⟩, ?_⟩
    intro X hXnotA ⟨u, hXu, hNotTu⟩
    obtain ⟨m, hOptM⟩ := hLim X ⟨u, hXu⟩
    refine ⟨⟨m, hOptM⟩, fun v hOptV hTv => ?_⟩
    have hu2 : u.val = 2 := by
      have hNotAu := hXnotA u hXu
      rcases u with ⟨n, hn⟩
      match n with
      | 0 => exact absurd (Or.inl rfl) hNotAu
      | 1 => exact absurd (Or.inr rfl) hNotAu
      | 2 => rfl
      | 3 => exact absurd (Or.inr rfl) hNotTu
    have hle : v.val ≤ 2 := hu2 ▸ hOptV.2 u hXu
    rcases hTv with h0 | h3
    · exact hXnotA v hOptV.1 (Or.inl h0)
    · omega
  have hOiA : cjChisholmModel.Oideal chisholmA 2 := by
    apply cjChisholmModel.cj_14p wTop chisholmA 2
    refine ⟨hOcondA, fun _ _ => trivial, ⟨0, trivial, Or.inl rfl⟩, ⟨2, trivial, h2notA⟩⟩
  have hOaNotT : cjChisholmModel.Oactual (wNot chisholmT) 2 := by
    apply cjChisholmModel.cj_14a (wNot chisholmA) (wNot chisholmT) 2
    refine ⟨hOcondNotTNotA, ?_, ?_, ?_⟩
    · intro v hv
      have hv23 : v.val = 2 ∨ v.val = 3 := by simpa [cjChisholmModel] using hv
      rintro (h0 | h1) <;> rcases hv23 with h2 | h3 <;> omega
    · refine ⟨2, by simp [cjChisholmModel], by rintro (h | h) <;> cases h⟩
    · refine ⟨3, by simp [cjChisholmModel]; exact Or.inr rfl, fun h => h (Or.inr rfl)⟩
  refine ⟨hOcondA, hOcondTA, hOcondNotTNotA, h2notA, hOiA, hOaNotT, ?_, ?_⟩
  · -- ¬ O_a t: world 2 is optimal in av 2 = {2, 3}, and ¬ t 2.
    rintro ⟨⟨_, hAll⟩, _⟩
    have hOpt2 : chisholmAqvistModel.opt (cjChisholmModel.av 2) (2 : Fin 4) := by
      refine ⟨by simp [cjChisholmModel], fun v hv => ?_⟩
      have hv23 : v.val = 2 ∨ v.val = 3 := by simpa [cjChisholmModel] using hv
      show 2 ≤ v.val
      rcases hv23 with h2 | h3 <;> omega
    rcases hAll 2 hOpt2 with h | h <;> cases h
  · -- ¬ O_i (¬a): world 0 is optimal in pv 2 = W, and a 0.
    rintro ⟨⟨_, hAll⟩, _⟩
    have hOpt0 : chisholmAqvistModel.opt (cjChisholmModel.pv 2) (0 : Fin 4) :=
      ⟨trivial, fun v _ => Nat.zero_le v.val⟩
    exact hAll 0 hOpt0 (Or.inl rfl)

end CarmoJonesDDL

end Unification.Ethics.DyadicDeontic
