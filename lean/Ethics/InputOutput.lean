/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Ethics.SemanticalEmbedding
import Mathlib.Data.Set.Insert

/-!
# Input/Output Logic (`out₁`–`out₄`)

Clean-room Lean 4 semantic formalisation of Makinson and van der Torre's four
unconstrained input/output operations (`out₁` simple-minded, `out₂` basic,
`out₃` reusable, `out₄` basic reusable), following:

* D. Makinson and L. van der Torre (2000), *Input/Output Logics*, Journal of
  Philosophical Logic **29**(4), 383–408, doi `10.1023/a:1004748624537`.
* X. Parent and L. van der Torre (2018), *Introduction to Deontic Logic and
  Normative Systems*, College Publications (and *Input/Output Logic* in
  *Handbook of Deontic Logic and Normative Systems*, 2013).
* C. Benzmüller, X. Parent, and L. van der Torre (2020), *Designing normative
  theories for ethical and legal reasoning: LogiKEy framework, methodology,
  and tool support*, Artificial Intelligence **287**, 103348,
  doi `10.1016/j.artint.2020.103348`.

## Main results

1. **Semantic definitions**:
   * `Cn S`: semantic consequence over worlds `W`.
   * `out1` (simple-minded): `Cn (G (Cn A))`.
   * `out2` (basic): `⋂ { Cn (G (th v)) | v ⊨ A }`.
   * `out3` (reusable): `⋂ { Cn (G B) | A ⊆ B = Cn B ⊇ G B }`.
   * `out4` (basic reusable): `⋂ { Cn (G (th v)) | v ⊨ A ∧ G (th v) ⊆ th v }`.
2. **Inclusion diamond (`out1_sub_out2`, `out1_sub_out3`, `out2_sub_out4`,
   `out3_sub_out4`)**: `out₁ ⊆ out₂ ⊆ out₄` and `out₁ ⊆ out₃ ⊆ out₄`.
3. **Rule characterisations**:
   * Strengthening the input (`SI`), weakening the output (`WO`), and
     conjunction (`AND`) hold for all four `out₁`–`out₄`.
   * Disjunction of inputs (`OR`) holds for `out₂` and `out₄`, and fails for
     `out₁` and `out₃` (`out3_not_OR`, `out1_not_OR`).
   * Cumulative transitivity / reusability (`CT`) holds for `out₃` and `out₄`,
     and fails for `out₁` and `out₂` (`out2_not_CT`, `out1_not_CT`).
   * Identity fails for all four (`out4_no_identity`): facts do not
     automatically enter the normative output.
-/

namespace Unification.Ethics.InputOutput

open Unification.Ethics.SemanticalEmbedding

/-- A normative system `G` is a set of conditional norms `(a, x)` over worlds
`W`, read "given input condition `a`, output obligation `x`". -/
abbrev NormSystem (W : Type*) := Set (WProp W × WProp W)

section Semantics

variable {W : Type*}

/-- World `w` satisfies every proposition in `S`. -/
def sat (S : Set (WProp W)) (w : W) : Prop := ∀ φ ∈ S, φ w

/-- Semantic consequence `Cn S`: propositions true at every world satisfying `S`. -/
def Cn (S : Set (WProp W)) : Set (WProp W) :=
  {φ | ∀ w, sat S w → φ w}

/-- The complete theory `th v` of a single world `v`: all propositions true at `v`. -/
def worldTh (v : W) : Set (WProp W) := {φ | φ v}

/-- Image `G(B)` of a set of propositions `B` under normative system `G`:
all outputs `x` whose trigger `a` lies in `B`. -/
def normImg (G : NormSystem W) (B : Set (WProp W)) : Set (WProp W) :=
  {x | ∃ a, a ∈ B ∧ (a, x) ∈ G}

/-- Norms triggered at a specific world `v`: `G(th v)`. -/
def normAt (G : NormSystem W) (v : W) : Set (WProp W) :=
  normImg G (worldTh v)

/-- `Cn` is extensive: `S ⊆ Cn S`. -/
theorem subset_Cn (S : Set (WProp W)) : S ⊆ Cn S :=
  fun _ hφ _ hw => hw _ hφ

/-- `Cn` is monotone: `S ⊆ T → Cn S ⊆ Cn T`. -/
theorem Cn_mono {S T : Set (WProp W)} (h : S ⊆ T) : Cn S ⊆ Cn T :=
  fun _ hφ w hw => hφ w (fun ψ hψ => hw ψ (h hψ))

/-- `Cn` is idempotent: `Cn (Cn S) = Cn S`. -/
theorem Cn_idem (S : Set (WProp W)) : Cn (Cn S) = Cn S := by
  ext φ
  constructor
  · intro h w hw
    exact h w (fun _ hψ => hψ w hw)
  · intro h
    exact subset_Cn (Cn S) h

/-- Every world's complete theory is closed under `Cn`: `Cn (th v) = th v`. -/
theorem Cn_worldTh (v : W) : Cn (worldTh v) = worldTh v := by
  ext φ
  constructor
  · intro h
    exact h v (fun _ hψ => hψ)
  · intro h
    exact subset_Cn (worldTh v) h

/-- `normImg G` is monotone in its input set. -/
theorem normImg_mono (G : NormSystem W) {A B : Set (WProp W)} (h : A ⊆ B) :
    normImg G A ⊆ normImg G B := by
  rintro x ⟨a, haA, hG⟩
  exact ⟨a, h haA, hG⟩

/-- **`out₁` (simple-minded output)**: `Cn (G (Cn A))`. -/
def out1 (G : NormSystem W) (A : Set (WProp W)) : Set (WProp W) :=
  Cn (normImg G (Cn A))

/-- **`out₂` (basic output)**: `⋂ { Cn (G (th v)) | v ⊨ A }`. -/
def out2 (G : NormSystem W) (A : Set (WProp W)) : Set (WProp W) :=
  {x | ∀ v, sat A v → x ∈ Cn (normAt G v)}

/-- **`out₃` (reusable output)**: `⋂ { Cn (G B) | A ⊆ B ∧ Cn B = B ∧ G B ⊆ B }`. -/
def out3 (G : NormSystem W) (A : Set (WProp W)) : Set (WProp W) :=
  {x | ∀ B : Set (WProp W), A ⊆ B → Cn B = B → normImg G B ⊆ B → x ∈ Cn (normImg G B)}

/-- **`out₄` (basic reusable output)**:
`⋂ { Cn (G (th v)) | v ⊨ A ∧ G (th v) ⊆ th v }`. -/
def out4 (G : NormSystem W) (A : Set (WProp W)) : Set (WProp W) :=
  {x | ∀ v, sat A v → normAt G v ⊆ worldTh v → x ∈ Cn (normAt G v)}

/-! ### Inclusion Diamond: `out₁ ⊆ out₂ ⊆ out₄` and `out₁ ⊆ out₃ ⊆ out₄` -/

theorem out1_sub_out2 (G : NormSystem W) (A : Set (WProp W)) :
    out1 G A ⊆ out2 G A := by
  intro x hx v hv
  have hSub : Cn A ⊆ worldTh v := fun φ hφ => hφ v hv
  exact Cn_mono (normImg_mono G hSub) hx

theorem out1_sub_out3 (G : NormSystem W) (A : Set (WProp W)) :
    out1 G A ⊆ out3 G A := by
  intro x hx B hAB hCnB _
  have hSub : Cn A ⊆ B := by
    rw [← hCnB]
    exact Cn_mono hAB
  exact Cn_mono (normImg_mono G hSub) hx

theorem out2_sub_out4 (G : NormSystem W) (A : Set (WProp W)) :
    out2 G A ⊆ out4 G A :=
  fun _ hx v hv _ => hx v hv

theorem out3_sub_out4 (G : NormSystem W) (A : Set (WProp W)) :
    out3 G A ⊆ out4 G A := by
  intro x hx v hv hClosed
  have hSub : A ⊆ worldTh v := fun φ hφ => hv φ hφ
  exact hx (worldTh v) hSub (Cn_worldTh v) hClosed

/-! ### Shared Rules: `SI` (Strengthening Input), `WO` (Weakening Output), `AND` -/

theorem out1_SI (G : NormSystem W) {A B : Set (WProp W)} (h : A ⊆ B) :
    out1 G A ⊆ out1 G B :=
  Cn_mono (normImg_mono G (Cn_mono h))

theorem out2_SI (G : NormSystem W) {A B : Set (WProp W)} (h : A ⊆ B) :
    out2 G A ⊆ out2 G B :=
  fun _ hx v hv => hx v (fun φ hφ => hv φ (h hφ))

theorem out3_SI (G : NormSystem W) {A B : Set (WProp W)} (h : A ⊆ B) :
    out3 G A ⊆ out3 G B :=
  fun _ hx C hBC hCnC hGC => hx C (Set.Subset.trans h hBC) hCnC hGC

theorem out4_SI (G : NormSystem W) {A B : Set (WProp W)} (h : A ⊆ B) :
    out4 G A ⊆ out4 G B :=
  fun _ hx v hv hCl => hx v (fun φ hφ => hv φ (h hφ)) hCl

theorem out1_WO (G : NormSystem W) (A : Set (WProp W)) {x y : WProp W}
    (hx : x ∈ out1 G A) (hxy : wValid (wImp x y)) : y ∈ out1 G A :=
  fun w hw => hxy w (hx w hw)

theorem out2_WO (G : NormSystem W) (A : Set (WProp W)) {x y : WProp W}
    (hx : x ∈ out2 G A) (hxy : wValid (wImp x y)) : y ∈ out2 G A :=
  fun v hv w hw => hxy w (hx v hv w hw)

theorem out3_WO (G : NormSystem W) (A : Set (WProp W)) {x y : WProp W}
    (hx : x ∈ out3 G A) (hxy : wValid (wImp x y)) : y ∈ out3 G A :=
  fun B hAB hCnB hGB w hw => hxy w (hx B hAB hCnB hGB w hw)

theorem out4_WO (G : NormSystem W) (A : Set (WProp W)) {x y : WProp W}
    (hx : x ∈ out4 G A) (hxy : wValid (wImp x y)) : y ∈ out4 G A :=
  fun v hv hCl w hw => hxy w (hx v hv hCl w hw)

theorem out1_AND (G : NormSystem W) (A : Set (WProp W)) {x y : WProp W}
    (hx : x ∈ out1 G A) (hy : y ∈ out1 G A) : wAnd x y ∈ out1 G A :=
  fun w hw => ⟨hx w hw, hy w hw⟩

theorem out2_AND (G : NormSystem W) (A : Set (WProp W)) {x y : WProp W}
    (hx : x ∈ out2 G A) (hy : y ∈ out2 G A) : wAnd x y ∈ out2 G A :=
  fun v hv w hw => ⟨hx v hv w hw, hy v hv w hw⟩

theorem out3_AND (G : NormSystem W) (A : Set (WProp W)) {x y : WProp W}
    (hx : x ∈ out3 G A) (hy : y ∈ out3 G A) : wAnd x y ∈ out3 G A :=
  fun B hAB hCnB hGB w hw => ⟨hx B hAB hCnB hGB w hw, hy B hAB hCnB hGB w hw⟩

theorem out4_AND (G : NormSystem W) (A : Set (WProp W)) {x y : WProp W}
    (hx : x ∈ out4 G A) (hy : y ∈ out4 G A) : wAnd x y ∈ out4 G A :=
  fun v hv hCl w hw => ⟨hx v hv hCl w hw, hy v hv hCl w hw⟩

/-! ### Distinguishing Rules: `OR` (for `out₂`, `out₄`) and `CT` (for `out₃`, `out₄`) -/

/-- `OR` rule for `out₂`: reasoning by cases over disjunctive inputs. -/
theorem out2_OR (G : NormSystem W) (A : Set (WProp W)) {a b x : WProp W}
    (ha : x ∈ out2 G (insert a A)) (hb : x ∈ out2 G (insert b A)) :
    x ∈ out2 G (insert (wOr a b) A) := by
  intro v hv
  have hOr : a v ∨ b v := hv (wOr a b) (Set.mem_insert _ _)
  have hA : sat A v := fun φ hφ => hv φ (Set.mem_insert_of_mem _ hφ)
  rcases hOr with hav | hbv
  · refine ha v ?_
    intro φ hφ
    rcases Set.mem_insert_iff.mp hφ with rfl | hφA
    · exact hav
    · exact hA φ hφA
  · refine hb v ?_
    intro φ hφ
    rcases Set.mem_insert_iff.mp hφ with rfl | hφA
    · exact hbv
    · exact hA φ hφA

/-- `OR` rule for `out₄`: reasoning by cases over disjunctive inputs. -/
theorem out4_OR (G : NormSystem W) (A : Set (WProp W)) {a b x : WProp W}
    (ha : x ∈ out4 G (insert a A)) (hb : x ∈ out4 G (insert b A)) :
    x ∈ out4 G (insert (wOr a b) A) := by
  intro v hv hCl
  have hOr : a v ∨ b v := hv (wOr a b) (Set.mem_insert _ _)
  have hA : sat A v := fun φ hφ => hv φ (Set.mem_insert_of_mem _ hφ)
  rcases hOr with hav | hbv
  · refine ha v ?_ hCl
    intro φ hφ
    rcases Set.mem_insert_iff.mp hφ with rfl | hφA
    · exact hav
    · exact hA φ hφA
  · refine hb v ?_ hCl
    intro φ hφ
    rcases Set.mem_insert_iff.mp hφ with rfl | hφA
    · exact hbv
    · exact hA φ hφA

/-- `CT` (cumulative transitivity / reusability) for `out₃`:
if `y ∈ out₃ G A` and `z ∈ out₃ G (insert y A)`, then `z ∈ out₃ G A`. -/
theorem out3_CT (G : NormSystem W) (A : Set (WProp W)) {y z : WProp W}
    (hy : y ∈ out3 G A) (hz : z ∈ out3 G (insert y A)) :
    z ∈ out3 G A := by
  intro B hAB hCnB hGB
  have hyCnGB : y ∈ Cn (normImg G B) := hy B hAB hCnB hGB
  have hyB : y ∈ B := by
    rw [← hCnB]
    exact Cn_mono hGB hyCnGB
  have hIns : insert y A ⊆ B := Set.insert_subset hyB hAB
  exact hz B hIns hCnB hGB

/-- `CT` (cumulative transitivity / reusability) for `out₄`:
if `y ∈ out₄ G A` and `z ∈ out₄ G (insert y A)`, then `z ∈ out₄ G A`. -/
theorem out4_CT (G : NormSystem W) (A : Set (WProp W)) {y z : WProp W}
    (hy : y ∈ out4 G A) (hz : z ∈ out4 G (insert y A)) :
    z ∈ out4 G A := by
  intro v hv hCl
  have hyCn : y ∈ Cn (normAt G v) := hy v hv hCl
  have hyv : y v := hyCn v (fun ψ hψ => hCl hψ)
  refine hz v ?_ hCl
  intro φ hφ
  rcases Set.mem_insert_iff.mp hφ with rfl | hφA
  · exact hyv
  · exact hv φ hφA

end Semantics

section StrictSeparations

/-- **Failure of Identity (Is-Ought separation)** for all four operations
`out₁`–`out₄` (proven for the strongest `out₄`, hence inherited by `out₁`, `out₂`,
`out₃`): an empty normative system `G = ∅` does not turn a contingent fact `a`
into an obligation. -/
theorem out4_no_identity :
    ∃ (a : WProp Bool), a ∉ out4 (∅ : NormSystem Bool) ({a} : Set (WProp Bool)) := by
  refine ⟨fun b => b = true, ?_⟩
  intro hMem
  have hSat : sat ({fun b => b = true} : Set (WProp Bool)) true := by
    intro φ hφ
    rcases Set.mem_singleton_iff.mp hφ with rfl
    rfl
  have hCl : normAt (∅ : NormSystem Bool) true ⊆ worldTh true := by
    rintro _ ⟨_, _, hEmpty⟩
    exact False.elim hEmpty
  have hCn := hMem true hSat hCl
  have hFalse : (fun b => b = true) false := hCn false (by rintro _ ⟨_, _, hE⟩; exact False.elim hE)
  cases hFalse

/-- **Strict separation (`OR` witness)**: `out₃` (and hence `out₁`) fails `OR`,
whereas `out₂` (and hence `out₄`) satisfies `OR`.
Model on `Fin 3`:
* `a = {0}`, `b = {1}`, `x = {0, 1}`, `G = {(a, x), (b, x)}`, `A = {a ∨ b}`. -/
theorem out2_strictly_stronger_than_out3_OR :
    let a : WProp (Fin 3) := fun w => w.val = 0
    let b : WProp (Fin 3) := fun w => w.val = 1
    let x : WProp (Fin 3) := fun w => w.val = 0 ∨ w.val = 1
    let G : NormSystem (Fin 3) := {(a, x), (b, x)}
    let A : Set (WProp (Fin 3)) := {wOr a b}
    x ∈ out2 G A ∧ x ∉ out3 G A := by
  intro a b x G A
  constructor
  · -- `x ∈ out2 G A`: at every world `v` where `a ∨ b` holds, either `(a, x)` or `(b, x)` fires.
    intro v hv w hw
    have hor : a v ∨ b v := hv (wOr a b) (Set.mem_singleton _)
    rcases hor with hav | hbv
    · exact hw x ⟨a, hav, Set.mem_insert _ _⟩
    · exact hw x ⟨b, hbv, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
  · -- `x ∉ out3 G A`: choose `B = Cn A`; neither `a` nor `b` is in `B`, so `G(B) = ∅`.
    intro hx
    have hGB_empty : normImg G (Cn A) = ∅ := by
      ext y
      constructor
      · rintro ⟨p, hpB, hpG⟩
        rcases Set.mem_insert_iff.mp hpG with hEq | hEq
        · have hpa : p = a := congrArg Prod.fst hEq
          subst hpa
          have h1 : a 1 := hpB 1 (fun φ hφ => by
            rcases Set.mem_singleton_iff.mp hφ with rfl
            exact Or.inr rfl)
          cases h1
        · have hpb : p = b := congrArg Prod.fst (Set.mem_singleton_iff.mp hEq)
          subst hpb
          have h0 : b 0 := hpB 0 (fun φ hφ => by
            rcases Set.mem_singleton_iff.mp hφ with rfl
            exact Or.inl rfl)
          cases h0
      · intro h; exact False.elim h
    have hSub : normImg G (Cn A) ⊆ Cn A := by
      rw [hGB_empty]
      exact Set.empty_subset _
    have hCn := hx (Cn A) (subset_Cn A) (Cn_idem A) hSub
    rw [hGB_empty] at hCn
    have hx2 : x 2 := hCn 2 (fun _ h => False.elim h)
    rcases hx2 with h | h <;> cases h

/-- **Strict separation (`CT` witness)**: `out₂` (and hence `out₁`) fails `CT`
(reusability), whereas `out₃` (and hence `out₄`) satisfies `CT`.
Model on `Fin 3`:
* `a = {0, 1}`, `b = {0}`, `c = {2}`, `G = {(a, b), (b, c)}`, `A = {a}`.
World `1` satisfies `a` without satisfying `b`, so `normAt G 1 = {b}`; since
`b 0` holds while `¬ c 0`, `c ∉ Cn (normAt G 1)`, hence `c ∉ out₂ G {a}`.
By contrast, `out₃` reuses `b` to trigger `(b, c)` and derive `c`. -/
theorem out3_strictly_stronger_than_out2_CT :
    let a : WProp (Fin 3) := fun w => w.val = 0 ∨ w.val = 1
    let b : WProp (Fin 3) := fun w => w.val = 0
    let c : WProp (Fin 3) := fun w => w.val = 2
    let G : NormSystem (Fin 3) := {(a, b), (b, c)}
    let A : Set (WProp (Fin 3)) := {a}
    c ∈ out3 G A ∧ c ∉ out2 G A := by
  intro a b c G A
  constructor
  · intro B hAB _ hGB
    have haB : a ∈ B := hAB (Set.mem_singleton a)
    have hbGB : b ∈ normImg G B := ⟨a, haB, Set.mem_insert _ _⟩
    have hbB : b ∈ B := hGB hbGB
    have hcGB : c ∈ normImg G B := ⟨b, hbB, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    exact subset_Cn (normImg G B) hcGB
  · intro hc
    have hSat1 : sat A 1 := by
      intro φ hφ
      rcases Set.mem_singleton_iff.mp hφ with rfl
      exact Or.inr rfl
    have hCn := hc 1 hSat1
    have hSatNorm0 : sat (normAt G 1) 0 := by
      rintro y ⟨p, hp1, hpG⟩
      rcases Set.mem_insert_iff.mp hpG with hEq | hEq
      · have hyb : y = b := congrArg Prod.snd hEq
        subst hyb
        rfl
      · have hpb : p = b := congrArg Prod.fst (Set.mem_singleton_iff.mp hEq)
        subst hpb
        cases hp1
    have hc0 : c 0 := hCn 0 hSatNorm0
    cases hc0

end StrictSeparations

end Unification.Ethics.InputOutput
