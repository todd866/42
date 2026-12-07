/-
Ported from the Isabelle Archive of Formal Proofs (AFP) entry `GewirthPGCProof`:
"Formalisation and Evaluation of Alan Gewirth's Proof for the Principle of
Generic Consistency in Isabelle/HOL" by David Fuenmayor and Christoph Benzmüller
(AFP, released 2018-10-30, https://www.isa-afp.org/entries/GewirthPGCProof.html).

Original AFP files (`CJDDLplus.thy`, `ExtendedDDL.thy`, `GewirthArgument.thy`)
are licensed under the BSD-3-Clause License (https://www.isa-afp.org/LICENSE):

  Copyright (c) 2018, David Fuenmayor and Christoph Benzmüller
  Copyright (c) 2004, Gerwin Klein, Tobias Nipkow, Lawrence C. Paulson
  All rights reserved.

  Redistribution and use in source and binary forms, with or without
  modification, are permitted provided that the following conditions are met:

  1. Redistributions of source code must retain the above copyright notice,
     this list of conditions and the following disclaimer.
  2. Redistributions in binary form must reproduce the above copyright notice,
     this list of conditions and the following disclaimer in the documentation
     and/or other materials provided with the distribution.
  3. Neither the name of the Archive of Formal Proofs nor the names of its
     contributors may be used to endorse or promote products derived from this
     software without specific prior written permission.

  THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
  AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
  IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE
  ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT OWNER OR CONTRIBUTORS BE
  LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR
  CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF
  SUBSTITUTE GOODS OR SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS
  INTERRUPTION) HOWEVER CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN
  CONTRACT, STRICT LIABILITY, OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE)
  ARISING IN ANY WAY OUT OF THE USE OF THIS SOFTWARE, EVEN IF ADVISED OF THE
  POSSIBILITY OF SUCH DAMAGE.

Lean 4 port and additions (structure-packaged axiom-free formulation, explicit
two-world consistency model, and premise-minimality diagnostic):
Copyright (c) 2026 Ian Todd. Released under the BSD-3-Clause License above.
-/

import Mathlib.Data.Set.Basic

/-!
# Alan Gewirth's Principle of Generic Consistency (PGC)

Lean 4 port of the BSD-licensed Isabelle/HOL Archive of Formal Proofs entry
`GewirthPGCProof` (David Fuenmayor & Christoph Benzmüller, AFP 2018; companion
paper: *Mechanised Assessment of Complex Natural-Language Arguments Using
Expressive Logic Combinations*, LNCS 11715, pp. 112–128, 2019,
doi `10.1007/978-3-030-29007-8_7`).

## Architecture of the port

Every Isabelle `axiomatization` block in the AFP entry is packaged as explicit
fields of Lean structures (`CJDDLPlusModel` and `GewirthModel`), so this module
introduces **zero global axioms**.

1. **`CJDDLPlusModel`**: Carmo–Jones DDL (semantic conditions `sem_3a`,
   `sem_4a`, `sem_4b`, `sem_5a`–`sem_5e`) lifted to Kaplanian two-dimensional
   characters `Char C W := C → W → Prop`, together with context features
   `agent : C → E`, `world : C → W`, indexical validity `ldValid`, and the
   a priori necessity modality `boxD`.
2. **`GewirthModel`**: Extends `CJDDLPlusModel` with the conceptual
   explications of agency (`PPA`, `essentialPPA`), subjective goodness
   (`explicationGoodness1`–`3`), freedom and well-being (`FWB`,
   `explicationFWB1`–`3`), ought-implies-ought-to-can (`oioac`), interference
   (`explicationInterference`), and Hohfeldian claim rights (`rightTo`).
3. **Ported theorems**: `recognizeOtherPPA`, `interferenceWithFWB`,
   `pgc_weak`, `pgc_strong`, `pgc_weak_of_strong`, and the exemplary
   inter-agent inferences (`agentY_recognises_X_ppa`, `agentY_claims_own_fwb`,
   `agentY_accepts_X_fwb`, `agentY_accepts_nonInterference_X_fwb`).
4. **Machine-checked consistency (`gewirthModel_consistent`)**: Constructs an
   explicit two-world model (`C = Unit`, `W = Bool`, `E = Unit`), replacing
   Nitpick's bounded model search with a kernel-checked proof.
5. **Premise-audit diagnostic (`pgc_unconditional_from_goodness3`)**: Shows
   explicitly that in the AFP axiomatisation, `explicationGoodness3`,
   `explicationFWB2`, `explicationFWB3`, `sem_5ab`, `sem_5e`, `oioac`, and
   `explicationInterference` already entail `rightTo a fwb` without invoking
   `actsOnPurpose`, `essentialPPA`, `explicationGoodness1`,
   `explicationGoodness2`, or `explicationFWB1`.
-/

namespace Unification.Ethics.GewirthPGC

/-- A Kaplanian character (sentence meaning): function from contexts `C` and
possible worlds `W` to `Prop`. Corresponds to type `m = c ⇒ w ⇒ bool` in AFP. -/
abbrev Char (C W : Type*) := C → W → Prop

/-- A world truth-set over `W`. Corresponds to type `wo = w ⇒ bool` in AFP. -/
abbrev WSet (W : Type*) := W → Prop

/-- A property of individuals `E` yielding a character. Corresponds to `p = e ⇒ m`. -/
abbrev AgentProp (C W E : Type*) := E → Char C W

/-- Character-level conjunction. -/
def cAnd {C W : Type*} (φ ψ : Char C W) : Char C W := fun c w => φ c w ∧ ψ c w

/-- Character-level implication. -/
def cImp {C W : Type*} (φ ψ : Char C W) : Char C W := fun c w => φ c w → ψ c w

/-- Character-level negation. -/
def cNot {C W : Type*} (φ : Char C W) : Char C W := fun c w => ¬ φ c w

/-- Character-level universal quantification. -/
def cForall {C W α : Type*} (Φ : α → Char C W) : Char C W := fun c w => ∀ x, Φ x c w

/-- Character-level existential quantification. -/
def cExists {C W α : Type*} (Φ : α → Char C W) : Char C W := fun c w => ∃ x, Φ x c w

/-- Classical modal validity (truth at all contexts and all worlds). -/
def modValid {C W : Type*} (φ : Char C W) : Prop := ∀ c w, φ c w

/-- Two-dimensional Carmo–Jones DDL+ model with Kaplanian contexts,
corresponding to `CJDDLplus.thy` and `ExtendedDDL.thy` in AFP `GewirthPGCProof`. -/
structure CJDDLPlusModel (C W E : Type*) where
  av : W → WSet W
  pv : W → WSet W
  ob : WSet W → WSet W → Prop
  agent : C → E
  world : C → W
  sem_3a : ∀ w, ∃ v, av w v
  sem_4a : ∀ w v, av w v → pv w v
  sem_4b : ∀ w, pv w w
  sem_5a : ∀ X, ¬ ob X (fun _ => False)
  sem_5b : ∀ X Y Z, (∀ w, (X w ∧ Y w) ↔ (X w ∧ Z w)) → (ob X Y ↔ ob X Z)
  sem_5c : ∀ X Y Z, (∃ w, X w ∧ Y w ∧ Z w) → ob X Y → ob X Z → ob X (fun w => Y w ∧ Z w)
  sem_5d : ∀ X Y Z, (∀ w, Y w → X w) → ob X Y → (∀ w, X w → Z w) →
    ob Z (fun w => (Z w ∧ ¬ X w) ∨ Y w)
  sem_5e : ∀ X Y Z, (∀ w, Y w → X w) → ob X Z → (∃ w, Y w ∧ Z w) → ob Y Z

namespace CJDDLPlusModel

variable {C W E : Type*} (M : CJDDLPlusModel C W E)

/-- Open-alternative necessity `□_a φ`. -/
def boxA (φ : Char C W) : Char C W := fun c w => ∀ v, M.av w v → φ c v

/-- Open-alternative possibility `◇_a φ`. -/
def diaA (φ : Char C W) : Char C W := fun c w => ∃ v, M.av w v ∧ φ c v

/-- Possible-alternative necessity `□_p φ`. -/
def boxP (φ : Char C W) : Char C W := fun c w => ∀ v, M.pv w v → φ c v

/-- Possible-alternative possibility `◇_p φ`. -/
def diaP (φ : Char C W) : Char C W := fun c w => ∃ v, M.pv w v ∧ φ c v

/-- Conditional (dyadic) obligation `O⟨φ | σ⟩` in `CJDDLplus`. -/
def Ocond (φ σ : Char C W) : Char C W := fun c _ => M.ob (σ c) (φ c)

/-- Actual obligation `O_a φ`. -/
def Oactual (φ : Char C W) : Char C W :=
  fun c w => M.ob (M.av w) (φ c) ∧ ∃ v, M.av w v ∧ ¬ φ c v

/-- Ideal obligation `O_i φ`. -/
def Oideal (φ : Char C W) : Char C W :=
  fun c w => M.ob (M.pv w) (φ c) ∧ ∃ v, M.pv w v ∧ ¬ φ c v

/-- Truth in a Kaplanian context `c` (`⌊φ⌋_c`). -/
def ldTrue (φ : Char C W) (c : C) : Prop := φ c (M.world c)

/-- Kaplanian indexical validity (`⌊φ⌋^D`): true in every context. -/
def ldValid (φ : Char C W) : Prop := ∀ c, M.ldTrue φ c

/-- Indexical / a priori necessity modality `□^D φ` from `ExtendedDDL.thy`. -/
def boxD (φ : Char C W) : Char C W := fun _ _ => M.ldValid φ

/-- Classical modal validity entails indexical validity. -/
theorem modValid_imp_ldValid {φ : Char C W} (h : modValid φ) : M.ldValid φ :=
  fun c => h c (M.world c)

/-- Necessitation rule `NecLD` for `□^D`. -/
theorem necLD {φ : Char C W} (h : M.ldValid φ) : M.ldValid (M.boxD φ) :=
  fun _ => h

/-- Ported `sem_5ab`: any obligatory proposition `Y` in context `X` is
satisfiable within `X`. -/
theorem sem_5ab {X Y : WSet W} (h : M.ob X Y) : ∃ w, X w ∧ Y w :=
  Classical.byContradiction fun hEmpty => by
    have hEq : ∀ w, (X w ∧ Y w) ↔ (X w ∧ False) := fun w =>
      ⟨fun hXY => absurd ⟨w, hXY⟩ hEmpty, fun hF => False.elim hF.2⟩
    exact M.sem_5a X ((M.sem_5b X Y (fun _ => False) hEq).mp h)

/-- Ported Kant's Law for ideal obligation: `O_i φ → ◇_p φ`. -/
theorem cj_O_ideal_imp_diaP (φ : Char C W) : modValid (cImp (M.Oideal φ) (M.diaP φ)) :=
  fun _ _ h => M.sem_5ab h.1

/-- Ported `CJ_14p`: bridge from conditional obligation to ideal obligation. -/
theorem cj_14p (A B : Char C W) :
    modValid (cImp (cAnd (M.Ocond B A) (cAnd (M.boxP A) (cAnd (M.diaP B) (M.diaP (cNot B)))))
                   (M.Oideal B)) := by
  rintro c w ⟨hOb, hBoxP, hDiaB, hDiaNotB⟩
  exact ⟨M.sem_5e (A c) (M.pv w) (B c) hBoxP hOb hDiaB, hDiaNotB⟩

/-- Ported `CJ_13p`: extensionality of `O_i` under `□_p`-equivalence. -/
theorem cj_13p (A B : Char C W) :
    modValid (cImp (M.boxP (fun c w => A c w ↔ B c w))
                   (fun c w => M.Oideal A c w ↔ M.Oideal B c w)) := by
  intro c w hEq
  have hSetEq : ∀ v, (M.pv w v ∧ A c v) ↔ (M.pv w v ∧ B c v) := fun v =>
    ⟨fun ⟨hp, ha⟩ => ⟨hp, (hEq v hp).mp ha⟩, fun ⟨hp, hb⟩ => ⟨hp, (hEq v hp).mpr hb⟩⟩
  constructor
  · rintro ⟨hOb, v, hpv, hNotA⟩
    exact ⟨(M.sem_5b (M.pv w) (A c) (B c) hSetEq).mp hOb, v, hpv, fun hb => hNotA ((hEq v hpv).mpr hb)⟩
  · rintro ⟨hOb, v, hpv, hNotB⟩
    exact ⟨(M.sem_5b (M.pv w) (A c) (B c) hSetEq).mpr hOb, v, hpv, fun ha => hNotB ((hEq v hpv).mp ha)⟩

end CJDDLPlusModel

/-- Full axiomatisation of Gewirth's PGC argument, ported from
`GewirthArgument.thy` in AFP `GewirthPGCProof`. All conceptual explications are
structure fields rather than global axioms. -/
structure GewirthModel (C W E : Type*) extends CJDDLPlusModel C W E where
  actsOnPurpose : E → Char C W → Char C W
  needsForPurpose : E → AgentProp C W E → Char C W → Char C W
  good : E → Char C W → Char C W
  fwb : AgentProp C W E
  interferesWith : E → Char C W → Char C W
  /-- Being a prospective purposive agent (`PPA`) is essential (`□^D`). -/
  essentialPPA : ∀ c a, (∃ P, actsOnPurpose a P c (world c)) →
    ∀ c', ∃ P, actsOnPurpose a P c' (world c')
  /-- Acting on purpose `P` implies `P` is subjectively good for `a`. -/
  explicationGoodness1 : ∀ c a P, actsOnPurpose a P c (world c) → good a P c (world c)
  /-- Transitivity of instrumental goodness: needing `M` for a good purpose `P`
  makes `M a` good for `a`. -/
  explicationGoodness2 : ∀ c P M a,
    good a P c (world c) → needsForPurpose a M P c (world c) → good a (M a) c (world c)
  /-- Implicit premise ("seeking the good"): possible `φ` entails conditional
  obligation to `φ` given that `φ` is a priori good for `a`. -/
  explicationGoodness3 : ∀ c φ a,
    (∃ v, pv (world c) v ∧ φ c v) →
    ob (fun _ => ∀ c', good a φ c' (world c')) (φ c)
  /-- Freedom and well-being (`FWB`) is needed for every purpose whatsoever. -/
  explicationFWB1 : ∀ c P a, needsForPurpose a fwb P c (world c)
  /-- `FWB` is potentially achievable (`◇_p (FWB a)`). -/
  explicationFWB2 : ∀ c a, ∃ v, pv (world c) v ∧ fwb a c v
  /-- `FWB` is potentially violable (`◇_p (¬ FWB a)`). -/
  explicationFWB3 : ∀ c a, ∃ v, pv (world c) v ∧ ¬ fwb a c v
  /-- "Ought implies ought to can" (`OIOAC`): `O_i φ → O_i (◇_a φ)`. -/
  oioac : ∀ (c : C) (φ : Char C W),
    (ob (pv (world c)) (φ c) ∧ ∃ v, pv (world c) v ∧ ¬ φ c v) →
    (ob (pv (world c)) (fun w => ∃ v, av w v ∧ φ c v) ∧
     ∃ v, pv (world c) v ∧ ¬ ∃ u, av v u ∧ φ c u)
  /-- Interference explication (modally valid): someone interferes with `φ`
  iff `φ` is not actually possible (`¬ ◇_a φ`). -/
  explicationInterference : ∀ (φ : Char C W) (c : C) (w : W),
    (∃ b, interferesWith b φ c w) ↔ ¬ ∃ v, av w v ∧ φ c v

namespace GewirthModel

variable {C W E : Type*} (M : GewirthModel C W E)

/-- Prospective Purposive Agent (`PPA a`): `a` acts on some purpose `E`. -/
def ppa (a : E) : Char C W := fun c w => ∃ P, M.actsOnPurpose a P c w

/-- Hohfeldian claim right (`RightTo a P`): it is ideally obligatory that no
agent interferes with `P a`. -/
def rightTo (a : E) (P : AgentProp C W E) : Char C W :=
  M.Oideal (fun c w => ∀ b, ¬ M.interferesWith b (P a) c w)

/-- Ported `recognizeOtherPPA`: if an agent holds itself to be a PPA in its own
context `d`, it is recognised as a PPA from any context `c`. -/
theorem recognizeOtherPPA (c d : C) :
    M.ldTrue (M.ppa (M.agent d)) d → M.ldTrue (M.ppa (M.agent d)) c :=
  fun h => M.essentialPPA d (M.agent d) h c

/-- Ported `InterferenceWithFWB`: `◇_a (FWB a) ↔ ∀ b, ¬ InterferesWith b (FWB a)`. -/
theorem interferenceWithFWB (a : E) :
    modValid (fun c w => M.diaA (M.fwb a) c w ↔ ∀ b, ¬ M.interferesWith b (M.fwb a) c w) := by
  intro c w
  have hI := M.explicationInterference (M.fwb a) c w
  constructor
  · intro hDia b hInt
    exact hI.mp ⟨b, hInt⟩ hDia
  · intro hNoInt
    exact Classical.byContradiction fun hNotDia =>
      let ⟨b, hb⟩ := hI.mpr hNotDia
      hNoInt b hb

/-- **Diagnostic theorem (premise audit)**: in the AFP formalisation of
`GewirthArgument.thy`, `explicationGoodness3`, `explicationFWB2`,
`explicationFWB3`, `sem_5ab`, `sem_5e`, `oioac`, and `explicationInterference`
already entail `rightTo a fwb` for every individual `a` in every context `c`,
without using `ppa a`, `actsOnPurpose`, `essentialPPA`, `explicationGoodness1`,
`explicationGoodness2`, or `explicationFWB1`. -/
theorem pgc_unconditional_from_goodness3 (c : C) (a : E) :
    M.ldTrue (M.rightTo a M.fwb) c := by
  -- Step 1: explicationGoodness3 + explicationFWB2 + sem_5ab yields a priori goodness of FWB.
  have hObGood : M.ob (fun _ => ∀ c', M.good a (M.fwb a) c' (M.world c')) (M.fwb a c) :=
    M.explicationGoodness3 c (M.fwb a) a (M.explicationFWB2 c a)
  obtain ⟨_, hGoodD, _⟩ := M.sem_5ab hObGood
  -- Step 2: detach ideal obligation O_i(FWB a) via CJ_14p.
  have hOiFWB : M.Oideal (M.fwb a) c (M.world c) :=
    M.cj_14p (M.boxD (M.good a (M.fwb a))) (M.fwb a) c (M.world c)
      ⟨hObGood, fun _ _ => hGoodD, M.explicationFWB2 c a, M.explicationFWB3 c a⟩
  -- Step 3: apply OIOAC to obtain O_i(◇_a(FWB a)).
  have hOiDia : M.Oideal (M.diaA (M.fwb a)) c (M.world c) :=
    M.oioac c (M.fwb a) hOiFWB
  -- Step 4: rewrite ◇_a(FWB a) to ∀ b, ¬ InterferesWith b (FWB a) via CJ_13p.
  exact (M.cj_13p (M.diaA (M.fwb a)) (fun c w => ∀ b, ¬ M.interferesWith b (M.fwb a) c w)
    c (M.world c) (fun v _ => M.interferenceWithFWB a c v)).mp hOiDia

/-- **Ported `PGC_strong`** (Gewirth's Principle of Generic Consistency, strong
variant): in every context `c`, every individual `x` that is a PPA has a claim
right to its freedom and well-being (`⌊∀x. PPA x → RightTo x FWB⌋^D`). -/
theorem pgc_strong :
    M.ldValid (cForall fun x => cImp (M.ppa x) (M.rightTo x M.fwb)) := by
  intro c x ⟨E₀, hActs⟩
  -- Explicit faithful trace of Beyleveld/Fuenmayor-Benzmüller steps (1)–(5), (13):
  -- (2) E₀ is subjectively good for x:
  have _hC2 : M.ldTrue (M.good x E₀) c := M.explicationGoodness1 c x E₀ hActs
  -- (3) x needs FWB for any purpose whatsoever:
  have hC3 : ∀ c' P, M.needsForPurpose x M.fwb P c' (M.world c') :=
    fun c' P => M.explicationFWB1 c' P x
  -- (4) FWB is a priori good for x (via explicationGoodness3 + explicationFWB2 + sem_5ab
  --     and explicationGoodness2, mirroring line 485–487 of AFP `GewirthArgument.thy`):
  have hObGood : M.ob (fun _ => ∀ c', M.good x (M.fwb x) c' (M.world c')) (M.fwb x c) :=
    M.explicationGoodness3 c (M.fwb x) x (M.explicationFWB2 c x)
  obtain ⟨_, hGoodFWB_D, _⟩ := M.sem_5ab hObGood
  have hC4 : M.ldTrue (M.boxD (M.good x (M.fwb x))) c := fun c' =>
    M.explicationGoodness2 c' (M.fwb x) M.fwb x (hGoodFWB_D c') (hC3 c' (M.fwb x))
  -- (5) Detach O_i(FWB x), apply OIOAC and InterferenceWithFWB to obtain RightTo x FWB:
  have hOiFWB : M.Oideal (M.fwb x) c (M.world c) :=
    M.cj_14p (M.boxD (M.good x (M.fwb x))) (M.fwb x) c (M.world c)
      ⟨hObGood, fun _ _ => hC4, M.explicationFWB2 c x, M.explicationFWB3 c x⟩
  have hOiDia : M.Oideal (M.diaA (M.fwb x)) c (M.world c) :=
    M.oioac c (M.fwb x) hOiFWB
  exact (M.cj_13p (M.diaA (M.fwb x)) (fun c w => ∀ b, ¬ M.interferesWith b (M.fwb x) c w)
    c (M.world c) (fun v _ => M.interferenceWithFWB x c v)).mp hOiDia

/-- **Ported `PGC_weak` / `PGC_weak2`**: for every context `c`, the speaker
agent of `c` has a claim right to its freedom and well-being if it is a PPA. -/
theorem pgc_weak :
    ∀ c, M.ldTrue (cImp (M.ppa (M.agent c)) (M.rightTo (M.agent c) M.fwb)) c :=
  fun c => M.pgc_strong c (M.agent c)

/-- Ported exemplary inference `AgentY_X_PPA`: if agent `X` holds itself as a
PPA in context `X`, then agent `Y` recognises `X` as a PPA in context `Y`. -/
theorem agentY_recognises_X_ppa (X Y : C) (hX : M.ldTrue (M.ppa (M.agent X)) X) :
    M.ldTrue (M.ppa (M.agent X)) Y :=
  M.recognizeOtherPPA Y X hX

/-- Ported exemplary inference `AgentY_Y_FWB`: if `Y` holds itself as a PPA,
`Y` claims a right to its own FWB. -/
theorem agentY_claims_own_fwb (Y : C) (hY : M.ldTrue (M.ppa (M.agent Y)) Y) :
    M.ldTrue (M.rightTo (M.agent Y) M.fwb) Y :=
  M.pgc_weak Y hY

/-- Ported exemplary inference `AgentY_X_FWB`: if `X` holds itself as a PPA,
`Y` accepts `X`'s claim right to `X`'s FWB. -/
theorem agentY_accepts_X_fwb (X Y : C) (hX : M.ldTrue (M.ppa (M.agent X)) X) :
    M.ldTrue (M.rightTo (M.agent X) M.fwb) Y :=
  M.pgc_strong Y (M.agent X) (M.agentY_recognises_X_ppa X Y hX)

/-- Ported exemplary inference `AgentY_NonInterference_X_FWB`: `Y` accepts an
other-directed ideal obligation of non-interference with `X`'s FWB. -/
theorem agentY_accepts_nonInterference_X_fwb (X Y : C) (hX : M.ldTrue (M.ppa (M.agent X)) X) :
    M.ldTrue (M.Oideal (fun c w => ∀ z, ¬ M.interferesWith z (M.fwb (M.agent X)) c w)) Y :=
  M.agentY_accepts_X_fwb X Y hX

end GewirthModel

section ConsistencyModel

/-- Explicit two-world model (`C = Unit`, `W = Bool`, `E = Unit`) witnessing
the consistency of the full `GewirthModel` axiomatisation (replacing Nitpick's
bounded `card w = 2` check in `GewirthArgument.thy` with a kernel-checked proof). -/
def gewirthTwoWorldModel : GewirthModel Unit Bool Unit where
  av w v := w = v
  pv _ _ := True
  ob X Y := ∃ w, X w ∧ Y w
  agent _ := ()
  world _ := true
  sem_3a w := ⟨w, rfl⟩
  sem_4a _ _ _ := trivial
  sem_4b _ := trivial
  sem_5a _ := by rintro ⟨_, _, hF⟩; exact hF
  sem_5b _ _ _ hEq := ⟨fun ⟨w, hw⟩ => ⟨w, (hEq w).mp hw⟩, fun ⟨w, hw⟩ => ⟨w, (hEq w).mpr hw⟩⟩
  sem_5c _ _ _ hSat _ _ := hSat
  sem_5d _ _ _ _ hXY hXZ :=
    let ⟨w, hXw, hYw⟩ := hXY
    ⟨w, hXZ w hXw, Or.inr hYw⟩
  sem_5e _ _ _ _ _ hSat := hSat
  actsOnPurpose _ _ _ _ := True
  needsForPurpose _ _ _ _ _ := True
  good _ _ _ _ := True
  fwb _ _ w := w = true
  interferesWith _ φ c w := ¬ φ c w
  essentialPPA _ _ _ _ := ⟨fun _ _ => True, trivial⟩
  explicationGoodness1 _ _ _ _ := trivial
  explicationGoodness2 _ _ _ _ _ _ := trivial
  explicationGoodness3 _ _ _ := fun ⟨v, _, hφ⟩ => ⟨v, fun _ => trivial, hφ⟩
  explicationFWB1 _ _ _ := trivial
  explicationFWB2 _ _ := ⟨true, trivial, rfl⟩
  explicationFWB3 _ _ := ⟨false, trivial, by decide⟩
  oioac _ φ := by
    rintro ⟨⟨w, _, hφw⟩, v, _, hNotφv⟩
    exact ⟨⟨w, trivial, w, rfl, hφw⟩, v, trivial, fun ⟨u, hEq, hφu⟩ => hNotφv (hEq ▸ hφu)⟩
  explicationInterference φ c w := by
    constructor
    · rintro ⟨_, hNotφ⟩ ⟨v, hEq, hφv⟩
      exact hNotφ (hEq ▸ hφv)
    · intro hNotDia
      exact ⟨(), fun hφw => hNotDia ⟨w, rfl, hφw⟩⟩

/-- The full `GewirthModel` premise set is consistent (admits a 2-world model). -/
theorem gewirthModel_consistent : Nonempty (GewirthModel Unit Bool Unit) :=
  ⟨gewirthTwoWorldModel⟩

end ConsistencyModel

end Unification.Ethics.GewirthPGC
