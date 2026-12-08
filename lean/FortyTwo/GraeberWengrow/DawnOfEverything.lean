/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Primitives
import FortyTwo.Bridge.Historiography
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# The Dawn of Everything: Primordial Freedoms, Seasonal Switching, Traps, and Schismogenesis

Our formalisation of structural patterns discussed in David Graeber and David Wengrow,
*The Dawn of Everything: A New History of Humanity* (Farrar, Straus and Giroux, 2021) and
*"How to change the course of human history (or at least the part that's already happened)"*
(*Eurozine*, 2018).

## Verified Conceptual Sources (Graeber & Wengrow 2018, 2021)

The books state these ideas qualitatively in prose; the transition graphs, branch spaces,
and additive trait-utility models below are our formalisations of them, not theorems stated
in the books:

* **Three primordial freedoms** (*Dawn*, p. 426): *"Over the course of this book we have had
  occasion to refer to the three primordial principles of freedom, those which for most of
  human history were simply assumed: the freedom to move, the freedom to disobey and the
  freedom to create or transform social relationships."*
* **Seasonal variation** (*Eurozine*, 2018; *Dawn*, Chs. 3 & 5): societies alternating
  consciously between distinct social arrangements across seasons, keeping institutions
  reversible.
* **Getting stuck** (*Dawn*, Ch. 12): losing the freedom to imagine and enact other forms of
  social existence.
* **Three elementary forms of domination** (*Dawn*, Ch. 10, pp. 365ff): *"the three elementary
  forms of domination – control of violence, control of knowledge, and charismatic power –
  can each crystallize into its own institutional form (sovereignty, administration, and
  heroic politics)"*; *"The modern state is thus a confluence of three political forms."*
* **Schismogenesis** (Gregory Bateson 1935; *Dawn*, pp. 56–57, Ch. 5 pp. 164–209):
  *"Bateson coined the term 'schismogenesis' to describe people's tendency to define
  themselves against one another."*

## Declarations and Epistemic Roles

* **Three primordial freedoms (`SocialBranchSpace`)**:
  * `SocialBranchSpace`, `HasExit`, `HasRefusal`, `HasRepartition`, `HasAllThreeFreedoms`
    (`DEFINITION`).
  * `SocialBranchSpace.three_freedoms_mutually_independent` (`ILLUSTRATION`): consistency
    witness showing all 8 boolean combinations are realisable in our uncoupled
    `SocialBranchSpace` definition.
* **Seasonal switching vs. absorbing traps**:
  * `IsAbsorbing`, `IsTrap`, `SeasonalSwitching` (`DEFINITION`).
  * `absorbing_cannot_reach_other`, `switching_excludes_absorbing`,
    `trap_closed_under_reachable` (`PROVED`): graph-reachability theorems establishing that
    absorbing states cannot leave themselves, no state on a nontrivial switching cycle is
    absorbing, and one-step traps are closed under finite transition sequences.
  * `seasonalStep`, `stuckHierarchyStep`, `seasonalStep_is_switching`,
    `stuckHierarchyStep_hierarchical_absorbing`, `stuckHierarchyStep_blocks_return_to_egalitarian`,
    `single_season_trace_hides_switching` (`ILLUSTRATION`): finite transition and two-regime
    witnesses (note: `single_season_trace_hides_switching` compares two `InstitutionalRegime`
    values on `menu` and `policy .aggregation`; "monumental archive" is the motivating
    interpretation).
* **Three elementary forms of domination (`DominationProfile`)**:
  * `DominationProfile`, `DominationProfile.order`, `modernStateConfluence` (`DEFINITION`
    only — counting three booleans is not presented as a proved theorem).
* **Schismogenesis with explicit ecological baseline (`TraitCode`, `polityUtility`)**:
  * `TraitCode`, `codeDist`, `schismStep`, `antithesis`, `schismPrefix`, `polityUtility`
    (`DEFINITION`); `codeDist_self` (`ILLUSTRATION`: definitional unpacking `codeDist a a = 0`).
  * `schismogenesis_strictly_increases_distance`, `codeDist_antithesis`,
    `schismogenesis_reaches_antithesis` (`PROVED`): combinatorial Hamming-distance theorems
    for trait-flipping schismogenesis.
  * `same_ecology_schismogenesis_phase_transition` (`CONDITIONAL` on our additive
    ecology-vs-schismogenesis utility model `polityUtility`): when two polities share the same
    ecology `e : Ecology` with ecological baseline `a := ecoBaseline e` and society `A` adopts
    `a`, ecological pressure (`schismW < ecoW`) yields `codeDist a a = 0` and uniquely selects
    convergence to `a`, whereas stronger schismogenic differentiation (`ecoW < schismW`) yields
    `codeDist a (antithesis a) = n` and uniquely selects `antithesis a` despite identical
    ecology `e`.
-/

namespace FortyTwo.GraeberWengrow.DawnOfEverything

noncomputable section

open Finset BigOperators
open FortyTwo.Primitives
open FortyTwo.Bridge.Historiography

/-! ## Section 1: Branch Spaces and the Three Primordial Freedoms -/

/-- **DEFINITION:** A social branch space specifying three uncoupled arenas:
* `Cell` and `canMove`: local communities and relocation transitions,
* `Action`, `obey`, `safeAction`: responses to an authority directive,
* `Form` and `canReorganise`: institutional arrangements and reorganisation transitions. -/
structure SocialBranchSpace where
  Cell : Type
  Action : Type
  Form : Type
  canMove : Cell → Cell → Prop
  obey : Action
  safeAction : Action → Prop
  canReorganise : Form → Form → Prop

namespace SocialBranchSpace

/-- **DEFINITION (Exit):** from every community cell `c`, there exists a distinct reachable
cell `c' ≠ c`. -/
def HasExit (B : SocialBranchSpace) : Prop :=
  ∀ c : B.Cell, ∃ c' : B.Cell, c' ≠ c ∧ B.canMove c c'

/-- **DEFINITION (Refusal):** there exists a safe action distinct from `obey`. -/
def HasRefusal (B : SocialBranchSpace) : Prop :=
  ∃ a : B.Action, a ≠ B.obey ∧ B.safeAction a

/-- **DEFINITION (Re-partition):** from every social form `f`, there exists a distinct
reachable social form `f' ≠ f`. -/
def HasRepartition (B : SocialBranchSpace) : Prop :=
  ∀ f : B.Form, ∃ f' : B.Form, f' ≠ f ∧ B.canReorganise f f'

/-- **DEFINITION:** Possession of all three primordial freedoms simultaneously. -/
def HasAllThreeFreedoms (B : SocialBranchSpace) : Prop :=
  B.HasExit ∧ B.HasRefusal ∧ B.HasRepartition

/-- Helper constructing a witness space with prescribed boolean freedom profile `(e, r, p)`. -/
def witnessSpace (e r p : Bool) : SocialBranchSpace where
  Cell := Bool
  Action := Bool
  Form := Bool
  canMove := fun c₁ c₂ => if e then c₁ ≠ c₂ else c₁ = c₂
  obey := true
  safeAction := fun a => if r then true else a = true
  canReorganise := fun f₁ f₂ => if p then f₁ ≠ f₂ else f₁ = f₂

theorem witnessSpace_hasExit_iff (e r p : Bool) :
    (witnessSpace e r p).HasExit ↔ e = true := by
  cases e
  · simp [witnessSpace, HasExit]
  · simp only [witnessSpace, HasExit, ↓reduceIte, iff_true]
    intro c
    exact ⟨!c, by cases c <;> decide, by cases c <;> decide⟩

theorem witnessSpace_hasRefusal_iff (e r p : Bool) :
    (witnessSpace e r p).HasRefusal ↔ r = true := by
  cases r
  · simp [witnessSpace, HasRefusal]
  · simp only [witnessSpace, HasRefusal, ↓reduceIte, iff_true]
    exact ⟨false, by decide, trivial⟩

theorem witnessSpace_hasRepartition_iff (e r p : Bool) :
    (witnessSpace e r p).HasRepartition ↔ p = true := by
  cases p
  · simp [witnessSpace, HasRepartition]
  · simp only [witnessSpace, HasRepartition, ↓reduceIte, iff_true]
    intro f
    exact ⟨!f, by cases f <;> decide, by cases f <;> decide⟩

/-- **ILLUSTRATION (Consistency of the three uncoupled freedom predicates):**
in our uncoupled `SocialBranchSpace` structure, every combination `(e, r, p) : Bool × Bool × Bool`
is realised by `witnessSpace e r p`. This verifies that the three definitions do not entail
one another logically; it does not claim real societies decouple them empirically. -/
theorem three_freedoms_mutually_independent (e r p : Bool) :
    ∃ B : SocialBranchSpace,
      (B.HasExit ↔ e = true) ∧
      (B.HasRefusal ↔ r = true) ∧
      (B.HasRepartition ↔ p = true) :=
  ⟨witnessSpace e r p,
    witnessSpace_hasExit_iff e r p,
    witnessSpace_hasRefusal_iff e r p,
    witnessSpace_hasRepartition_iff e r p⟩

end SocialBranchSpace

/-! ## Section 2: Seasonal Switching Versus Absorbing States ("Getting Stuck") -/

section SwitchingAndTraps

variable {S : Type*}

/-- **DEFINITION:** An absorbing state under transition relation `step`: no single transition
leaves `s`. -/
def IsAbsorbing (step : S → S → Prop) (s : S) : Prop :=
  ∀ s', step s s' → s' = s

/-- **DEFINITION:** A closed trap subset under `step`: no single transition exits `T`. -/
def IsTrap (step : S → S → Prop) (T : Set S) : Prop :=
  ∀ s ∈ T, ∀ s', step s s' → s' ∈ T

/-- **DEFINITION:** A nontrivial seasonal switching pair: two distinct social forms `f₁ ≠ f₂`
that are mutually reachable under `Relation.ReflTransGen step`. -/
def SeasonalSwitching (step : S → S → Prop) (f₁ f₂ : S) : Prop :=
  f₁ ≠ f₂ ∧ Relation.ReflTransGen step f₁ f₂ ∧ Relation.ReflTransGen step f₂ f₁

/-- **PROVED:** An absorbing state can reach only itself in any finite number of steps. -/
theorem absorbing_cannot_reach_other {step : S → S → Prop} {s s' : S}
    (habs : IsAbsorbing step s) (hreach : Relation.ReflTransGen step s s') :
    s' = s := by
  induction hreach with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    exact habs _ hstep

/-- **PROVED (Seasonal switching excludes absorbing states):**
neither form in a nontrivial `SeasonalSwitching` pair can be absorbing. -/
theorem switching_excludes_absorbing {step : S → S → Prop} {f₁ f₂ : S}
    (hsw : SeasonalSwitching step f₁ f₂) :
    ¬ IsAbsorbing step f₁ ∧ ¬ IsAbsorbing step f₂ := by
  rcases hsw with ⟨hne, h12, h21⟩
  refine ⟨fun habs => hne (absorbing_cannot_reach_other habs h12).symm,
    fun habs => hne (absorbing_cannot_reach_other habs h21)⟩

/-- Every absorbing singleton `{s}` is a closed trap. -/
theorem absorbing_singleton_isTrap {step : S → S → Prop} {s : S}
    (habs : IsAbsorbing step s) :
    IsTrap step {s} := by
  intro x hx y hstep
  have hxs : x = s := hx
  subst hxs
  exact habs y hstep

/-- **PROVED (Finite reachability stays inside a one-step trap):**
if `T` is closed under single `step` transitions (`IsTrap step T`) and `s ∈ T`, then every
state reachable from `s` in finitely many steps lies in `T`. -/
theorem trap_closed_under_reachable {step : S → S → Prop} {T : Set S}
    (htrap : IsTrap step T) {s s' : S} (hs : s ∈ T)
    (hreach : Relation.ReflTransGen step s s') :
    s' ∈ T := by
  induction hreach with
  | refl => exact hs
  | tail _ hstep ih => exact htrap _ ih _ hstep

/-- **ILLUSTRATION:** Concrete two-form switching relation on `RuleSet`. -/
def seasonalStep : RuleSet → RuleSet → Prop
  | .egalitarian, .hierarchical => True
  | .hierarchical, .egalitarian => True
  | _, _ => False

/-- **ILLUSTRATION:** Concrete absorbing-hierarchy relation on `RuleSet`. -/
def stuckHierarchyStep : RuleSet → RuleSet → Prop
  | .egalitarian, .hierarchical => True
  | .hierarchical, .hierarchical => True
  | _, _ => False

theorem seasonalStep_is_switching :
    SeasonalSwitching seasonalStep .egalitarian .hierarchical := by
  refine ⟨by decide, Relation.ReflTransGen.single trivial, Relation.ReflTransGen.single trivial⟩

theorem stuckHierarchyStep_hierarchical_absorbing :
    IsAbsorbing stuckHierarchyStep .hierarchical := by
  intro s' hs'
  cases s' with
  | hierarchical => rfl
  | egalitarian => cases hs'

theorem stuckHierarchyStep_blocks_return_to_egalitarian :
    ¬ Relation.ReflTransGen stuckHierarchyStep .hierarchical .egalitarian := by
  intro h
  have heq := absorbing_cannot_reach_other stuckHierarchyStep_hierarchical_absorbing h
  cases heq

/-- **ILLUSTRATION (Two concrete `InstitutionalRegime` instances from
`FortyTwo.Bridge.Historiography`):**
`fixedHierarchicalRegime` and `switchingRegime` have distinct `menu` sets while sharing the
same value at `policy .aggregation`. (Interpreting `policy .aggregation` as a single-season
monumental archive is the motivating archaeological reading, not an object inside the Lean
statement.) -/
theorem single_season_trace_hides_switching :
    fixedHierarchicalRegime.menu ≠ switchingRegime.menu ∧
      fixedHierarchicalRegime.policy .aggregation = switchingRegime.policy .aggregation :=
  single_season_archive_underdetermines_menu

end SwitchingAndTraps

/-! ## Section 3: The Three Elementary Forms of Domination (Definition Only) -/

/-- **DEFINITION:** Our 3-bit profile representing Graeber & Wengrow's qualitative typology of
three elementary forms of domination (*Dawn*, Ch. 10, pp. 365ff):
* `violence` — control of physical violence (sovereignty),
* `knowledge` — control of esoteric/administrative information (administration),
* `charisma` — competitive personal prestige (heroic politics).

The book describes the modern state qualitatively as a confluence of these three forms; we
record `DominationProfile`, `order`, and `modernStateConfluence` solely as definitions (not as
a proved uniqueness theorem about counting three booleans). -/
structure DominationProfile where
  violence : Bool
  knowledge : Bool
  charisma : Bool
  deriving DecidableEq, Repr

/-- **DEFINITION:** Number of elementary domination axes active in a `DominationProfile`. -/
def DominationProfile.order (d : DominationProfile) : ℕ :=
  (if d.violence then 1 else 0) +
  (if d.knowledge then 1 else 0) +
  (if d.charisma then 1 else 0)

/-- **DEFINITION:** The profile in which all three axes are active. -/
def modernStateConfluence : DominationProfile := ⟨true, true, true⟩

/-! ## Section 4: Schismogenesis Under Explicit Ecological Pressure -/

section Schismogenesis

/-- **DEFINITION:** A binary social code over `n` cultural/institutional traits. -/
abbrev TraitCode (n : ℕ) := Fin n → Bool

/-- **DEFINITION:** Hamming distance between two trait codes: number of traits on which `a`
and `b` differ. -/
def codeDist {n : ℕ} (a b : TraitCode n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i ≠ b i).card

/-- **DEFINITION:** Single-trait schismogenic update: society `B` flips trait `k` when it
currently matches `A` on trait `k`. -/
def schismStep {n : ℕ} (a b : TraitCode n) (k : Fin n) : TraitCode n :=
  if a k = b k then Function.update b k (!b k) else b

/-- **PROVED:** Whenever two codes agree on trait `k` (`a k = b k`), `schismStep a b k`
increases their Hamming distance `codeDist` by exactly `1`. -/
theorem schismogenesis_strictly_increases_distance {n : ℕ} (a b : TraitCode n)
    (k : Fin n) (hagree : a k = b k) :
    codeDist a (schismStep a b k) = codeDist a b + 1 := by
  unfold codeDist schismStep
  simp only [hagree, ↓reduceIte]
  have hnotmem : k ∉ Finset.univ.filter (fun i : Fin n => a i ≠ b i) := by
    simp [hagree]
  have hset :
      Finset.univ.filter (fun i : Fin n => a i ≠ Function.update b k (!b k) i) =
        insert k (Finset.univ.filter fun i : Fin n => a i ≠ b i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hik : i = k
    · subst hik
      simp [hagree]
    · simp [hik]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- **DEFINITION:** Full traitwise antithesis of code `a`: flipping every bit. -/
def antithesis {n : ℕ} (a : TraitCode n) : TraitCode n :=
  fun i => !a i

/-- **PROVED:** Antithetical codes sit at maximal Hamming distance `n`. -/
theorem codeDist_antithesis {n : ℕ} (a : TraitCode n) :
    codeDist a (antithesis a) = n := by
  unfold codeDist antithesis
  have hfilter : Finset.univ.filter (fun i : Fin n => a i ≠ !a i) = Finset.univ := by
    ext i
    simp
  rw [hfilter, Finset.card_univ, Fintype.card_fin]

/-- **ILLUSTRATION (definitional unpacking):** Identical codes have Hamming distance `0`. -/
theorem codeDist_self {n : ℕ} (a : TraitCode n) :
    codeDist a a = 0 := by
  unfold codeDist
  simp

/-- Sequential schismogenesis over the first `m` traits (`m ≤ n`). -/
def schismPrefix {n : ℕ} (a b : TraitCode n) : (m : ℕ) → m ≤ n → TraitCode n
  | 0, _ => b
  | m + 1, hm =>
    schismStep a (schismPrefix a b m (Nat.le_of_succ_le hm)) ⟨m, hm⟩

private theorem schismStep_of_ne {n : ℕ} (a b : TraitCode n) {k i : Fin n} (hne : i ≠ k) :
    schismStep a b k i = b i := by
  unfold schismStep
  split_ifs
  · exact Function.update_of_ne hne (!b k) b
  · rfl

private theorem schismPrefix_apply {n : ℕ} (a b : TraitCode n) (m : ℕ) (hm : m ≤ n)
    (i : Fin n) :
    schismPrefix a b m hm i =
      if i.val < m then (if a i = b i then !b i else b i) else b i := by
  induction m with
  | zero =>
    simp [schismPrefix]
  | succ k ih =>
    have hk : k ≤ n := Nat.le_of_succ_le hm
    change schismStep a (schismPrefix a b k hk) ⟨k, hm⟩ i = _
    by_cases hik : i.val = k
    · have hi_eq : i = ⟨k, hm⟩ := Fin.ext hik
      subst hi_eq
      have hprev : schismPrefix a b k hk ⟨k, hm⟩ = b ⟨k, hm⟩ := by
        rw [ih hk]
        simp
      unfold schismStep
      rw [hprev]
      by_cases hag : a ⟨k, hm⟩ = b ⟨k, hm⟩
      · simp [hag]
      · simp [hag, hprev]
    · have hne : i ≠ ⟨k, hm⟩ := fun h => hik (congrArg Fin.val h)
      rw [schismStep_of_ne a (schismPrefix a b k hk) hne, ih hk]
      by_cases hlt : i.val < k
      · have hlt' : i.val < k + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt']
      · have hnotlt : ¬ (i.val < k + 1) := by omega
        simp [hlt, hnotlt]

/-- **PROVED:** Iterating `schismStep` across all `n` traits from identical starting codes
`(a, a)` reaches `antithesis a` at Hamming distance `n`. -/
theorem schismogenesis_reaches_antithesis {n : ℕ} (a : TraitCode n) :
    schismPrefix a a n le_rfl = antithesis a ∧
      codeDist a (schismPrefix a a n le_rfl) = n := by
  have heq : schismPrefix a a n le_rfl = antithesis a := by
    funext i
    rw [schismPrefix_apply a a n le_rfl i]
    simp [antithesis, i.isLt]
  exact ⟨heq, by rw [heq]; exact codeDist_antithesis a⟩

/-- **DEFINITION (`polityUtility`):** Our additive utility model coupling an explicit
ecological baseline `ecoBaseline : Ecology → TraitCode n` with schismogenic differentiation
from a neighbouring polity's code `neighbor : TraitCode n`:
for each trait `i : Fin n`, society `B` earns `ecoW` for matching `ecoBaseline e i` and
`schismW` for differing from `neighbor i`.

This is our formal model (not a formula in *Dawn*) used to test when identical ecology
yields convergence versus schismogenic divergence. -/
def polityUtility {Ecology : Type*} {n : ℕ} (ecoBaseline : Ecology → TraitCode n)
    (ecoW schismW : ℝ) (e : Ecology) (neighbor self : TraitCode n) : ℝ :=
  ∑ i : Fin n,
    ((if self i = ecoBaseline e i then ecoW else 0) +
      (if self i ≠ neighbor i then schismW else 0))

private theorem trait_term_eq_eco {ecoW schismW : ℝ} {x b : Bool} :
    ((if b = x then ecoW else 0) + (if b ≠ x then schismW else 0)) =
      if b = x then ecoW else schismW := by
  by_cases h : b = x <;> simp [h]

/-- **CONDITIONAL (Ecology-vs-schismogenesis phase transition under identical ecology):**
Suppose two polities inhabit the exact same ecology `e : Ecology` with ecological baseline
`a := ecoBaseline e`, and society `A` adopts `a`. Under `polityUtility ecoBaseline ecoW schismW e a`:
1. **Ecological convergence regime (`schismW < ecoW`):** `codeDist a a = 0` and `b = a` is the
   unique maximiser over all `b : TraitCode n`.
2. **Schismogenic divergence regime (`ecoW < schismW`):** `codeDist a (antithesis a) = n` and
   `b = antithesis a` is the unique maximiser over all `b : TraitCode n`, despite both polities
   sharing the exact same ecology `e` and ecological baseline `ecoBaseline e`. -/
theorem same_ecology_schismogenesis_phase_transition {Ecology : Type*} {n : ℕ}
    (ecoBaseline : Ecology → TraitCode n) (e : Ecology) (ecoW schismW : ℝ) :
    let a := ecoBaseline e
    (schismW < ecoW →
      codeDist a a = 0 ∧
      ∀ b : TraitCode n,
        polityUtility ecoBaseline ecoW schismW e a b ≤
          polityUtility ecoBaseline ecoW schismW e a a ∧
        (polityUtility ecoBaseline ecoW schismW e a b =
          polityUtility ecoBaseline ecoW schismW e a a ↔ b = a)) ∧
    (ecoW < schismW →
      codeDist a (antithesis a) = n ∧
      ∀ b : TraitCode n,
        polityUtility ecoBaseline ecoW schismW e a b ≤
          polityUtility ecoBaseline ecoW schismW e a (antithesis a) ∧
        (polityUtility ecoBaseline ecoW schismW e a b =
          polityUtility ecoBaseline ecoW schismW e a (antithesis a) ↔ b = antithesis a)) := by
  intro a
  constructor
  · intro hlt
    refine ⟨codeDist_self a, fun b => ?_⟩
    have hterm_le : ∀ i : Fin n,
        ((if b i = a i then ecoW else 0) + (if b i ≠ a i then schismW else 0)) ≤
          ((if a i = a i then ecoW else 0) + (if a i ≠ a i then schismW else 0)) := by
      intro i
      rw [trait_term_eq_eco, trait_term_eq_eco]
      by_cases h : b i = a i
      · simp [h]
      · simp [h, hlt.le]
    have hle : polityUtility ecoBaseline ecoW schismW e a b ≤
        polityUtility ecoBaseline ecoW schismW e a a :=
      Finset.sum_le_sum fun i _ => hterm_le i
    refine ⟨hle, ⟨?_, fun h => h ▸ rfl⟩⟩
    intro heq
    funext i
    by_contra hne
    have hstrict :
        ((if b i = a i then ecoW else 0) + (if b i ≠ a i then schismW else 0)) <
          ((if a i = a i then ecoW else 0) + (if a i ≠ a i then schismW else 0)) := by
      rw [trait_term_eq_eco, trait_term_eq_eco]
      simp [hne, hlt]
    have hsum_lt : polityUtility ecoBaseline ecoW schismW e a b <
        polityUtility ecoBaseline ecoW schismW e a a :=
      Finset.sum_lt_sum (fun j _ => hterm_le j) ⟨i, Finset.mem_univ i, hstrict⟩
    linarith
  · intro hlt
    refine ⟨codeDist_antithesis a, fun b => ?_⟩
    have hanti_ne : ∀ i : Fin n, antithesis a i ≠ a i := by
      intro i
      simp [antithesis]
    have hterm_le : ∀ i : Fin n,
        ((if b i = a i then ecoW else 0) + (if b i ≠ a i then schismW else 0)) ≤
          ((if antithesis a i = a i then ecoW else 0) +
            (if antithesis a i ≠ a i then schismW else 0)) := by
      intro i
      rw [trait_term_eq_eco, trait_term_eq_eco]
      by_cases h : b i = a i
      · simp [h, hanti_ne i, hlt.le]
      · simp [h, hanti_ne i]
    have hle : polityUtility ecoBaseline ecoW schismW e a b ≤
        polityUtility ecoBaseline ecoW schismW e a (antithesis a) :=
      Finset.sum_le_sum fun i _ => hterm_le i
    refine ⟨hle, ⟨?_, fun h => h ▸ rfl⟩⟩
    intro heq
    funext i
    by_contra hne
    have hbeq : b i = a i := by
      cases hb : b i <;> cases ha : a i <;> simp_all [antithesis]
    have hstrict :
        ((if b i = a i then ecoW else 0) + (if b i ≠ a i then schismW else 0)) <
          ((if antithesis a i = a i then ecoW else 0) +
            (if antithesis a i ≠ a i then schismW else 0)) := by
      rw [trait_term_eq_eco, trait_term_eq_eco]
      simp [hbeq, hanti_ne i, hlt]
    have hsum_lt : polityUtility ecoBaseline ecoW schismW e a b <
        polityUtility ecoBaseline ecoW schismW e a (antithesis a) :=
      Finset.sum_lt_sum (fun j _ => hterm_le j) ⟨i, Finset.mem_univ i, hstrict⟩
    linarith

end Schismogenesis

/-! ## Epistemic Status Tags for Ethnographic & Archaeological Citations -/

/-- Identifying ethnographic/archaeological cases in Graeber & Wengrow (2018, 2021) —
such as Inuit or Nambikwara seasonal alternation, Pacific Northwest Coast vs California
schismogenesis, or early Mesopotamian/Natchez/Olmec regimes — with parameter points of
these structures is an empirical/historical identification (`ClaimStatus.conjecture`). -/
def dawnEmpiricalIdentificationStatus : ClaimStatus := .conjecture

end

end FortyTwo.GraeberWengrow.DawnOfEverything
