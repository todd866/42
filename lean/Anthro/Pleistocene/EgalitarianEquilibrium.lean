/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.Power.ReverseDominance
import Anthro.States.FlatPower
import Unification.Engine.GameChoice
import Mathlib.Tactic

/-!
# Egalitarianism as One Equilibrium (Not a Universal Default)

Formalises the reverse-dominance equilibrium structure in M. Singh & L. Glowacki (2022), "Human
social organization during the Late Pleistocene: Beyond the nomadic-egalitarian model", *Evolution
and Human Behavior* 43(5): 418–431, doi `10.1016/j.evolhumbehav.2022.07.003`, building directly on
`Anthro.Power.ReverseDominance` (cf. C. Boehm 1993, doi `10.1086/204166`; C. Boehm 1999,
*Hierarchy in the Forest: The Evolution of Egalitarian Behavior*, Harvard University Press,
doi `10.4159/9780674028449`), `Anthro.States.FlatPower`, and `Unification.Engine.GameChoice`.

## Ontology of agents

Persons act; societies are never agents. The two-stage sequential game is played between one
aspiring dominant (choosing `tryDom : Bool`) and `n` subordinates (choosing whether to join a
suppressing coalition of size `k ≤ n`).

## Main results

* `egalitarian_eq_iff` & `exists_egalitarian_eq_iff` (`PROVED`): an egalitarian equilibrium
  `(tryDom = false, k)` exists iff `kmin ≤ n` and `c ≤ g`, and necessarily requires an actively
  maintained minimal winning coalition `k = kmin` (never `k = 0`).
* `hierarchical_eq_zero_of_kmin_ge_two` (`PROVED`): whenever `kmin ≥ 2`, the unopposed
  hierarchical profile `(tryDom = true, k = 0)` is also a sequential equilibrium.
* `coexistence_of_params` (`PROVED`) & `coexistence_witness` (`ILLUSTRATION`): egalitarianism and
  hierarchy coexist as sequential equilibria for the exact same person-level game parameters
  whenever `2 ≤ kmin ≤ n` and `c ≤ g` (illustrated by `coexistenceParams` with `kmin = 3`).
* `coexistence_iff_of_strict_gain` (`PROVED`): when preventing domination strictly beats joining
  cost (`c < g`), egalitarian and hierarchical equilibria coexist iff `2 ≤ kmin ≤ n`.
* `hierarchy_only_when_sanction_costly` (`PROVED`): with `E ≥ 0` and `e, c, G, P > 0`, when
  `g < c` (sanctioning costs exceed the loss from being dominated), no egalitarian equilibrium
  exists while `(true, 0)` remains a hierarchical equilibrium.
* `coexisting_equilibria_split_display_flatness` (`PROVED`, via `Anthro.States.FlatPower`): for
  the same parameters and display profile `d`, measured displays read as flat in the egalitarian
  equilibrium and non-flat in the coexisting hierarchical equilibrium.
* `hierarchical_extraction_bounded_by_exit` (`PROVED`, via `Unification.Engine.GameChoice`):
  with `E ≥ 0`, `e > 0`, `c ≥ 0`, `G > 0`, `2 ≤ kmin E e`, `∑ i, payoff i ≤ S`, and
  `∀ i ≠ leader, outside i ≤ payoff i`, `(true, 0)` is a hierarchical equilibrium and the leader's
  realized take is bounded above by `attainableExtraction leader S outside`.
-/

namespace Anthro.Pleistocene.EgalitarianEquilibrium

noncomputable section

open Unification.Anthro.Power.ReverseDominance
open Unification.Anthro.States.FlatPower
open Unification.Engine.GameChoice

/-- Best-response condition for an aspiring dominant choosing `tryDom : Bool` against a
subordinate coalition of size `k`: trying (`true`) requires `0 ≤ dominatePayoff`; refraining
(`false`) requires `dominatePayoff ≤ 0`. DEFINITION. -/
def DominantBestResponse (p : Params) (G P : ℝ) (tryDom : Bool) (k : ℕ) : Prop :=
  if tryDom then
    0 ≤ dominatePayoff (Winning p.E p.e k) G P
  else
    dominatePayoff (Winning p.E p.e k) G P ≤ 0

/-- Sequential equilibrium profile `(tryDom, k)` of the reverse-dominance game: the subordinate
coalition of size `k` is Nash-stable (`Stable p k`), and the aspiring dominant best-responds to
whether `k` wins. DEFINITION. -/
def IsSequentialEquilibrium (p : Params) (G P : ℝ) (tryDom : Bool) (k : ℕ) : Prop :=
  Stable p k ∧ DominantBestResponse p G P tryDom k

/-- An egalitarian equilibrium: the aspiring dominant refrains (`tryDom = false`), deterred by a
stable subordinate coalition of size `k`. DEFINITION. -/
def IsEgalitarianEq (p : Params) (G P : ℝ) (k : ℕ) : Prop :=
  IsSequentialEquilibrium p G P false k

/-- A hierarchical equilibrium: the aspiring dominant attempts to dominate (`tryDom = true`) and
succeeds unopposed (`¬ Winning p.E p.e k`) against a stable non-winning coalition `k`.
DEFINITION. -/
def IsHierarchicalEq (p : Params) (G P : ℝ) (k : ℕ) : Prop :=
  IsSequentialEquilibrium p G P true k ∧ ¬ Winning p.E p.e k

/-- **PROVED.** Exact characterisation of egalitarian equilibria: with `E ≥ 0`, `e, c, G, P > 0`,
`(false, k)` is an egalitarian equilibrium iff `k = kmin E e`, `kmin E e ≤ n`, and `c ≤ g`.
In particular, egalitarianism is actively maintained by `kmin ≥ 1` pivotal subordinates, never
the empty coalition `k = 0`. -/
theorem egalitarian_eq_iff (p : Params) {G P : ℝ}
    (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c) (hG : 0 < G) (hP : 0 < P) (k : ℕ) :
    IsEgalitarianEq p G P k ↔
      k = kmin p.E p.e ∧ kmin p.E p.e ≤ p.n ∧ p.c ≤ p.g := by
  constructor
  · rintro ⟨hs, hbr⟩
    simp only [DominantBestResponse, Bool.false_eq_true, ↓reduceIte, dominatePayoff] at hbr
    have hw : Winning p.E p.e k := by
      by_contra hnw
      simp only [hnw, ↓reduceIte] at hbr
      linarith
    have hk := stable_winning_eq_kmin p hE he hc hw hs
    have hex := (stable_winning_iff p hE he hc).mp ⟨k, hw, hs⟩
    exact ⟨hk, hex.1, hex.2⟩
  · rintro ⟨rfl, hn, hcg⟩
    obtain ⟨k', hw', hs'⟩ := (stable_winning_iff p hE he hc).mpr ⟨hn, hcg⟩
    have hk' := stable_winning_eq_kmin p hE he hc hw' hs'
    subst hk'
    refine ⟨hs', ?_⟩
    simp only [DominantBestResponse, Bool.false_eq_true, ↓reduceIte, dominatePayoff, hw', ↓reduceIte]
    linarith

/-- **PROVED.** An egalitarian equilibrium exists iff `kmin E e ≤ n` and `c ≤ g`. -/
theorem exists_egalitarian_eq_iff (p : Params) {G P : ℝ}
    (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c) (hG : 0 < G) (hP : 0 < P) :
    (∃ k, IsEgalitarianEq p G P k) ↔ kmin p.E p.e ≤ p.n ∧ p.c ≤ p.g := by
  constructor
  · rintro ⟨k, hk⟩
    exact ((egalitarian_eq_iff p hE he hc hG hP k).mp hk).2
  · rintro ⟨hn, hcg⟩
    exact ⟨kmin p.E p.e, (egalitarian_eq_iff p hE he hc hG hP _).mpr ⟨rfl, hn, hcg⟩⟩

/-- **PROVED.** Whenever suppressing an aspiring dominant requires at least two subordinates
(`2 ≤ kmin E e`), the unopposed hierarchical profile `(true, 0)` is a sequential equilibrium. -/
theorem hierarchical_eq_zero_of_kmin_ge_two (p : Params) {G P : ℝ}
    (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 ≤ p.c) (hG : 0 < G)
    (h2 : 2 ≤ kmin p.E p.e) :
    IsHierarchicalEq p G P 0 := by
  have hs0 : Stable p 0 := empty_coalition_stable p hE he hc h2
  have hnw0 : ¬ Winning p.E p.e 0 := fun hw => by
    have := (additive_winning_iff hE he 0).mp hw
    omega
  refine ⟨⟨hs0, ?_⟩, hnw0⟩
  simp only [DominantBestResponse, ↓reduceIte, dominatePayoff, hnw0]
  linarith

/-- **PROVED (Coexistence of egalitarian and hierarchical equilibria).**
Whenever `2 ≤ kmin E e ≤ n` and `c ≤ g` (with `E ≥ 0`, `e, c, G, P > 0`), both the egalitarian
equilibrium `(false, kmin E e)` and the hierarchical equilibrium `(true, 0)` exist for the exact
same person-level parameters `(p, G, P)`. -/
theorem coexistence_of_params (p : Params) {G P : ℝ}
    (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c) (hG : 0 < G) (hP : 0 < P)
    (h2 : 2 ≤ kmin p.E p.e) (hn : kmin p.E p.e ≤ p.n) (hcg : p.c ≤ p.g) :
    IsEgalitarianEq p G P (kmin p.E p.e) ∧ IsHierarchicalEq p G P 0 :=
  ⟨(egalitarian_eq_iff p hE he hc hG hP _).mpr ⟨rfl, hn, hcg⟩,
   hierarchical_eq_zero_of_kmin_ge_two p hE he hc.le hG h2⟩

/-- Concrete parameter witness (`E = 2, e = 1, n = 5, c = 1, g = 3`, so `kmin = 3`). DEFINITION. -/
def coexistenceParams : Params where
  E := 2
  e := 1
  n := 5
  c := 1
  g := 3

/-- **ILLUSTRATION (Explicit coexistence witness).** For `coexistenceParams` with `G = 2, P = 4`,
the minimal coalition size is `kmin = 3`, and both the egalitarian equilibrium `(false, 3)` and
the hierarchical equilibrium `(true, 0)` coexist. -/
theorem coexistence_witness :
    kmin coexistenceParams.E coexistenceParams.e = 3 ∧
    IsEgalitarianEq coexistenceParams 2 4 3 ∧
    IsHierarchicalEq coexistenceParams 2 4 0 := by
  have hkmin : kmin coexistenceParams.E coexistenceParams.e = 3 := by
    unfold kmin coexistenceParams
    norm_num
  have hco := coexistence_of_params coexistenceParams (G := 2) (P := 4)
    (by unfold coexistenceParams; norm_num)
    (by unfold coexistenceParams; norm_num)
    (by unfold coexistenceParams; norm_num)
    (by norm_num) (by norm_num)
    (by rw [hkmin]; omega)
    (by rw [hkmin]; change 3 ≤ 5; omega)
    (by unfold coexistenceParams; norm_num)
  rw [hkmin] at hco
  exact ⟨hkmin, hco.1, hco.2⟩

/-- **PROVED (Exact coexistence characterisation under strict net gain `c < g`).**
When preventing domination strictly exceeds the cost of joining (`p.c < p.g`), an egalitarian
equilibrium and a hierarchical equilibrium coexist for `(p, G, P)` **if and only if**
`2 ≤ kmin E e ≤ n`. -/
theorem coexistence_iff_of_strict_gain (p : Params) {G P : ℝ}
    (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c) (hcg : p.c < p.g)
    (hG : 0 < G) (hP : 0 < P) :
    ((∃ k_e, IsEgalitarianEq p G P k_e) ∧ (∃ k_h, IsHierarchicalEq p G P k_h)) ↔
      2 ≤ kmin p.E p.e ∧ kmin p.E p.e ≤ p.n := by
  constructor
  · rintro ⟨⟨k_e, heq⟩, ⟨k_h, ⟨hsh, _⟩, hnwh⟩⟩
    have hn : kmin p.E p.e ≤ p.n := ((egalitarian_eq_iff p hE he hc hG hP k_e).mp heq).2.1
    refine ⟨?_, hn⟩
    by_contra hlt2
    have hkmin1 : kmin p.E p.e = 1 := by
      unfold kmin at hlt2 ⊢
      omega
    have hk0 : k_h = 0 := by
      by_contra hne0
      have hge1 : kmin p.E p.e ≤ k_h := by omega
      exact hnwh ((additive_winning_iff hE he k_h).mpr hge1)
    subst hk0
    have h0lt : 0 < p.n := by omega
    have hdev := hsh.2.2 h0lt
    have hw1 : Winning p.E p.e 1 := (additive_winning_iff hE he 1).mpr (by omega)
    unfold memberPayoff outsiderPayoff at hdev
    simp only [Nat.zero_add, hw1, hnwh, ↓reduceIte] at hdev
    linarith
  · rintro ⟨h2, hn⟩
    have hco := coexistence_of_params p hE he hc hG hP h2 hn hcg.le
    exact ⟨⟨kmin p.E p.e, hco.1⟩, ⟨0, hco.2⟩⟩

/-- **PROVED (Egalitarianism disappears when sanctioning is too costly).**
With `E ≥ 0` and `e, c, G, P > 0`, when `p.g < p.c` (each subordinate's cost of joining exceeds
their loss from domination), no egalitarian equilibrium exists, whereas the unopposed hierarchical
equilibrium `(true, 0)` still exists (regardless of `kmin` or `n`). -/
theorem hierarchy_only_when_sanction_costly (p : Params) {G P : ℝ}
    (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c) (hgc : p.g < p.c)
    (hG : 0 < G) (hP : 0 < P) :
    (¬ ∃ k, IsEgalitarianEq p G P k) ∧ IsHierarchicalEq p G P 0 := by
  refine ⟨?_, ?_⟩
  · intro hex
    have hcg := ((exists_egalitarian_eq_iff p hE he hc hG hP).mp hex).2
    linarith
  · have hnw0 : ¬ Winning p.E p.e 0 := fun hw => by
      have := (additive_winning_iff hE he 0).mp hw
      unfold kmin at this
      omega
    have hs0 : Stable p 0 := by
      refine ⟨Nat.zero_le _, fun h => absurd h (by omega), fun _ => ?_⟩
      unfold memberPayoff outsiderPayoff
      simp only [Nat.zero_add, hnw0, ↓reduceIte]
      split_ifs <;> linarith
    refine ⟨⟨hs0, ?_⟩, hnw0⟩
    simp only [DominantBestResponse, ↓reduceIte, dominatePayoff, hnw0]
    linarith

/-! ## Bridges to `Anthro.States.FlatPower` and `Unification.Engine.GameChoice` -/

/-- **PROVED (Bridge to `Anthro.States.FlatPower`).** In the coexistence region (`2 ≤ kmin ≤ n`,
`c ≤ g`), for the exact same parameters and the exact same underlying display profile `d` (with
`∀ i, cap ≤ d i` and `∃ i j, d i ≠ d j`), measured displays are flat under the egalitarian
equilibrium (`k = kmin`) and non-flat under the coexisting hierarchical equilibrium (`k = 0`). -/
theorem coexisting_equilibria_split_display_flatness {ι : Type*}
    (p : Params) {G P cap : ℝ} (d : ι → ℝ)
    (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 < p.c) (hG : 0 < G) (hP : 0 < P)
    (h2 : 2 ≤ kmin p.E p.e) (hn : kmin p.E p.e ≤ p.n) (hcg : p.c ≤ p.g)
    (hcap : ∀ i, cap ≤ d i) (hvar : ∃ i j, d i ≠ d j) :
    IsEgalitarianEq p G P (kmin p.E p.e) ∧
    IsHierarchicalEq p G P 0 ∧
    Flat (shown (Winning p.E p.e (kmin p.E p.e)) cap d) ∧
    ¬ Flat (shown (Winning p.E p.e 0) cap d) := by
  have hco := coexistence_of_params p hE he hc hG hP h2 hn hcg
  have hwk : Winning p.E p.e (kmin p.E p.e) := (kmin_pivotal hE he).1
  have hnw0 : ¬ Winning p.E p.e 0 := hco.2.2
  refine ⟨hco.1, hco.2, ?_, ?_⟩
  · exact (displays_flat_iff_responds hcap hvar).mpr hwk
  · intro hflat
    exact hnw0 ((displays_flat_iff_responds hcap hvar).mp hflat)

/-- **PROVED (Spine bridge to `Unification.Engine.GameChoice`).** With `E ≥ 0`, `e > 0`, `c ≥ 0`,
`G > 0`, `2 ≤ kmin E e`, budget constraint `∑ i, payoff i ≤ S`, and voluntary participation
`∀ i ≠ leader, outside i ≤ payoff i`, `(true, 0)` is a hierarchical equilibrium and the leader's
realized take is bounded above by `attainableExtraction leader S outside`. -/
theorem hierarchical_extraction_bounded_by_exit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Params) {G P S : ℝ} (leader : ι) (payoff outside : ι → ℝ)
    (hE : 0 ≤ p.E) (he : 0 < p.e) (hc : 0 ≤ p.c) (hG : 0 < G)
    (h2 : 2 ≤ kmin p.E p.e)
    (hbudget : ∑ i : ι, payoff i ≤ S)
    (hir : ∀ i, i ≠ leader → outside i ≤ payoff i) :
    IsHierarchicalEq p G P 0 ∧
    payoff leader ≤ attainableExtraction leader S outside :=
  ⟨hierarchical_eq_zero_of_kmin_ge_two p hE he hc hG h2,
   exit_caps_leader_take leader S payoff outside hbudget hir⟩

end

end Anthro.Pleistocene.EgalitarianEquilibrium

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
