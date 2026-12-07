/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Anthro.PoliticalEconomy.Tiers
import Anthro.PoliticalEconomy.RulesAndGood
import Anthro.PoliticalEconomy.AuthorityGradient

/-!
# Religion Module 1: The Undefined Good, Pedagogical Projections, and the Finger-Moon Trap

Formalizes the foundational structure of religious and philosophical traditions that point
toward an **undefined good** — an object the formalism refers to without specifying its
complete formula — through finite sets of articulated guides (such as the five *maqāṣid
al-sharīʿa* or the two great commandments) that operate as **pedagogical projections**
forming a curriculum toward it rather than ontological definitions of it.

## Main results

1. **(a) No finite set of projections equals the undefined good
   (`finite_projections_merge_states`, `finite_projections_cannot_equal_good`,
   `finite_real_projections_miss_dropped_axis`,
   `finite_projections_never_exhaust_infinite_good`):**
   * *Finite state space* (reusing `PoliticalEconomy.RulesAndGood`): any `m` finite-valued
     projections `π : Fin m → Ω → Fin d` with `d ^ m < Fintype.card Ω` merge distinct states
     and cannot determine an injective undefined good `good : Ω → β`.
   * *Continuous multi-axis space*: any subset `S : Finset (Fin n)` of fewer than `n`
     coordinate projections leaves an unprojected coordinate free to attain any value of a
     good with nonzero weight on that axis.
   * *Infinite-dimensional space (`ℕ → ℝ`)*: for any finite set of coordinate projections
     `S : Finset ℕ`, distinct states agree on every guide in `S`, so no finite projection
     family can equal any injective undefined good.

2. **(b) Each added projection shrinks the consistent region — convergence toward, never
   arrival (`undefined_good_always_consistent`, `consistentRegion_antitone`,
   `consistentRegion_strict_shrink`, `consistentRegionFin_card_strict_shrink`,
   `curriculum_never_arrives`, `coordCurriculum_strict_shrink_and_never_arrives`,
   `curriculumResidual_strictAnti`, `curriculumResidual_pos_finite`,
   `curriculumResidual_arbitrarily_small`, `harmonicResidual_strict_shrink_and_pos`):**
   * Anchoring a sequence of pedagogical guides `guide : ℕ → Ω → Y` at the undefined good
     `g₀ : Ω`, the consistent region `consistentRegion guide g₀ n` always contains `g₀`,
     shrinks monotonically as guides are added, and shrinks strictly whenever a new guide
     separates a remaining candidate from `g₀`.
   * On `ℕ → ℝ`, adding coordinate guides strictly shrinks the consistent region at every
     finite step `n` while never arriving at `{g₀}` in finitely many steps.
   * Quantitatively, the geometric curriculum residual `r₀ * (1 - ρ)^n` (`r₀ > 0, 0 < ρ < 1`)
     and the harmonic residual `r₀ / (1 + wSum)` shrink strictly with every added guide,
     converge arbitrarily close to `0`, and remain strictly positive at every finite step.

3. **(c) Mistaking a projection for the good itself (finger for the moon) traps the learner
   (`finger_for_moon_traps_learner`, `raft_posture_recovers_balanced_curriculum`,
   `finger_for_moon_irreducible_bias`,
   `reified_projection_without_override_collapses_welfare`):**
   * Directly reuses `PoliticalEconomy.AuthorityGradient` and `RulesAndGood`.
   * A learner who reifies a single guide `guides 0` (high authority gradient `g`) is trapped
     arbitrarily close to that single cut, with structural error rising strictly in `g` and
     an irreducible mean-squared error floor `δ^2 > 0` regardless of how many inferences `n`
     are executed inside that cut.
   * Holding the projections as pedagogical tools (`g = 0`, raft/ladder posture) recovers
     the balanced multi-guide structure and drives error below any `ε > 0`.

## Traditions' own statements and epistemic status

Every identification of a classical text or tradition with a formal theorem here is tagged
`ClaimStatus.conjecture`; the module formalizes each tradition's stated reasoning structure
without issuing doctrinal claims:

* **Daodejing, chapter 1 (`daodejingCh1Conjecture`):** *Dào kě dào, fēi cháng Dào* ("The Dao
  that can be spoken/way-marked is not the constant Dao").
* **Parable of the Raft (`raftParableMN22Conjecture`):** *Alagaddūpama Sutta*, Majjhima
  Nikāya 22 (MN 22): *kullūpamaṃ vo, bhikkhave, dhammaṃ desessāmi niṭṭhāraṇatthāya, no
  gahaṇatthāya* (the Dhamma taught as a raft: for crossing over, not for grasping).
* **Finger pointing at the moon (`fingerMoonSurangamaConjecture`):** *Śūraṅgama Sūtra*
  (Chinese *Shǒulèngyán jīng*, Taishō Tripiṭaka vol. 19, no. 945, fascicle 2), warning Ānanda
  not to mistake the pointing finger for the moon; with earlier parallel in the
  *Laṅkāvatāra Sūtra* warning against grasping the letter (*śabda*) rather than the meaning
  (*artha*).
* **Wittgenstein's ladder (`wittgensteinLadderConjecture`):** Ludwig Wittgenstein, *Tractatus
  Logico-Philosophicus* (1921/1922), proposition 6.54 (propositions as elucidations used to
  climb beyond them, throwing away the ladder after climbing up it).
* **Apophatic theology (`apophaticTheologyConjecture`):** *via negativa* across traditions —
  Pseudo-Dionysius the Areopagite (*De Mystica Theologia*), Moses Maimonides (*Guide of the
  Perplexed* I.50–60 on negative attributes), Thomas Aquinas (*Summa Theologiae* I, q. 3,
  prol.: knowing what God is not rather than what God is), and Islamic *tanzīh*
  (incomparability, Qur'an 42:11 *laysa ka-mithlihi shayʾ*).
-/

namespace Unification.Anthro.Religion.UndefinedGood

noncomputable section

open Finset BigOperators
open Unification.Anthro.PoliticalEconomy
open Unification.Anthro.PoliticalEconomy.RulesAndGood
open Unification.Anthro.PoliticalEconomy.AuthorityGradient
open Unification.Alignment.Readout (FaithfulReadout)

/-! ## Epistemic Status Tags for Textual Identifications -/

/-- CONJECTURE: Identifying the undefined-good non-exhaustion theorem with *Daodejing* ch. 1
(*Dào kě dào, fēi cháng Dào*). -/
def daodejingCh1Conjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Identifying the non-clinging pedagogical-guide posture with the raft parable
in the *Alagaddūpama Sutta* (Majjhima Nikāya 22, MN 22). -/
def raftParableMN22Conjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Identifying the authority-gradient trap (`finger_for_moon_traps_learner`)
with the finger-and-moon teaching in the *Śūraṅgama Sūtra* (Taishō 945, fascicle 2) and the
*Laṅkāvatāra Sūtra*. -/
def fingerMoonSurangamaConjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Identifying a finite curriculum of pedagogical projections with
Wittgenstein's ladder in *Tractatus Logico-Philosophicus* 6.54. -/
def wittgensteinLadderConjecture : ClaimStatus := .conjecture

/-- CONJECTURE: Identifying the undefined good and converging consistent regions with
apophatic theology (*via negativa*: Pseudo-Dionysius, Maimonides *Guide* I.50–60,
Aquinas *ST* I q. 3 prol., and Islamic *tanzīh*, Qur'an 42:11). -/
def apophaticTheologyConjecture : ClaimStatus := .conjecture

/-! ## Section 1: (a) No Finite Set of Projections Equals the Undefined Good -/

section FiniteProjectionsNotGood

/-- Joint profile of `m` finite-valued pedagogical projections `π : Fin m → Ω → Fin d`. -/
def projectionProfile {Ω : Type*} {m d : ℕ} (π : Fin m → Ω → Fin d) (ω : Ω) :
    Fin m → Fin d :=
  fun j => π j ω

/-- **(a) Finite-space collision:**
Any `m` projections taking `d` values each on a finite space `Ω` with `d ^ m < |Ω|`
merge at least two distinct states `x ≠ y` across every projection simultaneously.
Reuses `RulesAndGood.low_dim_rule_merges_states`. -/
theorem finite_projections_merge_states {Ω : Type*} [Fintype Ω] {m d : ℕ}
    (π : Fin m → Ω → Fin d) (hdim : d ^ m < Fintype.card Ω) :
    ∃ x y : Ω, x ≠ y ∧ projectionProfile π x = projectionProfile π y := by
  let e : (Fin m → Fin d) ≃ Fin (Fintype.card (Fin m → Fin d)) :=
    Fintype.equivFin (Fin m → Fin d)
  have hcard : Fintype.card (Fin m → Fin d) = d ^ m := by
    simp [Fintype.card_fin]
  have hlt : Fintype.card (Fin m → Fin d) < Fintype.card Ω := hcard ▸ hdim
  obtain ⟨x, y, hxy, hEq⟩ := low_dim_rule_merges_states (fun ω => e (projectionProfile π ω)) hlt
  exact ⟨x, y, hxy, e.injective hEq⟩

/-- **(a) No finite set of finite-valued projections equals an injective undefined good:**
Whenever `d ^ m < |Ω|`, no readout `f : (Fin m → Fin d) → β` through `m` projections
reconstructs an injective undefined good `good : Ω → β`.
Reuses `RulesAndGood.low_dim_rule_cannot_determine_good`. -/
theorem finite_projections_cannot_equal_good {Ω β : Type*} [Fintype Ω] {m d : ℕ}
    (π : Fin m → Ω → Fin d) (good : Ω → β) (hInj : Function.Injective good)
    (hdim : d ^ m < Fintype.card Ω) :
    ¬ ∃ f : (Fin m → Fin d) → β, ∀ ω : Ω, f (projectionProfile π ω) = good ω := by
  let e : (Fin m → Fin d) ≃ Fin (Fintype.card (Fin m → Fin d)) :=
    Fintype.equivFin (Fin m → Fin d)
  have hcard : Fintype.card (Fin m → Fin d) = d ^ m := by
    simp [Fintype.card_fin]
  have hlt : Fintype.card (Fin m → Fin d) < Fintype.card Ω := hcard ▸ hdim
  rintro ⟨f, hf⟩
  apply low_dim_rule_cannot_determine_good (fun ω => e (projectionProfile π ω)) good hInj hlt
  refine ⟨fun idx => f (e.symm idx), fun ω => ?_⟩
  simp [hf ω]

/-- **(a) Continuous multi-axis blind spot:**
On `Fin n → ℝ`, any subset `S : Finset (Fin n)` of fewer than `n` coordinate guides misses
at least one axis `k ∉ S`. For any linear good `ω ↦ ∑ i, w i * ω i` with nonzero weight
`w k ≠ 0` on that missed axis, every target value `v : ℝ` can be attained while agreeing
with a reference state `x₀` on every projected guide `j ∈ S`. -/
theorem finite_real_projections_miss_dropped_axis {n : ℕ} (S : Finset (Fin n))
    (hS : S.card < n) (x₀ w : Fin n → ℝ)
    (hw : ∀ k : Fin n, k ∉ S → w k ≠ 0) (v : ℝ) :
    ∃ k : Fin n, k ∉ S ∧ ∃ y : Fin n → ℝ,
      (∀ j ∈ S, y j = x₀ j) ∧ (∑ i : Fin n, w i * y i) = v := by
  have hlt : S.card < (Finset.univ : Finset (Fin n)).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hS
  obtain ⟨k, _, hkS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hwk : w k ≠ 0 := hw k hkS
  let rest : ℝ := ∑ i ∈ Finset.univ.erase k, w i * x₀ i
  let y : Fin n → ℝ := Function.update x₀ k ((v - rest) / w k)
  refine ⟨k, hkS, y, ?_, ?_⟩
  · intro j hj
    have hjk : j ≠ k := fun h => hkS (h ▸ hj)
    simp [y, hjk]
  · rw [← Finset.add_sum_erase Finset.univ (fun i => w i * y i) (Finset.mem_univ k)]
    have hsum_eq : ∑ i ∈ Finset.univ.erase k, w i * y i = rest := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [y, hik]
    rw [hsum_eq]
    simp only [y, Function.update_self]
    rw [mul_div_cancel₀ _ hwk]
    ring

/-- **(a) Infinite-dimensional undefined good cannot be determined by any finite projection
set:**
On `ℕ → ℝ`, for every finite set of coordinate indices `S : Finset ℕ` and any reference
state `g₀ : ℕ → ℝ`, there exists `ω ≠ g₀` matching `g₀` on every `j ∈ S`. Consequently,
no readout through finitely many coordinates equals any injective undefined good
`good : (ℕ → ℝ) → β`. -/
theorem finite_projections_never_exhaust_infinite_good {β : Type*}
    (S : Finset ℕ) (g₀ : ℕ → ℝ) (good : (ℕ → ℝ) → β) (hInj : Function.Injective good) :
    (∃ ω : ℕ → ℝ, ω ≠ g₀ ∧ ∀ j ∈ S, ω j = g₀ j) ∧
      ¬ ∃ f : (S → ℝ) → β, ∀ ω : ℕ → ℝ, f (fun j => ω j.1) = good ω := by
  let k : ℕ := (S.sup id) + 1
  have hkS : k ∉ S := by
    intro hk
    have hle : k ≤ S.sup id := Finset.le_sup (f := id) hk
    omega
  let ω₁ : ℕ → ℝ := Function.update g₀ k (g₀ k + 1)
  have hne : ω₁ ≠ g₀ := by
    intro heq
    have hk_eq : ω₁ k = g₀ k := congrFun heq k
    simp only [ω₁, Function.update_self] at hk_eq
    linarith
  have hagree : ∀ j ∈ S, ω₁ j = g₀ j := by
    intro j hj
    have hjk : j ≠ k := fun h => hkS (h ▸ hj)
    simp [ω₁, hjk]
  refine ⟨⟨ω₁, hne, hagree⟩, ?_⟩
  rintro ⟨f, hf⟩
  have hprof : (fun j : S => ω₁ j.1) = (fun j : S => g₀ j.1) := by
    funext j
    exact hagree j.1 j.2
  have hgood : good ω₁ = good g₀ := by
    rw [← hf ω₁, ← hf g₀, hprof]
  exact hne (hInj hgood)

end FiniteProjectionsNotGood

/-! ## Section 2: (b) Shrinking Consistent Regions — Convergence Toward, Never Arrival -/

section CurriculumConvergence

/-- The region of states consistent with the first `n` pedagogical projections
`guide 0, …, guide (n - 1)` anchored at the undefined good `g₀ : Ω`. -/
def consistentRegion {Ω Y : Type*} (guide : ℕ → Ω → Y) (g₀ : Ω) (n : ℕ) : Set Ω :=
  {ω : Ω | ∀ j : ℕ, j < n → guide j ω = guide j g₀}

/-- Finite-space version of `consistentRegion` as a `Finset Ω`. -/
def consistentRegionFin {Ω Y : Type*} [Fintype Ω] [DecidableEq Y]
    (guide : ℕ → Ω → Y) (g₀ : Ω) (n : ℕ) : Finset Ω :=
  Finset.univ.filter fun ω => ∀ j : Fin n, guide j.1 ω = guide j.1 g₀

/-- The undefined good `g₀` is always consistent with all guides in the curriculum. -/
theorem undefined_good_always_consistent {Ω Y : Type*} (guide : ℕ → Ω → Y) (g₀ : Ω) (n : ℕ) :
    g₀ ∈ consistentRegion guide g₀ n :=
  fun _ _ => rfl

/-- Adding the `n`-th guide shrinks (weakly) the consistent region. -/
theorem consistentRegion_step_subset {Ω Y : Type*} (guide : ℕ → Ω → Y) (g₀ : Ω) (n : ℕ) :
    consistentRegion guide g₀ (n + 1) ⊆ consistentRegion guide g₀ n := by
  intro ω hω j hj
  exact hω j (Nat.lt_succ_of_lt hj)

/-- **(b) Monotone shrinking:** The consistent region is antitone in the number of guides `n`. -/
theorem consistentRegion_antitone {Ω Y : Type*} (guide : ℕ → Ω → Y) (g₀ : Ω) :
    Antitone (consistentRegion guide g₀) := by
  intro n₁ n₂ hle ω hω j hj
  exact hω j (lt_of_lt_of_le hj hle)

/-- **(b) Strict shrinking on an informative guide:**
Whenever the `n`-th added projection separates at least one state `ω` in the current
consistent region from `g₀` (`guide n ω ≠ guide n g₀`), the consistent region shrinks
strictly (`consistentRegion guide g₀ (n + 1) ⊂ consistentRegion guide g₀ n`). -/
theorem consistentRegion_strict_shrink {Ω Y : Type*} (guide : ℕ → Ω → Y) (g₀ : Ω) (n : ℕ)
    (hsep : ∃ ω ∈ consistentRegion guide g₀ n, guide n ω ≠ guide n g₀) :
    consistentRegion guide g₀ (n + 1) ⊂ consistentRegion guide g₀ n := by
  refine ⟨consistentRegion_step_subset guide g₀ n, ?_⟩
  intro hsub
  obtain ⟨ω, hωn, hne⟩ := hsep
  have hω_succ := hsub hωn
  exact hne (hω_succ n (Nat.lt_succ_self n))

/-- **(b) Finite-space cardinality drop:**
On a finite space `Ω`, each informative added guide strictly decreases the number of
consistent candidates while leaving at least `g₀` inside (`1 ≤ card`). -/
theorem consistentRegionFin_card_strict_shrink {Ω Y : Type*} [Fintype Ω] [DecidableEq Y]
    (guide : ℕ → Ω → Y) (g₀ : Ω) (n : ℕ)
    (hsep : ∃ ω ∈ consistentRegionFin guide g₀ n, guide n ω ≠ guide n g₀) :
    1 ≤ (consistentRegionFin guide g₀ (n + 1)).card ∧
      (consistentRegionFin guide g₀ (n + 1)).card < (consistentRegionFin guide g₀ n).card := by
  have hg₀ : g₀ ∈ consistentRegionFin guide g₀ (n + 1) := by
    simp [consistentRegionFin]
  have hpos : 1 ≤ (consistentRegionFin guide g₀ (n + 1)).card :=
    Finset.one_le_card.mpr ⟨g₀, hg₀⟩
  have hsub : consistentRegionFin guide g₀ (n + 1) ⊆ consistentRegionFin guide g₀ n := by
    intro ω hω
    simp only [consistentRegionFin, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    intro j
    exact hω ⟨j.1, Nat.lt_succ_of_lt j.2⟩
  obtain ⟨ω, hωn, hne⟩ := hsep
  have hnotmem : ω ∉ consistentRegionFin guide g₀ (n + 1) := by
    simp only [consistentRegionFin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hall
    exact hne (hall ⟨n, Nat.lt_succ_self n⟩)
  have hssub : consistentRegionFin guide g₀ (n + 1) ⊂ consistentRegionFin guide g₀ n :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnotmem (heq ▸ hωn)⟩
  exact ⟨hpos, Finset.card_lt_card hssub⟩

/-- **(b) Never arrival in finitely many guides:**
If at every finite stage `n` there remains a state `ω ≠ g₀` indistinguishable from `g₀` by
the first `n` guides, then no finite prefix of the curriculum ever collapses the consistent
region to `{g₀}`. -/
theorem curriculum_never_arrives {Ω Y : Type*} (guide : ℕ → Ω → Y) (g₀ : Ω)
    (hopen : ∀ n : ℕ, ∃ ω : Ω, ω ≠ g₀ ∧ ω ∈ consistentRegion guide g₀ n) (n : ℕ) :
    consistentRegion guide g₀ n ≠ ({g₀} : Set Ω) := by
  intro heq
  obtain ⟨ω, hne, hmem⟩ := hopen n
  rw [heq] at hmem
  exact hne hmem

/-- **(b) Concrete unconditional convergence-without-arrival theorem on `ℕ → ℝ`:**
With coordinate projections `guide j ω = ω j` around any undefined good `g₀ : ℕ → ℝ`,
for EVERY finite `n : ℕ`:
1. `g₀` remains in `consistentRegion`;
2. Adding guide `n` STRICTLY shrinks the consistent region;
3. Yet the consistent region NEVER arrives at `{g₀}` in finitely many steps. -/
theorem coordCurriculum_strict_shrink_and_never_arrives (g₀ : ℕ → ℝ) (n : ℕ) :
    let guide : ℕ → (ℕ → ℝ) → ℝ := fun j ω => ω j
    g₀ ∈ consistentRegion guide g₀ n ∧
      consistentRegion guide g₀ (n + 1) ⊂ consistentRegion guide g₀ n ∧
      consistentRegion guide g₀ n ≠ ({g₀} : Set (ℕ → ℝ)) := by
  intro guide
  have hwitness : ∀ k : ℕ, ∃ ω : ℕ → ℝ, ω ≠ g₀ ∧ ω ∈ consistentRegion guide g₀ k ∧
      guide k ω ≠ guide k g₀ := by
    intro k
    refine ⟨Function.update g₀ k (g₀ k + 1), ?_, ?_, ?_⟩
    · intro heq
      have h := congrFun heq k
      simp only [Function.update_self] at h
      linarith
    · intro j hj
      have hjk : j ≠ k := Nat.ne_of_lt hj
      simp [guide, hjk]
    · simp only [guide, Function.update_self]
      linarith
  refine ⟨undefined_good_always_consistent guide g₀ n, ?_, ?_⟩
  · obtain ⟨ω, _, hmem, hsep⟩ := hwitness n
    exact consistentRegion_strict_shrink guide g₀ n ⟨ω, hmem, hsep⟩
  · exact curriculum_never_arrives guide g₀
      (fun k => let ⟨ω, hne, hmem, _⟩ := hwitness k; ⟨ω, hne, hmem⟩) n

/-- Geometric curriculum residual after `n` informative pedagogical guides of contraction
factor `ρ ∈ (0, 1)` from initial uncertainty radius `r₀ > 0`: `r₀ * (1 - ρ)^n`. -/
def curriculumResidual (r₀ ρ : ℝ) (n : ℕ) : ℝ :=
  r₀ * (1 - ρ) ^ n

/-- Harmonic curriculum residual after accumulated guide weights `wSum ≥ 0`:
`r₀ / (1 + wSum)`. Exact rational formula for golden-vector verification. -/
def harmonicResidual (r₀ wSum : ℝ) : ℝ :=
  r₀ / (1 + wSum)

/-- Each added guide strictly shrinks `curriculumResidual` when `r₀ > 0` and `0 < ρ < 1`. -/
theorem curriculumResidual_strictAnti {r₀ ρ : ℝ} (hr : 0 < r₀) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    StrictAnti (curriculumResidual r₀ ρ) := by
  intro m n hmn
  unfold curriculumResidual
  have hbase_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hbase_lt : 1 - ρ < 1 := by linarith
  have hpow : (1 - ρ) ^ n < (1 - ρ) ^ m := pow_lt_pow_right_of_lt_one₀ hbase_pos hbase_lt hmn
  exact mul_lt_mul_of_pos_left hpow hr

/-- At every finite step `n`, `curriculumResidual` remains strictly positive (never arrives
at zero uncertainty in finitely many projections). -/
theorem curriculumResidual_pos_finite {r₀ ρ : ℝ} (hr : 0 < r₀) (hρ1 : ρ < 1) (n : ℕ) :
    0 < curriculumResidual r₀ ρ n := by
  unfold curriculumResidual
  exact mul_pos hr (pow_pos (sub_pos.mpr hρ1) n)

/-- **Arbitrary approach without finite arrival:**
For every tolerance `ε > 0`, finitely many guides bring `curriculumResidual r₀ ρ n`
strictly below `ε`, even though `0 < curriculumResidual r₀ ρ n` for all `n`. -/
theorem curriculumResidual_arbitrarily_small {r₀ ρ ε : ℝ} (hr : 0 < r₀)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < curriculumResidual r₀ ρ n ∧ curriculumResidual r₀ ρ n < ε := by
  have hbase_pos : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hbase_lt : 1 - ρ < 1 := by linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε hr) hbase_lt
  refine ⟨N, fun n hn => ⟨curriculumResidual_pos_finite hr hρ1 n, ?_⟩⟩
  unfold curriculumResidual
  have hpow_le : (1 - ρ) ^ n ≤ (1 - ρ) ^ N :=
    pow_le_pow_of_le_one hbase_pos.le hbase_lt.le hn
  have hpow_lt : (1 - ρ) ^ n < ε / r₀ := lt_of_le_of_lt hpow_le hN
  exact (lt_div_iff₀ hr).mp hpow_lt |> fun h => by linarith

/-- Adding any guide with positive information weight `w > 0` strictly shrinks the harmonic
residual while keeping it strictly positive for every finite weight sum `wSum ≥ 0`. -/
theorem harmonicResidual_strict_shrink_and_pos {r₀ wSum w : ℝ}
    (hr : 0 < r₀) (hS : 0 ≤ wSum) (hw : 0 < w) :
    0 < harmonicResidual r₀ (wSum + w) ∧
      harmonicResidual r₀ (wSum + w) < harmonicResidual r₀ wSum := by
  unfold harmonicResidual
  have hd1 : 0 < 1 + wSum := by linarith
  have hd2 : 0 < 1 + (wSum + w) := by linarith
  refine ⟨div_pos hr hd2, ?_⟩
  exact div_lt_div_of_pos_left hr hd1 (by linarith)

end CurriculumConvergence

/-! ## Section 3: (c) Mistaking the Finger for the Moon Traps the Learner -/

section FingerForMoonTrap

/-- Learner's attractor across `m ≥ 1` pedagogical projections `guides : Fin m → ℝ` when
reifying guide `0` (the "finger") with authority gradient `reification ≥ 0`.
Directly aliases `PoliticalEconomy.AuthorityGradient.authorityTarget`. -/
def fingerForMoonTarget {m : ℕ} (guides : Fin m → ℝ) (reification : ℝ) : ℝ :=
  authorityTarget guides reification

/-- **(c) Finger-for-moon trap (reusing `AuthorityGradient`):**
When a learner reifies guide `0` (confusing one pedagogical projection with the undefined
good itself, `guides 0 ≠ balancedMean guides`):
1. Any steep reification `g > m * |balancedMean guides - guides 0| / ε` traps the learner's
   attractor strictly within `ε` of the single guide `guides 0`;
2. Raising reification `0 ≤ g₁ < g₂` strictly increases structural distance from the
   balanced multi-guide curriculum mean. -/
theorem finger_for_moon_traps_learner {m : ℕ} (hm : 0 < m) (guides : Fin m → ℝ)
    (hbias : guides ⟨0, hm⟩ ≠ balancedMean guides) :
    (∀ g ε : ℝ, 0 ≤ g → 0 < ε →
      (m : ℝ) * |balancedMean guides - guides ⟨0, hm⟩| / ε < g →
      |fingerForMoonTarget guides g - guides ⟨0, hm⟩| < ε) ∧
    (∀ g₁ g₂ : ℝ, 0 ≤ g₁ → g₁ < g₂ →
      |fingerForMoonTarget guides g₁ - balancedMean guides| <
        |fingerForMoonTarget guides g₂ - balancedMean guides|) := by
  refine ⟨fun g ε hg hε hsteep =>
      steep_gradient_traps_near_authority_cut hm guides hg hε hsteep,
    fun g₁ g₂ hg₁ h12 =>
      bias_error_strictMono_gradient hm guides hg₁ h12 hbias⟩

/-- **(c) Raft / ladder posture (`reification = 0`) recovers the balanced curriculum:**
Holding all pedagogical projections lightly (`reification = 0`) recovers the balanced
multi-guide mean exactly. Reuses `AuthorityGradient.shallow_gradient_recovers_structure`. -/
theorem raft_posture_recovers_balanced_curriculum {m : ℕ} (hm : 0 < m) (guides : Fin m → ℝ) :
    fingerForMoonTarget guides 0 = balancedMean guides :=
  shallow_gradient_recovers_structure hm guides

/-- **(c) Irreducible bias of reifying a single projection (`AuthorityGradient`):**
Repeating `n` deductions inside a single reified guide carrying definitional bias `δ ≠ 0`
cannot reduce MSE below `δ^2 > 0`, whereas holding `m ≥ 1` balanced projections lightly
strictly beats reification for every `n ≥ 1` and drives MSE below any `ε > 0`. -/
theorem finger_for_moon_irreducible_bias {δ sampleVar ε : ℝ} {m : ℕ}
    (hδ : δ ≠ 0) (hvar : 0 ≤ sampleVar) (hε : 0 < ε) (hm : 0 < m) :
    (∀ n : ℕ, 0 < n → δ ^ 2 ≤ singleCutMSE δ sampleVar n ∧
      balancedCutMSE sampleVar m n < singleCutMSE δ sampleVar n) ∧
    (∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → balancedCutMSE sampleVar m n < ε) :=
  ⟨fun _ hn => ⟨singleCutMSE_bounded_below_by_bias hvar hn,
      balancedCutMSE_lt_singleCutMSE hδ hvar hm hn⟩,
    certainty_on_inferences_recovers_structure hε hm⟩

/-- **(c) Treating a finite projection as an override-free total rule collapses complexity
and welfare (`RulesAndGood`):**
1. Forcing behaviour through a `k`-state readout without override caps distinguishable
   behaviours and futures strictly below `Nat.card X`;
2. On the multilevel agency-constraint budget `B > 0`, locking onto total rule (`a = 0`)
   collapses welfare to `-k * (θ * B)^2 < 0`, strictly below the interior good optimum. -/
theorem reified_projection_without_override_collapses_welfare {X : Type*} {k_states : ℕ}
    (R : FaithfulReadout X k_states) (hdim : k_states < Nat.card X) (n : ℕ)
    {B k θ : ℝ} (hB : 0 < B) (hk : 0 < k) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Nat.card (Set.range R.behaviour) < Nat.card X ∧
      Nat.card (Set.range fun x => R.future x n) < Nat.card X ∧
      multilevelWelfare B k θ 0 < 0 ∧
      0 < multilevelWelfare B k θ (goodOptimum B k θ) := by
  have hcomp := strict_rule_without_override_collapses_complexity R hdim n
  have hzero := total_rule_collapses_welfare B k θ
  have hpos := mul_pos hk (sq_pos_of_pos (mul_pos hθ0 hB))
  have hopt := goodOptimum_positive_welfare hB hk.le hθ0 hθ1
  exact ⟨hcomp.2.1, hcomp.2.2.2, by linarith, hopt⟩

end FingerForMoonTrap

end

end Unification.Anthro.Religion.UndefinedGood
