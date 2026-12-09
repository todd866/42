/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.Field.GeomSum
import Games.Core

set_option linter.unusedSectionVars false

/-!
# The repeated prisoner's dilemma: grim trigger is subgame perfect iff `δ ≥ (T - R)/(T - P)`

Two individuals play the prisoner's dilemma every period, forever, and discount the
future by `δ ∈ [0, 1)`. Stage payoffs to the row individual: `R` for mutual cooperation,
`T` for defecting on a cooperator, `S` for cooperating with a defector, `P` for mutual
defection, with `S < P < R < T`.

A history is the finite list of past action pairs (newest first). A strategy is any map
from histories to actions, so strategies may depend on the whole past. Strategies and
deviations are pure (deterministic); behaviour strategies are not formalised. Grim trigger
cooperates after a history in which both have always cooperated and defects otherwise.
After any history `h` a profile generates a unique continuation path; the continuation
payoff is the discounted sum along it.

`IsSPE σ₀ σ₁` says that after every history, each individual's continuation strategy is
a best reply among all strategies to the other's. This is subgame perfection for this
game: the subgames are indexed by histories.

* `grim_isSPE_iff`: grim trigger against grim trigger is a subgame-perfect equilibrium iff
  `(T - R) / (T - P) ≤ δ`.

The proof does not use the one-shot deviation principle. Against grim trigger after a
clean history, any strategy's path cooperates up to its first defection `k`, earns `T` at
`k`, and earns at most `P` afterwards (`first_defection_bound`,
`no_profitable_deviation₀`); after a dirty history the opponent defects forever and no
strategy beats `P` per period. The converse uses the
explicit deviation "always defect".

## References
* J. W. Friedman, *A non-cooperative equilibrium for supergames*, Review of Economic
  Studies 38 (1971), 1–12. [verify: the trigger-strategy construction]
* R. Axelrod, *The Evolution of Cooperation*, Basic Books (1984), the `δ` threshold for
  the repeated prisoner's dilemma. [verify]
-/

open Finset
open scoped BigOperators

namespace Unification.Signalling.GameTheory.GrimTrigger

noncomputable section

/-! ### Discounted sums -/

/-- DEFINITION. `∑ₜ δᵗ xₜ`.
Alias of `Games.Core.disc` in the upstream package `whole`. -/
abbrev disc (δ : ℝ) (x : ℕ → ℝ) : ℝ := Games.Core.disc δ x

variable {δ : ℝ}

/-- Proof: the general lemma `Games.Core.summable_disc` in the upstream package `whole`. -/
theorem summable_disc (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {x : ℕ → ℝ} {M : ℝ} (hx : ∀ t, |x t| ≤ M) :
    Summable (fun t => δ ^ t * x t) :=
  Games.Core.summable_disc hδ0 hδ1 hx

/-- Proof: the general lemma `Games.Core.disc_const` in the upstream package `whole`. -/
theorem disc_const (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (c : ℝ) :
    disc δ (fun _ => c) = c / (1 - δ) :=
  Games.Core.disc_const hδ0 hδ1 c

/-- Proof: the general lemma `Games.Core.disc_mono` in the upstream package `whole`. -/
theorem disc_mono (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {x y : ℕ → ℝ} {M : ℝ}
    (hx : ∀ t, |x t| ≤ M) (hy : ∀ t, |y t| ≤ M) (hxy : ∀ t, x t ≤ y t) :
    disc δ x ≤ disc δ y :=
  Games.Core.disc_mono hδ0 hδ1 hx hy hxy

/-- Split after the first `k + 1` periods.
Proof: the general lemma `Games.Core.disc_split` in the upstream package `whole`. -/
theorem disc_split (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {x : ℕ → ℝ} {M : ℝ} (hx : ∀ t, |x t| ≤ M)
    (k : ℕ) :
    disc δ x = ∑ t ∈ range (k + 1), δ ^ t * x t + δ ^ (k + 1) * disc δ (fun t => x (t + (k + 1))) :=
  Games.Core.disc_split hδ0 hδ1 hx k

/-! ### The stage game, histories and strategies -/

/-- The two actions. -/
inductive Act
  | C
  | D
  deriving DecidableEq

open Act

/-- Stage payoff to an individual playing `a` against `b`. -/
def u (T R P S : ℝ) : Act → Act → ℝ
  | C, C => R
  | C, D => S
  | D, C => T
  | D, D => P

/-- A history: past action pairs `(individual 0, individual 1)`, newest first. -/
abbrev Hist := List (Act × Act)

/-- A strategy: any map from histories to actions. -/
abbrev Strat := Hist → Act

/-- Both individuals have always cooperated. -/
def Clean (h : Hist) : Prop := ∀ x ∈ h, x = (C, C)

instance (h : Hist) : Decidable (Clean h) := by unfold Clean; infer_instance

/-- DEFINITION. Grim trigger. -/
def grim : Strat := fun h => if Clean h then C else D

/-- The history after `t` further periods of play of `(σ₀, σ₁)` from `h`. -/
def hist (σ₀ σ₁ : Strat) (h : Hist) : ℕ → Hist
  | 0 => h
  | t + 1 => (σ₀ (hist σ₀ σ₁ h t), σ₁ (hist σ₀ σ₁ h t)) :: hist σ₀ σ₁ h t

/-- The action pair played in period `t` of the continuation. -/
def play (σ₀ σ₁ : Strat) (h : Hist) (t : ℕ) : Act × Act :=
  (σ₀ (hist σ₀ σ₁ h t), σ₁ (hist σ₀ σ₁ h t))

theorem hist_succ (σ₀ σ₁ : Strat) (h : Hist) (t : ℕ) :
    hist σ₀ σ₁ h (t + 1) = play σ₀ σ₁ h t :: hist σ₀ σ₁ h t := rfl

/-- DEFINITION. Continuation payoffs of the two individuals after history `h`. -/
def V₀ (T R P S δ : ℝ) (σ₀ σ₁ : Strat) (h : Hist) : ℝ :=
  disc δ (fun t => u T R P S (play σ₀ σ₁ h t).1 (play σ₀ σ₁ h t).2)

def V₁ (T R P S δ : ℝ) (σ₀ σ₁ : Strat) (h : Hist) : ℝ :=
  disc δ (fun t => u T R P S (play σ₀ σ₁ h t).2 (play σ₀ σ₁ h t).1)

/-- DEFINITION. Subgame-perfect equilibrium: after every history, neither individual gains
by switching to any other strategy. -/
def IsSPE (T R P S δ : ℝ) (σ₀ σ₁ : Strat) : Prop :=
  ∀ h : Hist, (∀ σ' : Strat, V₀ T R P S δ σ' σ₁ h ≤ V₀ T R P S δ σ₀ σ₁ h) ∧
    (∀ σ' : Strat, V₁ T R P S δ σ₀ σ' h ≤ V₁ T R P S δ σ₀ σ₁ h)

/-! ### Paths against grim trigger -/

theorem u_bound (T R P S : ℝ) (a b : Act) : |u T R P S a b| ≤ |T| + |R| + |P| + |S| := by
  cases a <;> cases b <;> simp only [u] <;>
    linarith [abs_nonneg T, abs_nonneg R, abs_nonneg P, abs_nonneg S]

theorem mem_hist_mono (σ₀ σ₁ : Strat) (h : Hist) {x : Act × Act} {t : ℕ}
    (hx : x ∈ hist σ₀ σ₁ h t) : ∀ s, t ≤ s → x ∈ hist σ₀ σ₁ h s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact hx
  | succ s _ ih => rw [hist_succ]; exact List.mem_cons_of_mem _ ih

/-- Against grim trigger, the opponent defects after every dirty history. -/
theorem grim_dirty {σ : Strat} {h : Hist} {t : ℕ} (hd : ¬ Clean (hist σ grim h t)) :
    (play σ grim h t).2 = D := by
  simp [play, grim, hd]

theorem grim_clean {σ : Strat} {h : Hist} {t : ℕ} (hc : Clean (hist σ grim h t)) :
    (play σ grim h t).2 = C := by
  simp [play, grim, hc]

/-- From a clean history, the record stays clean while the deviator cooperates. -/
theorem clean_while_cooperating {σ : Strat} {h : Hist} (hh : Clean h) :
    ∀ t, (∀ s, s < t → (play σ grim h s).1 = C) → Clean (hist σ grim h t) := by
  intro t
  induction t with
  | zero => intro _; exact hh
  | succ t ih =>
    intro hs
    have hct := ih (fun s hst => hs s (by omega))
    rw [hist_succ]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · have h1 := hs t (by omega)
      have h2 := grim_clean (σ := σ) hct
      exact Prod.ext h1 h2
    · exact hct x hx

/-- Once dirty, always dirty. -/
theorem dirty_persists {σ₀ σ₁ : Strat} {h : Hist} {t : ℕ} (hd : ¬ Clean (hist σ₀ σ₁ h t)) :
    ∀ s, t ≤ s → ¬ Clean (hist σ₀ σ₁ h s) := by
  intro s hs hc
  apply hd
  intro x hx
  exact hc x (mem_hist_mono σ₀ σ₁ h hx s hs)

/-! ### The payoff bound for a deviation -/

/-- The arithmetic core: a path paying `R` up to period `k`, `T` at `k`, and at most `P`
afterwards is worth at most `R / (1 - δ)` iff `T - R ≤ δ (T - P)` (the "if" direction). -/
theorem first_defection_bound (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {T R P : ℝ}
    (hcond : T - R ≤ δ * (T - P)) {x : ℕ → ℝ} {M : ℝ} (hx : ∀ t, |x t| ≤ M) (hM : |P| ≤ M)
    (k : ℕ) (hbefore : ∀ t, t < k → x t = R) (hat : x k = T)
    (hafter : ∀ t, k < t → x t ≤ P) : disc δ x ≤ R / (1 - δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  rw [disc_split hδ0 hδ1 hx k, Finset.sum_range_succ]
  have hfin : ∑ t ∈ range k, δ ^ t * x t = R * ∑ t ∈ range k, δ ^ t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht => by rw [hbefore t (Finset.mem_range.mp ht)]; ring
  have hgeom : ∑ t ∈ range k, δ ^ t = (1 - δ ^ k) / (1 - δ) := by
    have hne1 : δ - 1 ≠ 0 := by linarith
    have hne2 : 1 - δ ≠ 0 := by linarith
    rw [geom_sum_eq (by linarith : δ ≠ 1), div_eq_div_iff hne1 hne2]
    ring
  have htail : disc δ (fun t => x (t + (k + 1))) ≤ P / (1 - δ) := by
    rw [← disc_const hδ0 hδ1 P]
    exact disc_mono hδ0 hδ1 (fun t => hx _) (fun _ => hM) (fun t => hafter _ (by omega))
  rw [hfin, hgeom, hat]
  have hq : 0 ≤ δ ^ k := pow_nonneg hδ0 k
  have hstep : δ ^ (k + 1) * disc δ (fun t => x (t + (k + 1))) ≤ δ ^ (k + 1) * (P / (1 - δ)) :=
    mul_le_mul_of_nonneg_left htail (pow_nonneg hδ0 _)
  have hkey : R * ((1 - δ ^ k) / (1 - δ)) + δ ^ k * T + δ ^ (k + 1) * (P / (1 - δ)) ≤
      R / (1 - δ) := by
    have : R * ((1 - δ ^ k) / (1 - δ)) + δ ^ k * T + δ ^ (k + 1) * (P / (1 - δ)) =
        R / (1 - δ) + δ ^ k * ((T - R) - δ * (T - P)) / (1 - δ) := by
      have hne2 : 1 - δ ≠ 0 := by linarith
      rw [pow_succ]
      field_simp
      ring
    rw [this]
    have : δ ^ k * ((T - R) - δ * (T - P)) / (1 - δ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq (by linarith)) h1δ.le
    linarith
  linarith

theorem hM_P (T R P S : ℝ) : |P| ≤ |T| + |R| + |P| + |S| := by
  linarith [abs_nonneg T, abs_nonneg R, abs_nonneg S]

/-- PROVED. Grim trigger against grim trigger after a clean history pays `R / (1 - δ)`;
after a dirty history it pays `P / (1 - δ)`. -/
theorem grim_value (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T R P S : ℝ) (h : Hist) :
    (Clean h → V₀ T R P S δ grim grim h = R / (1 - δ)) ∧
      (¬ Clean h → V₀ T R P S δ grim grim h = P / (1 - δ)) := by
  constructor
  · intro hh
    have hall : ∀ t, Clean (hist grim grim h t) := by
      intro t
      induction t with
      | zero => exact hh
      | succ t ih =>
        rw [hist_succ]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [play, grim, ih]
        · exact ih x hx
    rw [V₀, ← disc_const hδ0 hδ1 R]
    unfold disc Games.Core.disc
    exact tsum_congr fun t => by simp [play, grim, hall t, u]
  · intro hh
    have hall : ∀ t, ¬ Clean (hist grim grim h t) :=
      fun t => dirty_persists (t := 0) hh t (Nat.zero_le t)
    rw [V₀, ← disc_const hδ0 hδ1 P]
    unfold disc Games.Core.disc
    exact tsum_congr fun t => by simp [play, grim, hall t, u]

theorem act_eq_D {a : Act} (h : a ≠ C) : a = D := by cases a <;> simp_all

/-- BRIDGE. If `T - R ≤ δ (T - P)` and `S ≤ P`, then after every history no strategy of
individual 0 earns more against grim trigger than grim trigger does. -/
theorem no_profitable_deviation₀ (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {T R P S : ℝ} (hSP : S ≤ P)
    (hcond : T - R ≤ δ * (T - P)) (σ : Strat) (h : Hist) :
    V₀ T R P S δ σ grim h ≤ V₀ T R P S δ grim grim h := by
  set M := |T| + |R| + |P| + |S|
  have hx : ∀ t, |u T R P S (play σ grim h t).1 (play σ grim h t).2| ≤ M :=
    fun t => u_bound T R P S _ _
  have hM : |P| ≤ M := hM_P T R P S
  have huD : ∀ a, u T R P S a D ≤ P := fun a => by cases a <;> simp [u, hSP]
  by_cases hh : Clean h
  · rw [(grim_value hδ0 hδ1 T R P S h).1 hh]
    by_cases hall : ∀ t, (play σ grim h t).1 = C
    · -- Never defects: the path is mutual cooperation.
      have hc : ∀ t, Clean (hist σ grim h t) :=
        fun t => clean_while_cooperating hh t (fun s _ => hall s)
      rw [V₀, ← disc_const hδ0 hδ1 R]
      apply le_of_eq
      unfold disc Games.Core.disc
      refine tsum_congr fun t => ?_
      show δ ^ t * u T R P S (play σ grim h t).1 (play σ grim h t).2 = δ ^ t * R
      rw [hall t, grim_clean (hc t)]; rfl
    · push Not at hall
      classical
      have hex : ∃ t, (play σ grim h t).1 = D := by
        obtain ⟨t, ht⟩ := hall
        exact ⟨t, act_eq_D ht⟩
      set k := Nat.find hex
      have hk : (play σ grim h k).1 = D := Nat.find_spec hex
      have hbefore : ∀ t, t < k → (play σ grim h t).1 = C := fun t ht =>
        by_contra fun hne => Nat.find_min hex ht (act_eq_D hne)
      have hcleank : ∀ t, t ≤ k → Clean (hist σ grim h t) := fun t ht =>
        clean_while_cooperating hh t (fun s hs => hbefore s (by omega))
      have hdirty : ¬ Clean (hist σ grim h (k + 1)) := by
        intro hc
        have := hc (play σ grim h k) (by rw [hist_succ]; exact List.mem_cons_self)
        rw [Prod.ext_iff] at this
        rw [hk] at this
        exact absurd this.1 (by simp)
      refine first_defection_bound hδ0 hδ1 hcond hx hM k ?_ ?_ ?_
      · intro t ht
        rw [hbefore t ht, grim_clean (hcleank t ht.le)]; rfl
      · rw [hk, grim_clean (hcleank k le_rfl)]; rfl
      · intro t ht
        rw [grim_dirty (dirty_persists hdirty t ht)]
        exact huD _
  · rw [(grim_value hδ0 hδ1 T R P S h).2 hh, V₀, ← disc_const hδ0 hδ1 P]
    refine disc_mono hδ0 hδ1 hx (fun _ => hM) (fun t => ?_)
    rw [grim_dirty (dirty_persists (t := 0) hh t (Nat.zero_le t))]
    exact huD _

/-- PROVED. After the empty history, "always defect" against grim trigger earns
`T + δ P / (1 - δ)`. -/
theorem alwaysDefect_value (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (T R P S : ℝ) :
    V₀ T R P S δ (fun _ => D) grim [] = T + δ * (P / (1 - δ)) := by
  have hx : ∀ t, |u T R P S (play (fun _ => D) grim [] t).1 (play (fun _ => D) grim [] t).2| ≤
      |T| + |R| + |P| + |S| := fun t => u_bound T R P S _ _
  have h0 : Clean (hist (fun _ => D) grim [] 0) := by simp [hist, Clean]
  have hdirty : ¬ Clean (hist (fun _ => D) grim [] 1) := by
    intro hc
    have := hc _ (by rw [hist_succ]; exact List.mem_cons_self)
    simp [play] at this
  have hx0 : u T R P S (play (fun _ => D) grim [] 0).1 (play (fun _ => D) grim [] 0).2 = T := by
    rw [grim_clean h0]; rfl
  have htail : disc δ (fun t => u T R P S (play (fun _ => D) grim [] (t + (0 + 1))).1
      (play (fun _ => D) grim [] (t + (0 + 1))).2) = P / (1 - δ) := by
    rw [← disc_const hδ0 hδ1 P]
    unfold disc Games.Core.disc
    refine tsum_congr fun t => ?_
    show δ ^ t * u T R P S (play (fun _ => D) grim [] (t + (0 + 1))).1
      (play (fun _ => D) grim [] (t + (0 + 1))).2 = δ ^ t * P
    rw [grim_dirty (dirty_persists hdirty (t + (0 + 1)) (by omega))]
    rfl
  rw [V₀, disc_split hδ0 hδ1 hx 0, Finset.sum_range_one, pow_zero, one_mul, zero_add, pow_one,
    hx0, htail]

/-! ### Individual 1, by symmetry -/

/-- Swap the two coordinates of every recorded pair. -/
def swapH (h : Hist) : Hist := h.map Prod.swap

theorem swapH_swapH (h : Hist) : swapH (swapH h) = h := by
  simp [swapH, List.map_map]

theorem clean_swapH (h : Hist) : Clean (swapH h) ↔ Clean h := by
  unfold Clean swapH
  constructor
  · intro hc x hx
    have := hc x.swap (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [← Prod.swap_swap x, this]; rfl
  · intro hc y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [hc x hx]; rfl

theorem grim_swapH (h : Hist) : grim (swapH h) = grim h := by
  simp only [grim, clean_swapH]

/-- Individual 1 deviating to `σ` against grim trigger is individual 0 deviating to
`σ ∘ swapH` in the mirrored record. -/
theorem hist_swap (σ : Strat) (h : Hist) :
    ∀ t, hist grim σ h t = swapH (hist (σ ∘ swapH) grim (swapH h) t) := by
  intro t
  induction t with
  | zero => simp [hist, swapH_swapH]
  | succ t ih =>
    rw [hist_succ, hist_succ]
    simp only [play]
    rw [ih]
    set H := hist (σ ∘ swapH) grim (swapH h) t
    have hg := grim_swapH H
    simp only [swapH, List.map_cons, Prod.swap_prod_mk, Function.comp] at hg ⊢
    rw [hg]

theorem V₁_eq_V₀_swap (T R P S δ : ℝ) (σ : Strat) (h : Hist) :
    V₁ T R P S δ grim σ h = V₀ T R P S δ (σ ∘ swapH) grim (swapH h) := by
  unfold V₁ V₀ disc Games.Core.disc
  refine tsum_congr fun t => ?_
  simp only [play, hist_swap σ h t, Function.comp, grim_swapH]

theorem grim_comp_swapH : grim ∘ swapH = grim := funext grim_swapH

/-! ### The theorem -/

/-- BRIDGE. In the infinitely repeated prisoner's dilemma with `S < P < R < T` and
discount factor `0 ≤ δ < 1`, the profile in which both individuals play grim trigger is a
subgame-perfect equilibrium iff `δ ≥ (T - R) / (T - P)`. -/
theorem grim_isSPE_iff (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {T R P S : ℝ}
    (hSP : S < P) (hPR : P < R) (hRT : R < T) :
    IsSPE T R P S δ grim grim ↔ (T - R) / (T - P) ≤ δ := by
  have hTP : 0 < T - P := by linarith
  rw [div_le_iff₀ hTP]
  constructor
  · intro hspe
    by_contra hlt
    push Not at hlt
    have hdev := (hspe []).1 (fun _ => D)
    rw [alwaysDefect_value hδ0 hδ1, (grim_value hδ0 hδ1 T R P S []).1 (by simp [Clean])] at hdev
    have h1δ : 0 < 1 - δ := by linarith
    have : T + δ * (P / (1 - δ)) - R / (1 - δ) = ((T - R) - δ * (T - P)) / (1 - δ) := by
      field_simp
      ring
    have : 0 < ((T - R) - δ * (T - P)) / (1 - δ) := div_pos (by linarith) h1δ
    linarith
  · intro hcond h
    refine ⟨fun σ => no_profitable_deviation₀ hδ0 hδ1 hSP.le (by linarith) σ h, fun σ => ?_⟩
    rw [V₁_eq_V₀_swap, V₁_eq_V₀_swap, grim_comp_swapH]
    exact no_profitable_deviation₀ hδ0 hδ1 hSP.le (by linarith) _ _

end

end Unification.Signalling.GameTheory.GrimTrigger

#print axioms Unification.Signalling.GameTheory.GrimTrigger.disc_split
#print axioms Unification.Signalling.GameTheory.GrimTrigger.first_defection_bound
#print axioms Unification.Signalling.GameTheory.GrimTrigger.grim_value
#print axioms Unification.Signalling.GameTheory.GrimTrigger.no_profitable_deviation₀
#print axioms Unification.Signalling.GameTheory.GrimTrigger.alwaysDefect_value
#print axioms Unification.Signalling.GameTheory.GrimTrigger.hist_swap
#print axioms Unification.Signalling.GameTheory.GrimTrigger.V₁_eq_V₀_swap
#print axioms Unification.Signalling.GameTheory.GrimTrigger.grim_isSPE_iff
