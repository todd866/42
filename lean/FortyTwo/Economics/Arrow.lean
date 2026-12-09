/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# Arrow's impossibility theorem

Finitely many voters `ι` (individuals) and finitely many alternatives `α` with at least three
elements. Each voter has a strict linear order on `α` (`Linear`); a social welfare function
`F` assigns to every profile of such orders a social *weak* order (`Weak`: complete and
transitive, ties allowed). The domain is every profile of strict linear orders.

* `WeakPareto F`: if every voter strictly prefers `a` to `b`, society strictly prefers `a` to
  `b`.
* `IIA F` (independence of irrelevant alternatives): if two profiles rank `a` against `b` the
  same way for every voter, the social ranking of `a` against `b` is the same.
* `IsDictator F d`: whenever `d` strictly prefers `a` to `b`, society strictly prefers `a`
  to `b`, at every profile.

## Main result

* `arrow`: with at least three alternatives, every social welfare function satisfying weak
  Pareto and IIA has a dictator. Equivalently (`arrow_impossibility`), no social welfare
  function satisfies weak Pareto, IIA and non-dictatorship.

Individual strict orders and social weak orders. Weak social orders cover the strict-output
version. The version with weak individual orders is not proved: a rule on weak profiles
restricted to strict ones keeps weak Pareto and IIA, but a dictator of the restriction need
not dictate on weak profiles.

The proof follows Geanakoplos's first proof (extremal lemma, pivotal voter, dictatorship off
the pivot alternative, then on it).

## References

* K. J. Arrow (1950), "A difficulty in the concept of social welfare", *Journal of Political
  Economy* 58(4), 328–346; K. J. Arrow (1951), *Social Choice and Individual Values*, Wiley.
* J. Geanakoplos (2005), "Three brief proofs of Arrow's impossibility theorem", *Economic
  Theory* 26(1), 211–215.

Prior art: Lean 3, Davidson and Souther (2021), `asouther4/lean-social-choice` (listed in
Mathlib's 1000-theorems file); Isabelle/HOL, Nipkow, "Social choice theory in HOL" (*J.
Automated Reasoning* 2009), Archive of Formal Proofs; Mizar, Wiedijk. No Lean 4 / current
Mathlib formalisation was found in searches on 9 Dec 2026. This module is an independent
re-proof in Lean 4.
-/

namespace FortyTwo.Economics.Arrow

/-- DEFINITION. A strict linear order (an individual's preference): `P a b` reads "`a` is
strictly preferred to `b`". -/
structure Linear (α : Type*) where
  P : α → α → Prop
  irrefl : ∀ a, ¬ P a a
  trans : ∀ {a b c}, P a b → P b c → P a c
  connex : ∀ {a b}, a ≠ b → P a b ∨ P b a

/-- DEFINITION. A weak order (a social ranking): complete and transitive. -/
structure Weak (α : Type*) where
  R : α → α → Prop
  total : ∀ a b, R a b ∨ R b a
  trans : ∀ {a b c}, R a b → R b c → R a c

variable {α ι : Type*}

namespace Linear

variable (L : Linear α) {a b : α}

lemma asymm (h : L.P a b) : ¬ L.P b a := fun h' => L.irrefl a (L.trans h h')

lemma P_iff_not (hab : a ≠ b) : L.P b a ↔ ¬ L.P a b :=
  ⟨fun h => L.asymm h, fun h => (L.connex hab).resolve_left h⟩

end Linear

namespace Weak

/-- DEFINITION. The strict part of a weak order. -/
def P (W : Weak α) (a b : α) : Prop := W.R a b ∧ ¬ W.R b a

variable (W : Weak α) {a b c : α}

lemma R_of_not_P (h : ¬ W.P a b) : W.R b a := by
  rcases W.total a b with h1 | h1
  · by_contra h2; exact h ⟨h1, h2⟩
  · exact h1

lemma P_trans (h1 : W.P a b) (h2 : W.P b c) : W.P a c :=
  ⟨W.trans h1.1 h2.1, fun h => h2.2 (W.trans h h1.1)⟩

lemma P_asymm (h : W.P a b) : ¬ W.P b a := fun h' => h.2 h'.1

lemma not_P_of_R (h : W.R a b) : ¬ W.P b a := fun h' => h'.2 h

end Weak

variable [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-! ### Axioms -/

/-- DEFINITION. Weak Pareto. -/
def WeakPareto (F : (ι → Linear α) → Weak α) : Prop :=
  ∀ π a b, (∀ i, (π i).P a b) → (F π).P a b

/-- DEFINITION. Independence of irrelevant alternatives. -/
def IIA (F : (ι → Linear α) → Weak α) : Prop :=
  ∀ π π' a b, (∀ i, (π i).P a b ↔ (π' i).P a b) → (∀ i, (π i).P b a ↔ (π' i).P b a) →
    ((F π).R a b ↔ (F π').R a b)

/-- DEFINITION. `d` is a dictator for `F`. -/
def IsDictator (F : (ι → Linear α) → Weak α) (d : ι) : Prop :=
  ∀ π a b, (π d).P a b → (F π).P a b

/-! ### Building strict orders from scores -/

/-- An injective code for alternatives, used to break ties between equal scores. -/
noncomputable def code (x : α) : ℕ := (Fintype.equivFin α x : ℕ)

lemma code_injective : Function.Injective (code (α := α)) := fun x y h =>
  (Fintype.equivFin α).injective (Fin.ext h)

/-- DEFINITION. The strict linear order "lower score first, ties broken by `code`". -/
noncomputable def lex (s : α → ℕ) : Linear α where
  P x y := s x < s y ∨ (s x = s y ∧ code x < code y)
  irrefl a := by omega
  trans := by intro a b c h1 h2; omega
  connex := by
    intro a b hab
    have : code a ≠ code b := fun h => hab (code_injective h)
    omega

lemma lex_P_of_lt {s : α → ℕ} {x y : α} (h : s x < s y) : (lex s).P x y := Or.inl h

lemma lex_not_P_of_lt {s : α → ℕ} {x y : α} (h : s y < s x) : ¬ (lex s).P x y := by
  show ¬ (s x < s y ∨ (s x = s y ∧ code x < code y)); omega

/-- DEFINITION. Scores putting `p, q, r` first, second, third, everyone else after. -/
def score3 (p q r : α) : α → ℕ := fun z => if z = p then 0 else if z = q then 1 else
  if z = r then 2 else 3

/-- DEFINITION. Scores putting `p, q` first and second and `b` last. -/
def score2bot (p q b : α) : α → ℕ := fun z => if z = p then 0 else if z = q then 1 else
  if z = b then 3 else 2

section scores
variable {p q r b : α}
@[simp] lemma score3_p : score3 p q r p = 0 := by simp [score3]
lemma score3_q (h : q ≠ p) : score3 p q r q = 1 := by simp [score3, h]
lemma score3_r (h1 : r ≠ p) (h2 : r ≠ q) : score3 p q r r = 2 := by simp [score3, h1, h2]
lemma score3_le (z : α) : score3 p q r z ≤ 3 := by unfold score3; split_ifs <;> omega
@[simp] lemma score2bot_p : score2bot p q b p = 0 := by simp [score2bot]
lemma score2bot_q (h : q ≠ p) : score2bot p q b q = 1 := by simp [score2bot, h]
lemma score2bot_b (h1 : b ≠ p) (h2 : b ≠ q) : score2bot p q b b = 3 := by
  simp [score2bot, h1, h2]
lemma score2bot_le (z : α) : score2bot p q b z ≤ 3 := by unfold score2bot; split_ifs <;> omega
end scores

variable {F : (ι → Linear α) → Weak α}

/-- IIA in the form used below: if all voters agree on `a` versus `b` (`a ≠ b`), so does
society's strict ranking. -/
lemma iia_R (hI : IIA F) {π π' : ι → Linear α} {a b : α} (hab : a ≠ b)
    (h : ∀ i, (π i).P a b ↔ (π' i).P a b) : (F π).R a b ↔ (F π').R a b := by
  apply hI π π' a b h
  intro i
  rw [(π i).P_iff_not hab, (π' i).P_iff_not hab, h i]

lemma iia_P (hI : IIA F) {π π' : ι → Linear α} {a b : α} (hab : a ≠ b)
    (h : ∀ i, (π i).P a b ↔ (π' i).P a b) : (F π).P a b ↔ (F π').P a b := by
  have h' : ∀ i, (π i).P b a ↔ (π' i).P b a := by
    intro i; rw [(π i).P_iff_not hab, (π' i).P_iff_not hab, h i]
  unfold Weak.P
  rw [iia_R hI hab h, iia_R hI (Ne.symm hab) h']

lemma exists_third (h3 : 3 ≤ Fintype.card α) (a b : α) : ∃ c, c ≠ a ∧ c ≠ b := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset α) ⊆ {a, b} := fun c _ => by
    by_cases hca : c = a
    · simp [hca]
    · simp [h c hca]
  have := Finset.card_le_card this
  rw [Finset.card_univ] at this
  have := Finset.card_le_two (a := a) (b := b)
  omega

/-! ### Step 1: the extremal lemma -/

/-- DEFINITION. Alternative `b` is at the top of voter `i`'s order in profile `π`. -/
def IsTop (L : Linear α) (b : α) : Prop := ∀ x, x ≠ b → L.P b x

open Classical in
/-- DEFINITION. Every voter keeps `b` at the extreme it occupies in `π`, and ranks `c` above
`a`. -/
noncomputable def liftProfile (π : ι → Linear α) (b c a : α) : ι → Linear α := fun i =>
  if IsTop (π i) b then lex (score3 b c a) else lex (score2bot c a b)

lemma extremal_core (hP : WeakPareto F) (hI : IIA F) (π : ι → Linear α) {a b c : α}
    (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (hext : ∀ i, IsTop (π i) b ∨ ∀ x, x ≠ b → (π i).P x b)
    (h1 : (F π).R a b) (h2 : (F π).R b c) : False := by
  set π' := liftProfile π b c a
  have eab : ∀ i, (π i).P a b ↔ (π' i).P a b := by
    intro i
    by_cases ht : IsTop (π i) b
    · have l : ¬ (π i).P a b := (π i).asymm (ht a hab)
      have r : ¬ (π' i).P a b := by
        simp only [π', liftProfile, if_pos ht]
        apply lex_not_P_of_lt
        rw [score3_p, score3_r hab hac]; omega
      tauto
    · have l : (π i).P a b := ((hext i).resolve_left ht) a hab
      have r : (π' i).P a b := by
        simp only [π', liftProfile, if_neg ht]
        apply lex_P_of_lt
        rw [score2bot_q hac, score2bot_b (Ne.symm hcb) (Ne.symm hab)]; omega
      tauto
  have ebc : ∀ i, (π i).P b c ↔ (π' i).P b c := by
    intro i
    by_cases ht : IsTop (π i) b
    · have l : (π i).P b c := ht c hcb
      have r : (π' i).P b c := by
        simp only [π', liftProfile, if_pos ht]
        apply lex_P_of_lt
        rw [score3_p, score3_q hcb]; omega
      tauto
    · have l : ¬ (π i).P b c := (π i).asymm (((hext i).resolve_left ht) c hcb)
      have r : ¬ (π' i).P b c := by
        simp only [π', liftProfile, if_neg ht]
        apply lex_not_P_of_lt
        rw [score2bot_p, score2bot_b (Ne.symm hcb) (Ne.symm hab)]; omega
      tauto
  have eca : ∀ i, (π' i).P c a := by
    intro i
    simp only [π', liftProfile]
    split_ifs
    · apply lex_P_of_lt; rw [score3_q hcb, score3_r hab hac]; omega
    · apply lex_P_of_lt; rw [score2bot_p, score2bot_q hac]; omega
  have h1' := (iia_R hI hab eab).1 h1
  have h2' := (iia_R hI (Ne.symm hcb) ebc).1 h2
  exact (F π').not_P_of_R ((F π').trans h1' h2') (hP π' c a eca)

/-- PROVED (extremal lemma). If every voter puts `b` at the top or at the bottom, society
puts `b` strictly at the top or strictly at the bottom. -/
lemma extremal (h3 : 3 ≤ Fintype.card α) (hP : WeakPareto F) (hI : IIA F)
    (π : ι → Linear α) (b : α) (hext : ∀ i, IsTop (π i) b ∨ ∀ x, x ≠ b → (π i).P x b) :
    (∀ x, x ≠ b → (F π).P b x) ∨ (∀ x, x ≠ b → (F π).P x b) := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, hab, ha⟩, ⟨c, hcb, hc⟩⟩ := h
  have h1 : (F π).R a b := (F π).R_of_not_P ha
  have h2 : (F π).R b c := (F π).R_of_not_P hc
  by_cases hac : a = c
  · subst hac
    obtain ⟨d, hda, hdb⟩ := exists_third h3 a b
    by_cases hbd : (F π).R b d
    · exact extremal_core hP hI π hab hdb (Ne.symm hda) hext h1 hbd
    · have hdb' : (F π).R d b := ((F π).total b d).resolve_left hbd
      exact extremal_core hP hI π hdb hab hda hext hdb' h2
  · exact extremal_core hP hI π hab hcb hac hext h1 h2

/-! ### Step 2: the pivotal voter -/

/-- An enumeration of the voters. -/
noncomputable def σ : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι

/-- DEFINITION. Scores putting `b` first, everyone else after. -/
def topScore (b : α) : α → ℕ := fun z => if z = b then 0 else 1
/-- DEFINITION. Scores putting `b` last. -/
def botScore (b : α) : α → ℕ := fun z => if z = b then 1 else 0

open Classical in
/-- DEFINITION. The profile in which the first `k` voters (in the enumeration) put `b` at
the top and the rest put `b` at the bottom. -/
noncomputable def sweep (b : α) (k : ℕ) : ι → Linear α := fun i =>
  if ((σ i : Fin _) : ℕ) < k then lex (topScore b) else lex (botScore b)

lemma sweep_top {b : α} {k : ℕ} {i : ι} (hi : ((σ i : Fin _) : ℕ) < k) :
    IsTop (sweep b k i) b := by
  intro x hx
  simp only [sweep, if_pos hi]
  apply lex_P_of_lt; simp [topScore, hx]

lemma sweep_bot {b : α} {k : ℕ} {i : ι} (hi : ¬ ((σ i : Fin _) : ℕ) < k) :
    ∀ x, x ≠ b → (sweep b k i).P x b := by
  intro x hx
  simp only [sweep, if_neg hi]
  apply lex_P_of_lt; simp [botScore, hx]

lemma sweep_ext (b : α) (k : ℕ) (i : ι) :
    IsTop (sweep b k i) b ∨ ∀ x, x ≠ b → (sweep b k i).P x b := by
  by_cases hi : ((σ i : Fin _) : ℕ) < k
  · exact Or.inl (sweep_top hi)
  · exact Or.inr (sweep_bot hi)

open Classical in
/-- DEFINITION. The profile used in step 3: voters before the pivot put `b` first, the pivot
ranks `a, b, c`, voters after the pivot put `b` last; every voter other than the pivot
keeps the order of `a` and `c` from `π`. -/
noncomputable def step3Profile (π : ι → Linear α) (b a c : α) (k : ℕ) : ι → Linear α :=
  fun i =>
    if ((σ i : Fin _) : ℕ) < k - 1 then
      (if (π i).P a c then lex (score3 b a c) else lex (score3 b c a))
    else if ((σ i : Fin _) : ℕ) = k - 1 then lex (score3 a b c)
    else (if (π i).P a c then lex (score2bot a c b) else lex (score2bot c a b))

/-- PROVED (pivotal voter). For every alternative `b` there is a voter `d` who (i) dictates
over every pair of alternatives other than `b`, and (ii) is pivotal for `b`: there are two
profiles differing only in `d`'s order, with `b` socially last in the first and socially
first in the second. -/
theorem exists_pivot (h3 : 3 ≤ Fintype.card α) (hP : WeakPareto F) (hI : IIA F) (b : α) :
    ∃ d : ι, (∀ π a c, a ≠ b → c ≠ b → (π d).P a c → (F π).P a c) ∧
      ∃ π₀ π₁ : ι → Linear α, (∀ i, i ≠ d → π₀ i = π₁ i) ∧
        (∀ x, x ≠ b → (F π₀).P x b) ∧ (∀ x, x ≠ b → (F π₁).P b x) := by
  classical
  set n := Fintype.card ι
  let topAt : ℕ → Prop := fun k => ∀ x, x ≠ b → (F (sweep b k)).P b x
  have hn : topAt n := fun x hx =>
    hP _ b x (fun i => sweep_top (by have := (σ i).isLt; omega) x hx)
  obtain ⟨x₀, hx₀, -⟩ := exists_third h3 b b
  have h0 : ¬ topAt 0 := by
    intro h
    have hbot := hP (sweep b 0) x₀ b (fun i => sweep_bot (Nat.not_lt_zero _) x₀ hx₀)
    exact (F _).P_asymm (h x₀ hx₀) hbot
  have hex : ∃ k, topAt k := ⟨n, hn⟩
  set k := Nat.find hex
  have hk : topAt k := Nat.find_spec hex
  have hk0 : k ≠ 0 := fun h => h0 (h ▸ hk)
  have hkn : k ≤ n := Nat.find_min' hex hn
  have hk1 : ¬ topAt (k - 1) := Nat.find_min hex (by omega)
  have hbot : ∀ x, x ≠ b → (F (sweep b (k - 1))).P x b :=
    (extremal h3 hP hI _ b (sweep_ext b (k - 1))).resolve_left hk1
  set d := (σ (ι := ι)).symm ⟨k - 1, by omega⟩
  have hσd : ((σ d : Fin _) : ℕ) = k - 1 := by simp [d]
  refine ⟨d, ?_, sweep b (k - 1), sweep b k, ?_, hbot, hk⟩
  · -- step 3: `d` dictates over pairs not involving `b`
    intro π a c hab hcb hac_d
    have hac : a ≠ c := fun h => (π d).irrefl a (h ▸ hac_d)
    set π' := step3Profile π b a c k
    -- (i) voters agree on `a` vs `b` with the profile just before the pivot
    have e1 : ∀ i, (π' i).P a b ↔ (sweep b (k - 1) i).P a b := by
      intro i
      by_cases hlt : ((σ i : Fin _) : ℕ) < k - 1
      · have r : ¬ (sweep b (k - 1) i).P a b := (sweep b (k - 1) i).asymm (sweep_top hlt a hab)
        have l : ¬ (π' i).P a b := by
          simp only [π', step3Profile, if_pos hlt]
          split_ifs
          · apply lex_not_P_of_lt; rw [score3_p, score3_q hab]; omega
          · apply lex_not_P_of_lt; rw [score3_p, score3_r hab hac]; omega
        tauto
      · have r : (sweep b (k - 1) i).P a b := sweep_bot hlt a hab
        have l : (π' i).P a b := by
          simp only [π', step3Profile, if_neg hlt]
          split_ifs
          · apply lex_P_of_lt; rw [score3_p, score3_q (Ne.symm hab)]; omega
          · apply lex_P_of_lt
            rw [score2bot_p, score2bot_b (Ne.symm hab) (Ne.symm hcb)]; omega
          · apply lex_P_of_lt
            rw [score2bot_q hac, score2bot_b (Ne.symm hcb) (Ne.symm hab)]; omega
        tauto
    -- (ii) voters agree on `b` vs `c` with the profile just after the pivot
    have e2 : ∀ i, (π' i).P b c ↔ (sweep b k i).P b c := by
      intro i
      by_cases hlt : ((σ i : Fin _) : ℕ) < k - 1
      · have r : (sweep b k i).P b c := sweep_top (by omega) c hcb
        have l : (π' i).P b c := by
          simp only [π', step3Profile, if_pos hlt]
          split_ifs
          · apply lex_P_of_lt; rw [score3_p, score3_r hcb (Ne.symm hac)]; omega
          · apply lex_P_of_lt; rw [score3_p, score3_q hcb]; omega
        tauto
      · by_cases heq : ((σ i : Fin _) : ℕ) = k - 1
        · have r : (sweep b k i).P b c := sweep_top (by omega) c hcb
          have l : (π' i).P b c := by
            simp only [π', step3Profile, if_neg hlt, if_pos heq]
            apply lex_P_of_lt
            rw [score3_q (Ne.symm hab), score3_r (Ne.symm hac) hcb]; omega
          tauto
        · have r : ¬ (sweep b k i).P b c :=
            (sweep b k i).asymm (sweep_bot (by omega) c hcb)
          have l : ¬ (π' i).P b c := by
            simp only [π', step3Profile, if_neg hlt, if_neg heq]
            split_ifs
            · apply lex_not_P_of_lt
              rw [score2bot_q (Ne.symm hac), score2bot_b (Ne.symm hab) (Ne.symm hcb)]; omega
            · apply lex_not_P_of_lt
              rw [score2bot_p, score2bot_b (Ne.symm hcb) (Ne.symm hab)]; omega
          tauto
    -- (iii) every voter ranks `a` vs `c` in `π'` as in `π`
    have e3 : ∀ i, (π i).P a c ↔ (π' i).P a c := by
      intro i
      by_cases heq : i = d
      · subst heq
        have : (π' d).P a c := by
          simp only [π', step3Profile, hσd, lt_irrefl, if_false, if_true]
          apply lex_P_of_lt; rw [score3_p, score3_r (Ne.symm hac) hcb]; omega
        tauto
      · have hne : ((σ i : Fin _) : ℕ) ≠ k - 1 := by
          intro h; apply heq
          apply σ.injective
          rw [Fin.ext_iff, h, hσd]
        by_cases hpac : (π i).P a c
        · have : (π' i).P a c := by
            simp only [π', step3Profile, if_pos hpac, if_neg hne]
            split_ifs
            · apply lex_P_of_lt; rw [score3_q hab, score3_r hcb (Ne.symm hac)]; omega
            · apply lex_P_of_lt; rw [score2bot_p, score2bot_q (Ne.symm hac)]; omega
          tauto
        · have : ¬ (π' i).P a c := by
            simp only [π', step3Profile, if_neg hpac, if_neg hne]
            split_ifs
            · apply lex_not_P_of_lt; rw [score3_q hcb, score3_r hab hac]; omega
            · apply lex_not_P_of_lt; rw [score2bot_p, score2bot_q hac]; omega
          tauto
    have sab : (F π').P a b := (iia_P hI hab e1).2 (hbot a hab)
    have sbc : (F π').P b c := (iia_P hI (Ne.symm hcb) e2).2 (hk c hcb)
    exact (iia_P hI hac e3).2 ((F π').P_trans sab sbc)
  · -- the two sweep profiles differ only at `d`
    intro i hi
    have hne : ((σ i : Fin _) : ℕ) ≠ k - 1 := by
      intro h; apply hi
      apply σ.injective
      rw [Fin.ext_iff, h, hσd]
    have : (((σ i : Fin _) : ℕ) < k - 1) ↔ (((σ i : Fin _) : ℕ) < k) := by omega
    simp only [sweep, this]

/-! ### Step 4: the pivot is a dictator -/

/-- BRIDGE (Arrow 1950, 1951). With at least three alternatives and finitely many voters,
every social welfare function on the full domain of strict individual orders with weak social
orders that satisfies weak Pareto and independence of irrelevant alternatives has a
dictator. -/
theorem arrow (h3 : 3 ≤ Fintype.card α) (hP : WeakPareto F) (hI : IIA F) :
    ∃ d, IsDictator F d := by
  have hne : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨b⟩ := hne
  obtain ⟨d, hdict, π₀, π₁, hdiff, hbot, htop⟩ := exists_pivot h3 hP hI b
  -- every pivot for another alternative `y` coincides with `d`
  have same : ∀ x, x ≠ b → ∀ y, y ≠ x → y ≠ b → ∀ d',
      (∀ π a c, a ≠ y → c ≠ y → (π d').P a c → (F π).P a c) → d' = d := by
    intro x hxb y hyx hyb d' hd'
    by_contra hne
    rcases (π₀ d').connex hxb with h | h
    · have := hd' π₁ x b (Ne.symm hyx) (Ne.symm hyb) (hdiff d' hne ▸ h)
      exact (F π₁).P_asymm (htop x hxb) this
    · have := hd' π₀ b x (Ne.symm hyb) (Ne.symm hyx) h
      exact (F π₀).P_asymm (hbot x hxb) this
  refine ⟨d, ?_⟩
  intro π a c hac
  have hac' : a ≠ c := fun h => (π d).irrefl a (h ▸ hac)
  by_cases hab : a = b
  · subst hab
    obtain ⟨y, hyc, hya⟩ := exists_third h3 c a
    obtain ⟨d', hd', -⟩ := exists_pivot h3 hP hI y
    have := same c (Ne.symm hac') y hyc hya d' hd'
    subst this
    exact hd' π a c (Ne.symm hya) (Ne.symm hyc) hac
  · by_cases hcb : c = b
    · subst hcb
      obtain ⟨y, hya, hyc⟩ := exists_third h3 a c
      obtain ⟨d', hd', -⟩ := exists_pivot h3 hP hI y
      have := same a hac' y hya hyc d' hd'
      subst this
      exact hd' π a c (Ne.symm hya) (Ne.symm hyc) hac
    · exact hdict π a c hab hcb hac

/-- BRIDGE (Arrow's impossibility theorem; Arrow 1950, 1951). With at least three alternatives, no social
welfare function satisfies weak Pareto, independence of irrelevant alternatives and
non-dictatorship. -/
theorem arrow_impossibility (h3 : 3 ≤ Fintype.card α) :
    ¬ ∃ F : (ι → Linear α) → Weak α, WeakPareto F ∧ IIA F ∧ ∀ d, ¬ IsDictator F d := by
  rintro ⟨F, hP, hI, hnd⟩
  obtain ⟨d, hd⟩ := arrow h3 hP hI
  exact hnd d hd

/-! ### The hypotheses are consistent -/

/-- DEFINITION. The weak order induced by a strict linear order. -/
def Linear.toWeak (L : Linear α) : Weak α where
  R a b := a = b ∨ L.P a b
  total a b := by
    by_cases h : a = b
    · exact Or.inl (Or.inl h)
    · rcases L.connex h with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr h')
  trans := by
    rintro a b c (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr (L.trans h1 h2)

lemma Linear.toWeak_P (L : Linear α) {a b : α} : L.toWeak.P a b ↔ L.P a b := by
  constructor
  · rintro ⟨(rfl | h), h2⟩
    · exact absurd (Or.inl rfl) h2
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | h')
    · exact L.irrefl _ h
    · exact L.asymm h h'

/-- PROVED (consistency of the hypotheses). The dictatorship of any voter `d` satisfies weak
Pareto and IIA, so `arrow` is not vacuous. -/
theorem dictatorship_satisfies (d : ι) :
    WeakPareto (fun π : ι → Linear α => (π d).toWeak) ∧
      IIA (fun π : ι → Linear α => (π d).toWeak) ∧
      IsDictator (fun π : ι → Linear α => (π d).toWeak) d := by
  refine ⟨fun π a b h => (Linear.toWeak_P _).2 (h d), ?_, fun π a b h => (Linear.toWeak_P _).2 h⟩
  intro π π' a b h _
  show (a = b ∨ (π d).P a b) ↔ (a = b ∨ (π' d).P a b)
  rw [h d]

end FortyTwo.Economics.Arrow
