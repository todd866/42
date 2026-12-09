/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Economics.Arrow

/-!
# The Gibbard–Satterthwaite theorem

Finitely many voters `ι` (individuals), finitely many alternatives `α` with at least three
elements, strict preferences (`Arrow.Linear`), full domain. A social choice function
`f : (ι → Linear α) → α` picks one alternative at every profile.

* `StrategyProof f`: no voter ever obtains an alternative she strictly prefers (by her true
  order) by reporting a different order, whatever the others report.
* `IsDictatorial f`: some voter `d` always obtains her top alternative.

## Main results

* `gibbard_satterthwaite`: every onto, strategy-proof social choice function on at least
  three alternatives is dictatorial.
* `dictatorship_onto_strategyproof`: conversely every dictatorship is onto and
  strategy-proof (the hypotheses are consistent).

## Proof

The reduction to Arrow's theorem (`FortyTwo.Economics.Arrow.arrow`), as in the textbook
derivation of Gibbard–Satterthwaite from Arrow [verify: e.g. Reny 2001 proves both jointly;
this module uses the reduction instead]:

1. strategy-proofness gives Maskin monotonicity (`monotone`), changing one voter at a time;
2. with ontoness this gives unanimity and Pareto efficiency of the chosen alternative;
3. ranking `a` above `b` socially iff `f` picks `a` once every voter lifts `{a, b}` to the
   top of her order (keeping the order inside and outside) defines a social welfare
   function (`swf`) that is a weak order, satisfies weak Pareto and IIA;
4. Arrow gives a dictator for `swf`, and monotonicity shows she is a dictator for `f`.

## References

* A. Gibbard (1973), "Manipulation of voting schemes: a general result", *Econometrica*
  41(4), 587–601.
* M. A. Satterthwaite (1975), "Strategy-proofness and Arrow's conditions", *Journal of
  Economic Theory* 10(2), 187–217.
* P. J. Reny (2001), "Arrow's theorem and the Gibbard–Satterthwaite theorem: a unified
  approach", *Economics Letters* 70(1), 99–105.
-/

namespace FortyTwo.Economics.GibbardSatterthwaite

open FortyTwo.Economics.Arrow

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

/-- DEFINITION. Strategy-proofness. -/
def StrategyProof (f : (ι → Linear α) → α) : Prop :=
  ∀ (π : ι → Linear α) (i : ι) (L : Linear α), ¬ (π i).P (f (Function.update π i L)) (f π)

/-- DEFINITION. `f` is onto. -/
def Onto (f : (ι → Linear α) → α) : Prop := Function.Surjective f

/-- DEFINITION. `f` is dictatorial: some voter always gets her top alternative. -/
def IsDictatorial (f : (ι → Linear α) → α) : Prop :=
  ∃ d, ∀ π x, x ≠ f π → (π d).P (f π) x

omit [Fintype α] [DecidableEq α] in
/-- PROVED (helper). Two strict orders with the same relation are equal. -/
lemma linear_ext {L L' : Linear α} (h : ∀ x y, L.P x y ↔ L'.P x y) : L = L' := by
  obtain ⟨P, _, _, _⟩ := L
  obtain ⟨P', _, _, _⟩ := L'
  have : P = P' := funext fun x => funext fun y => propext (h x y)
  subst this
  rfl

/-! ### Lifting a set of alternatives to the top -/

omit [Fintype α] [DecidableEq α] in
/-- DEFINITION. Move the alternatives satisfying `S` to the top of `L`, keeping the order
of `L` inside `S` and outside `S`. -/
def liftTop (L : Linear α) (S : α → Prop) : Linear α where
  P x y := (S x ∧ ¬ S y) ∨ ((S x ↔ S y) ∧ L.P x y)
  irrefl a := by
    rintro (⟨h1, h2⟩ | ⟨-, h⟩)
    · exact h2 h1
    · exact L.irrefl a h
  trans := by
    intro a b c h1 h2
    rcases h1 with ⟨ha, hb⟩ | ⟨hab, pab⟩ <;> rcases h2 with ⟨hb', hc⟩ | ⟨hbc, pbc⟩
    · exact absurd hb' hb
    · exact Or.inl ⟨ha, fun hc => hb (hbc.2 hc)⟩
    · exact Or.inl ⟨hab.2 hb', hc⟩
    · exact Or.inr ⟨hab.trans hbc, L.trans pab pbc⟩
  connex := by
    intro a b hab
    by_cases ha : S a <;> by_cases hb : S b
    · rcases L.connex hab with h | h
      · exact Or.inl (Or.inr ⟨iff_of_true ha hb, h⟩)
      · exact Or.inr (Or.inr ⟨iff_of_true hb ha, h⟩)
    · exact Or.inl (Or.inl ⟨ha, hb⟩)
    · exact Or.inr (Or.inl ⟨hb, ha⟩)
    · rcases L.connex hab with h | h
      · exact Or.inl (Or.inr ⟨iff_of_false ha hb, h⟩)
      · exact Or.inr (Or.inr ⟨iff_of_false hb ha, h⟩)

omit [Fintype α] [DecidableEq α] in
/-- PROVED (helper). Inside the lifted set, the lifted order agrees with the original. -/
lemma liftTop_P_both {L : Linear α} {S : α → Prop} {x y : α} (hx : S x) (hy : S y) :
    (liftTop L S).P x y ↔ L.P x y := by
  show ((S x ∧ ¬ S y) ∨ ((S x ↔ S y) ∧ L.P x y)) ↔ L.P x y
  constructor
  · rintro (⟨-, h⟩ | ⟨-, h⟩)
    · exact absurd hy h
    · exact h
  · intro h; exact Or.inr ⟨iff_of_true hx hy, h⟩

omit [Fintype α] [DecidableEq α] in
/-- PROVED (helper). The lifted order puts every member of the set above every non-member. -/
lemma liftTop_P_in_out {L : Linear α} {S : α → Prop} {x y : α} (hx : S x) (hy : ¬ S y) :
    (liftTop L S).P x y := Or.inl ⟨hx, hy⟩

/-- DEFINITION. Lift `S` to the top of every voter's order. -/
def liftP (π : ι → Linear α) (S : α → Prop) : ι → Linear α := fun i => liftTop (π i) S

/-- DEFINITION. The pair `{a, b}` as a predicate. -/
def pair (a b : α) : α → Prop := fun z => z = a ∨ z = b

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
/-- PROVED (helper). Lifting `{a, b}` does not depend on the order of `a` and `b`. -/
lemma liftP_pair_comm (π : ι → Linear α) (a b : α) : liftP π (pair a b) = liftP π (pair b a) := by
  funext i
  apply linear_ext
  intro x y
  show ((pair a b x ∧ ¬ pair a b y) ∨ ((pair a b x ↔ pair a b y) ∧ (π i).P x y)) ↔
    ((pair b a x ∧ ¬ pair b a y) ∨ ((pair b a x ↔ pair b a y) ∧ (π i).P x y))
  simp only [pair, or_comm]

/-! ### Consequences of strategy-proofness -/

variable {f : (ι → Linear α) → α}

/-- PROVED (helper; Maskin monotonicity from strategy-proofness, one voter). -/
lemma monotone_one (hsp : StrategyProof f) {π : ι → Linear α} {i : ι} {L : Linear α} {a : α}
    (ha : f π = a) (h : ∀ x, (π i).P a x → L.P a x) : f (Function.update π i L) = a := by
  by_contra hne
  set b := f (Function.update π i L)
  have h1 := hsp π i L
  rw [ha] at h1
  have hab : (π i).P a b := ((π i).P_iff_not hne).2 h1
  have h2 := hsp (Function.update π i L) i (π i)
  rw [Function.update_idem, Function.update_eq_self, ha, Function.update_self] at h2
  exact h2 (h b hab)

/-- PROVED (helper; Maskin monotonicity). If `f` picks `a` at `π`, and at `π'` every voter ranks `a`
above every alternative she ranked it above at `π`, then `f` picks `a` at `π'`. -/
lemma monotone (hsp : StrategyProof f) {π π' : ι → Linear α} {a : α} (ha : f π = a)
    (h : ∀ i x, (π i).P a x → (π' i).P a x) : f π' = a := by
  classical
  let mix : Finset ι → ι → Linear α := fun s i => if i ∈ s then π' i else π i
  have key : ∀ s : Finset ι, f (mix s) = a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [mix] using ha
    | insert j s hj ih =>
      have heq : mix (insert j s) = Function.update (mix s) j (π' j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [mix]
        · simp [mix, hij, Function.update_of_ne hij]
      rw [heq]
      apply monotone_one hsp ih
      intro x hx
      have : mix s j = π j := by simp [mix, hj]
      rw [this] at hx
      exact h j x hx
  have := key Finset.univ
  simpa [mix] using this

/-- PROVED (helper). Onto and strategy-proof: if every voter ranks `a` first, `f` picks `a`. -/
lemma unanimous (hon : Onto f) (hsp : StrategyProof f) {π : ι → Linear α} {a : α}
    (h : ∀ i x, x ≠ a → (π i).P a x) : f π = a := by
  obtain ⟨π₀, h₀⟩ := hon a
  apply monotone hsp h₀
  intro i x hx
  exact h i x (fun e => (π₀ i).irrefl a (e ▸ hx))

/-- PROVED (helper). If `f` picks `x` and `x` is lifted (with others) to the top, `f` still picks `x`. -/
lemma pick_lift (hsp : StrategyProof f) {π : ι → Linear α} {S : α → Prop} {x : α}
    (hx : f π = x) (hS : S x) : f (liftP π S) = x := by
  apply monotone hsp hx
  intro i y hy
  by_cases hSy : S y
  · exact (liftTop_P_both hS hSy).2 hy
  · exact liftTop_P_in_out hS hSy

/-- PROVED (helper). If `f` picks `x ∈ S` after lifting `T ⊇ S`, it picks `x` after lifting `S`. -/
lemma pick_restrict (hsp : StrategyProof f) {π : ι → Linear α} {S T : α → Prop} {x : α}
    (hx : f (liftP π T) = x) (hSx : S x) (hST : ∀ z, S z → T z) : f (liftP π S) = x := by
  apply monotone hsp hx
  intro i y hy
  by_cases hSy : S y
  · exact (liftTop_P_both hSx hSy).2 ((liftTop_P_both (hST x hSx) (hST y hSy)).1 hy)
  · exact liftTop_P_in_out hSx hSy

/-- PROVED (helper). Onto and strategy-proof: an alternative every voter ranks below another one is
never chosen. -/
lemma pareto_ne (hon : Onto f) (hsp : StrategyProof f) {π : ι → Linear α} {a b : α}
    (hab : a ≠ b) (h : ∀ i, (π i).P a b) : f π ≠ b := by
  intro hb
  have h1 : f (liftP π (pair a b)) = b := pick_lift hsp hb (Or.inr rfl)
  have h2 : f (liftP π (pair a b)) = a := by
    apply unanimous hon hsp
    intro i x hx
    by_cases hxb : x = b
    · rw [hxb]
      exact (liftTop_P_both (L := π i) (S := pair a b) (Or.inl rfl) (Or.inr rfl)).2 (h i)
    · exact liftTop_P_in_out (Or.inl rfl) (by rintro (e | e) <;> contradiction)
  exact hab (h2.symm.trans h1)

/-- PROVED (helper). After lifting a nonempty `S`, `f` picks an element of `S`. -/
lemma pick_mem (hon : Onto f) (hsp : StrategyProof f) (π : ι → Linear α) {S : α → Prop}
    {y : α} (hy : S y) : S (f (liftP π S)) := by
  by_contra hx
  apply pareto_ne hon hsp (π := liftP π S) (a := y) (b := f (liftP π S))
    (fun e => hx (e ▸ hy)) (fun i => liftTop_P_in_out hy hx) rfl

/-- PROVED (helper). After lifting `{a, b}`, an onto, strategy-proof rule picks `a` or `b`. -/
lemma pick_pair (hon : Onto f) (hsp : StrategyProof f) (π : ι → Linear α) (a b : α) :
    f (liftP π (pair a b)) = a ∨ f (liftP π (pair a b)) = b :=
  pick_mem hon hsp π (S := pair a b) (Or.inl rfl)

/-! ### The induced social welfare function -/

/-- DEFINITION. The social weak order induced by `f`: `a` is ranked at least as high as `b`
iff `a = b` or `f` picks `a` once every voter lifts `{a, b}` to the top. -/
def swf (hon : Onto f) (hsp : StrategyProof f)
    (π : ι → Linear α) : Weak α where
  R a b := a = b ∨ f (liftP π (pair a b)) = a
  total a b := by
    by_cases hab : a = b
    · exact Or.inl (Or.inl hab)
    · rcases pick_pair hon hsp π a b with h | h
      · exact Or.inl (Or.inr h)
      · right; right; rw [liftP_pair_comm]; exact h
  trans := by
    intro a b c h1 h2
    by_cases hab : a = b
    · subst hab; exact h2
    by_cases hbc : b = c
    · subst hbc; exact h1
    by_cases hac : a = c
    · exact Or.inl hac
    have h1' : f (liftP π (pair a b)) = a := h1.resolve_left hab
    have h2' : f (liftP π (pair b c)) = b := h2.resolve_left hbc
    right
    rcases pick_pair hon hsp π a c with h | h
    · exact h
    · exfalso
      -- a three-cycle: lift `{a, b, c}`
      let T : α → Prop := fun z => z = a ∨ z = b ∨ z = c
      have hT := pick_mem hon hsp π (S := T) (Or.inl rfl)
      rcases hT with hx | hx | hx
      · have := pick_restrict hsp hx (S := pair a c) (Or.inl rfl)
          (by rintro z (e | e) <;> simp [T, e])
        exact hac (this.symm.trans h)
      · have := pick_restrict hsp hx (S := pair a b) (Or.inr rfl)
          (by rintro z (e | e) <;> simp [T, e])
        exact hab (h1'.symm.trans this)
      · have := pick_restrict hsp hx (S := pair b c) (Or.inr rfl)
          (by rintro z (e | e) <;> simp [T, e])
        exact hbc (h2'.symm.trans this)

/-- PROVED (helper). The induced social order strictly prefers `a` to `b` iff the rule
picks `a` after lifting `{a, b}`. -/
lemma swf_P_iff (hon : Onto f) (hsp : StrategyProof f)
    (π : ι → Linear α) {a b : α} (hab : a ≠ b) :
    (swf hon hsp π).P a b ↔ f (liftP π (pair a b)) = a := by
  show ((a = b ∨ f (liftP π (pair a b)) = a) ∧ ¬ (b = a ∨ f (liftP π (pair b a)) = b)) ↔ _
  rw [← liftP_pair_comm]
  constructor
  · rintro ⟨h | h, -⟩
    · exact absurd h hab
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (e | e)
    · exact hab e.symm
    · exact hab (h.symm.trans e)

omit [DecidableEq ι] in
/-- PROVED (helper). An onto social choice function on at least three alternatives has a
voter. -/
lemma nonempty_voters (hon : Onto f) (h3 : 3 ≤ Fintype.card α) : Nonempty ι := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  obtain ⟨a⟩ : Nonempty α := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨b, hba, -⟩ := exists_third h3 a a
  obtain ⟨πa, ha⟩ := hon a
  obtain ⟨πb, hb⟩ := hon b
  have : πa = πb := funext fun i => isEmptyElim i
  rw [this, hb] at ha
  exact hba ha

/-- PROVED (helper). The induced social order satisfies weak Pareto. -/
lemma swf_pareto (hon : Onto f) (hsp : StrategyProof f) (h3 : 3 ≤ Fintype.card α) :
    WeakPareto (swf hon hsp) := by
  intro π a b h
  obtain ⟨i₀⟩ := nonempty_voters hon h3
  have hab : a ≠ b := fun e => (π i₀).irrefl a (e ▸ h i₀)
  rw [swf_P_iff hon hsp π hab]
  have hne : f (liftP π (pair a b)) ≠ b :=
    pareto_ne hon hsp hab (fun i =>
      (liftTop_P_both (L := π i) (S := pair a b) (Or.inl rfl) (Or.inr rfl)).2 (h i))
  exact (pick_pair hon hsp π a b).resolve_right hne

/-- PROVED (helper). The induced social order satisfies independence of irrelevant
alternatives. -/
lemma swf_iia (hon : Onto f) (hsp : StrategyProof f) :
    IIA (swf hon hsp) := by
  intro π π' a b h _
  show (a = b ∨ f (liftP π (pair a b)) = a) ↔ (a = b ∨ f (liftP π' (pair a b)) = a)
  by_cases hab : a = b
  · simp [hab]
  have key : ∀ σ σ' : ι → Linear α, (∀ i, (σ i).P a b ↔ (σ' i).P a b) →
      f (liftP σ (pair a b)) = a → f (liftP σ' (pair a b)) = a := by
    intro σ σ' hσ hf
    apply monotone hsp hf
    intro i x hx
    by_cases hxS : pair a b x
    · rcases hxS with rfl | rfl
      · exact absurd hx ((liftP σ (pair x b) i).irrefl x)
      · exact (liftTop_P_both (L := σ' i) (S := pair a x) (Or.inl rfl) (Or.inr rfl)).2
          ((hσ i).1 ((liftTop_P_both (L := σ i) (S := pair a x) (Or.inl rfl) (Or.inr rfl)).1 hx))
    · exact liftTop_P_in_out (Or.inl rfl) hxS
  constructor
  · rintro (e | e)
    · exact absurd e hab
    · exact Or.inr (key π π' h e)
  · rintro (e | e)
    · exact absurd e hab
    · exact Or.inr (key π' π (fun i => (h i).symm) e)

/-- BRIDGE (Gibbard 1973; Satterthwaite 1975), proved here. With at least three
alternatives, finitely many voters and strict preferences on the full domain, every onto,
strategy-proof social choice function is dictatorial. -/
theorem gibbard_satterthwaite (h3 : 3 ≤ Fintype.card α) (hon : Onto f)
    (hsp : StrategyProof f) : IsDictatorial f := by
  obtain ⟨d, hd⟩ := arrow h3 (swf_pareto hon hsp h3) (swf_iia hon hsp)
  refine ⟨d, fun π x hx => ?_⟩
  rcases (π d).connex (Ne.symm hx) with h | h
  · exact h
  · exfalso
    have h1 := (swf_P_iff hon hsp π hx).1 (hd π x (f π) h)
    have h2 := pick_lift hsp (π := π) (S := pair x (f π)) rfl (Or.inr rfl)
    exact hx (h1.symm.trans h2)

/-! ### The hypotheses are consistent -/

omit [DecidableEq α] in
/-- PROVED (helper). Every strict order on a finite nonempty set has a top element. -/
lemma exists_top (L : Linear α) [Nonempty α] : ∃ t, ∀ x, x ≠ t → L.P t x := by
  classical
  obtain ⟨t, -, ht⟩ := Finset.exists_max_image Finset.univ
    (fun x => (Finset.univ.filter (fun y => L.P x y)).card) Finset.univ_nonempty
  refine ⟨t, fun x hx => ?_⟩
  rcases L.connex hx with h | h
  · -- `x` above `t`: then `x` has strictly more alternatives below it
    exfalso
    have hsub : Finset.univ.filter (fun y => L.P t y) ⊂ Finset.univ.filter (fun y => L.P x y) := by
      refine Finset.ssubset_iff_of_subset (fun y hy => ?_) |>.2 ⟨t, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact L.trans h hy
      · simp [h]
      · simp [L.irrefl]
    exact absurd (ht x (Finset.mem_univ _)) (not_le.2 (Finset.card_lt_card hsub))
  · exact h

/-- DEFINITION. The top alternative of a strict order. -/
noncomputable def top [Nonempty α] (L : Linear α) : α := Classical.choose (exists_top L)

omit [DecidableEq α] in
/-- PROVED (helper). The top element is above every other alternative. -/
lemma top_spec [Nonempty α] (L : Linear α) : ∀ x, x ≠ top L → L.P (top L) x :=
  Classical.choose_spec (exists_top L)

/-- PROVED (non-vacuity). The dictatorship of any voter is onto and strategy-proof. -/
theorem dictatorship_onto_strategyproof [Nonempty α] (d : ι) :
    Onto (fun π : ι → Linear α => top (π d)) ∧
      StrategyProof (fun π : ι → Linear α => top (π d)) := by
  constructor
  · intro a
    refine ⟨fun _ => lex (topScore a), ?_⟩
    by_contra hne
    have h1 := top_spec (lex (topScore a)) a (Ne.symm hne)
    have hne' : top (lex (topScore a)) ≠ a := hne
    have h2 : (lex (topScore a)).P a (top (lex (topScore a))) :=
      lex_P_of_lt (by simp [topScore, hne'])
    exact (lex (topScore a)).asymm h1 h2
  · intro π i L
    simp only
    by_cases hid : d = i
    · subst hid
      rw [Function.update_self]
      by_cases he : top L = top (π d)
      · rw [he]; exact (π d).irrefl _
      · exact (π d).asymm (top_spec (π d) _ he)
    · rw [Function.update_of_ne hid]
      exact (π i).irrefl _

end FortyTwo.Economics.GibbardSatterthwaite
