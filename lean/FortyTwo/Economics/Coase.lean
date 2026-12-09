/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib

/-!
# The Coase theorem: a finite bargaining version

Two individuals (say a rancher and a farmer) are affected by a choice of action `a` from a
finite set (how many cattle roam, where a fence goes). Their payoffs in money are `v₁ a` and
`v₂ a`; utility is transferable. The assignment of rights fixes the *default* action `d`: the
action the rights holder can insist on if no agreement is reached (for instance, her favourite
action). The two may instead agree on an action `a` together with a money transfer `t` from the
second to the first; an agreement costs `k ≥ 0` in transaction costs, split equally (with
transferable utility the split does not matter).

Write `a*` for an action maximising joint welfare `v₁ + v₂`, and `S = W(a*) - W(d)` for the
surplus from bargaining away from the default.

## Main results

* `coase_theorem`: with no transaction costs, whatever the default `d` (whatever the
  assignment of rights), a Pareto-efficient, individually rational outcome exists, and every
  Pareto-efficient outcome takes a welfare-maximising action. Rights change only the payoffs:
  `split_payoffs` shows the surplus-splitting agreement pays the first individual `v₁ d + S/2`.
* `efficient_of_surplus_gt_cost`: with transaction cost `k < S`, every Pareto-efficient outcome
  takes a welfare-maximising action.
* `inefficiency_persists`: with `0 < S < k`, every individually rational outcome is "no deal",
  so the inefficient default stays; and "no deal" is Pareto efficient.

At `S = k` exactly, both an agreement and no agreement are Pareto efficient; the theorem
statements leave that knife-edge case out.

## References

* R. H. Coase (1960), "The problem of social cost", *Journal of Law and Economics* 3, 1–44.
* G. J. Stigler (1966), *The Theory of Price*, 3rd ed., p. 113 [verify], where the name
  "Coase theorem" and the zero-transaction-cost formulation appear.
-/

namespace FortyTwo.Economics.Coase

variable {A : Type*}

/-- DEFINITION. Money payoffs of the two individuals for each action. -/
structure Problem (A : Type*) where
  v₁ : A → ℝ
  v₂ : A → ℝ

/-- DEFINITION. Outcomes of bargaining: no agreement (the default action stands), or an
agreement on action `a` with transfer `t` from the second individual to the first. -/
inductive Outcome (A : Type*)
  | noDeal : Outcome A
  | deal : A → ℝ → Outcome A

namespace Problem

variable (P : Problem A) (d : A) (k : ℝ)

/-- DEFINITION. Joint welfare of an action. -/
def welfare (a : A) : ℝ := P.v₁ a + P.v₂ a

/-- DEFINITION. An action maximises joint welfare. -/
def Efficient (a : A) : Prop := ∀ b, P.welfare b ≤ P.welfare a

/-- DEFINITION. The action taken in an outcome. -/
def action : Outcome A → A
  | .noDeal => d
  | .deal a _ => a

/-- DEFINITION. First individual's payoff. -/
noncomputable def pay₁ : Outcome A → ℝ
  | .noDeal => P.v₁ d
  | .deal a t => P.v₁ a + t - k / 2

/-- DEFINITION. Second individual's payoff. -/
noncomputable def pay₂ : Outcome A → ℝ
  | .noDeal => P.v₂ d
  | .deal a t => P.v₂ a - t - k / 2

/-- DEFINITION. Individual rationality: each does at least as well as under the default. -/
def IR (o : Outcome A) : Prop := P.v₁ d ≤ P.pay₁ d k o ∧ P.v₂ d ≤ P.pay₂ d k o

/-- DEFINITION. `o'` Pareto-dominates `o`. -/
def Dominates (o' o : Outcome A) : Prop :=
  P.pay₁ d k o ≤ P.pay₁ d k o' ∧ P.pay₂ d k o ≤ P.pay₂ d k o' ∧
    (P.pay₁ d k o < P.pay₁ d k o' ∨ P.pay₂ d k o < P.pay₂ d k o')

/-- DEFINITION. Pareto efficiency among all outcomes. -/
def ParetoEfficient (o : Outcome A) : Prop := ¬ ∃ o', P.Dominates d k o' o

/-- DEFINITION (unfolded, `rfl`). Joint payoff with no deal is `W(d)`. -/
lemma joint_noDeal : P.pay₁ d k .noDeal + P.pay₂ d k .noDeal = P.welfare d := rfl

/-- PROVED (helper). Joint payoff of a deal on `a` is `W(a) - k`. -/
lemma joint_deal (a : A) (t : ℝ) :
    P.pay₁ d k (.deal a t) + P.pay₂ d k (.deal a t) = P.welfare a - k := by
  simp only [pay₁, pay₂, welfare]; ring

/-- PROVED (helper). With transferable utility, any outcome whose joint payoff is below that
of an agreement on `a` is Pareto-dominated (split the difference). -/
lemma not_pareto_of_joint_lt {a : A} {o : Outcome A}
    (h : P.pay₁ d k o + P.pay₂ d k o < P.welfare a - k) : ¬ P.ParetoEfficient d k o := by
  intro hPE
  apply hPE
  set δ := P.welfare a - k - (P.pay₁ d k o + P.pay₂ d k o) with hδ
  have δ0 : 0 < δ := by rw [hδ]; linarith
  set t := P.pay₁ d k o + δ / 2 - P.v₁ a + k / 2
  have e1 : P.pay₁ d k (.deal a t) = P.v₁ a + t - k / 2 := rfl
  have e2 : P.pay₂ d k (.deal a t) = P.v₂ a - t - k / 2 := rfl
  simp only [welfare] at hδ
  have ht : t = P.pay₁ d k o + δ / 2 - P.v₁ a + k / 2 := rfl
  refine ⟨.deal a t, ?_, ?_, Or.inl ?_⟩
  · rw [e1]; linarith
  · rw [e2]; linarith
  · rw [e1]; linarith

/-- DEFINITION. The agreement on `a` that splits the net surplus `W(a) - k - W(d)`
equally. -/
noncomputable def split (a : A) : Outcome A :=
  .deal a (P.v₁ d + (P.welfare a - P.welfare d - k) / 2 - P.v₁ a + k / 2)

/-- PROVED. The splitting agreement pays the first individual `v₁ d` plus half the net
surplus, and the second `v₂ d` plus half: the default (the assignment of rights) fixes the
distribution. -/
lemma split_payoffs (a : A) :
    P.pay₁ d k (P.split d k a) = P.v₁ d + (P.welfare a - P.welfare d - k) / 2 ∧
      P.pay₂ d k (P.split d k a) = P.v₂ d + (P.welfare a - P.welfare d - k) / 2 := by
  simp only [split, pay₁, pay₂, welfare]; constructor <;> ring

/-- PROVED (helper). If the net surplus of an efficient action is nonnegative, the splitting
agreement on it is individually rational and Pareto efficient. -/
lemma split_pareto_IR {a : A} (ha : P.Efficient a) (hS : k ≤ P.welfare a - P.welfare d) :
    P.ParetoEfficient d k (P.split d k a) ∧ P.IR d k (P.split d k a) := by
  obtain ⟨h1, h2⟩ := P.split_payoffs d k a
  refine ⟨?_, ⟨by rw [h1]; linarith, by rw [h2]; linarith⟩⟩
  rintro ⟨o', d1, d2, d3⟩
  have hle : P.pay₁ d k o' + P.pay₂ d k o' ≤ P.welfare a - k := by
    cases o' with
    | noDeal => rw [joint_noDeal]; linarith
    | deal b _ => rw [joint_deal]; linarith [ha b]
  have : P.pay₁ d k (P.split d k a) + P.pay₂ d k (P.split d k a) = P.welfare a - k := by
    rw [h1, h2]; simp only [welfare]; ring
  rcases d3 with d3 | d3 <;> linarith

/-- BRIDGE (Coase 1960, as formulated by Stigler 1966), proved here for finitely many
actions. With zero transaction costs and transferable utility, for every default `d` (every
assignment of rights): a Pareto-efficient, individually rational outcome exists, and every
Pareto-efficient outcome takes a welfare-maximising action. -/
theorem coase_theorem [Fintype A] [Nonempty A] :
    (∃ o, P.ParetoEfficient d 0 o ∧ P.IR d 0 o) ∧
      ∀ o, P.ParetoEfficient d 0 o → P.Efficient (action d o) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ P.welfare Finset.univ_nonempty
  have hE : P.Efficient a := fun b => ha b (Finset.mem_univ _)
  refine ⟨⟨_, P.split_pareto_IR d 0 hE (by linarith [hE d])⟩, fun o hPE => ?_⟩
  by_contra hne
  obtain ⟨b, hb⟩ : ∃ b, P.welfare (action d o) < P.welfare b := by
    simpa [Efficient] using hne
  refine P.not_pareto_of_joint_lt d 0 (a := a) ?_ hPE
  cases o with
  | noDeal => simp only [action] at hb; rw [joint_noDeal]; linarith [hE b]
  | deal c _ => simp only [action] at hb; rw [joint_deal]; linarith [hE b]

/-- PROVED. With transaction cost `k` below the surplus `S = W(a*) - W(d)` of an efficient
action `a*`, every Pareto-efficient outcome takes a welfare-maximising action. -/
theorem efficient_of_surplus_gt_cost {a : A} (ha : P.Efficient a)
    (hk : k < P.welfare a - P.welfare d) (o : Outcome A) (hPE : P.ParetoEfficient d k o) :
    P.Efficient (action d o) := by
  by_contra hne
  obtain ⟨b, hb⟩ : ∃ b, P.welfare (action d o) < P.welfare b := by
    simpa [Efficient] using hne
  refine P.not_pareto_of_joint_lt d k (a := a) ?_ hPE
  cases o with
  | noDeal => rw [joint_noDeal]; linarith
  | deal c _ => simp only [action] at hb; rw [joint_deal]; linarith [ha b]

/-- PROVED. With `0 < S < k` (the default is inefficient, but the gain from moving is below
the transaction cost), every individually rational outcome is "no deal", so the inefficient
default action persists; and "no deal" is Pareto efficient. -/
theorem inefficiency_persists {a : A} (ha : P.Efficient a)
    (hS : P.welfare d < P.welfare a) (hk : P.welfare a - P.welfare d < k) :
    (∀ o, P.IR d k o → o = .noDeal) ∧ ¬ P.Efficient d ∧ P.ParetoEfficient d k .noDeal := by
  have hIR : ∀ o, P.IR d k o → o = .noDeal := by
    intro o ⟨h1, h2⟩
    cases o with
    | noDeal => rfl
    | deal b t =>
      simp only [pay₁, pay₂] at h1 h2
      have := ha b
      simp only [welfare] at this hk
      linarith
  refine ⟨hIR, fun h => by linarith [h a], ?_⟩
  rintro ⟨o', d1, d2, d3⟩
  have : o' = .noDeal := hIR o' ⟨d1, d2⟩
  subst this
  rcases d3 with d3 | d3 <;> exact lt_irrefl _ d3

end Problem

end FortyTwo.Economics.Coase
