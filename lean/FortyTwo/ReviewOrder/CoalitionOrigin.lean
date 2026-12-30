import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A slate requires assent from every complementary role. A role
can block a loss. Mixed panels leave the agenda slot unfilled. -/
namespace CoalitionOrigin
noncomputable section
open Finset
variable {n : ℕ}
abbrev Panel (n : ℕ) := Fin n → Bool
abbrev Law (n : ℕ) := Panel n → ℝ

def payoff (pref slate : Bool) (passes : Bool) : ℝ :=
  if passes then (if pref = slate then 1 else -1) else 0

def passes (_x : Panel n) (votes : Panel n) : Bool := decide (∀ i, votes i = true)

def ratified (x : Panel n) (slate : Bool) :=
  ∃ votes : Panel n, passes x votes = true ∧
    ∀ i v, payoff (x i) slate (passes x (Function.update votes i v)) ≤
      payoff (x i) slate (passes x votes)

theorem veto (x : Panel n) (slate : Bool) :
    ratified x slate ↔ x = fun _ => slate := by
  constructor
  · rintro ⟨votes,ok,h⟩
    funext i
    have no : passes x (Function.update votes i false) = false := by
      have bad : ¬ ∀ j, Function.update votes i false j = true :=
        fun all => by simpa using all i
      simp [passes,bad]
    have t := h i false
    by_contra ne
    norm_num [ok,no,payoff,ne] at t
  · rintro rfl
    refine ⟨fun _ => true,by simp [passes],fun i v => ?_⟩
    simp only [payoff,ite_true]
    have ok : passes (fun _ : Fin n => slate) (fun _ => true) = true := by simp [passes]
    rw [ok]
    split <;> norm_num

def independent (p : ℝ) (x : Panel n) : ℝ := ∏ i, if x i then p else 1-p
def sign (x : Panel n) : ℝ := ∏ i, if x i then (1:ℝ) else -1
def tilt (p t : ℝ) (x : Panel n) := independent p x + t * sign x
def Valid (μ : Law n) := (∀ x, 0 ≤ μ x) ∧ ∑ x, μ x = 1

def mass (μ : Law n) (s : Bool) : ℝ := by
  classical
  exact ∑ x, if ratified x s then μ x else 0

def control (μ : Law n) := mass μ true / (mass μ true + mass μ false)

theorem wins (μ : Law n) (s : Bool) : mass μ s = μ (fun _ => s) := by
  classical
  simp [mass,veto]

theorem product_law (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    Valid (independent (n := n) p) := by
  constructor
  · intro x
    exact prod_nonneg fun i _ => by split <;> linarith
  · unfold independent
    rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then p else 1-p)]
    simp

theorem odds (n : ℕ) (p : ℝ) :
    control (n := n) (independent p) = p^n/(p^n+(1-p)^n) := by
  simp [control,wins,independent]

theorem amplification (n : ℕ) (hn : 1 < n) (p : ℝ) (adv : 1/2 < p) (hi : p < 1) :
    p < control (n := n) (independent p) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have pos : 0 < p := by linarith
  have rest : 0 < 1-p := by linarith
  have lt := pow_lt_pow_left₀ (by linarith : 1-p < p) rest.le (by omega : k ≠ 0)
  rw [odds,lt_div_iff₀ (by positivity),pow_succ,pow_succ]
  linarith [mul_lt_mul_of_pos_left lt (mul_pos pos rest)]

def flip (i : Fin n) (x : Panel n) := Function.update x i (!x i)

theorem negate (i : Fin n) (x : Panel n) : sign (flip i x) = -sign x := by
  unfold sign
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => if x j then (1:ℝ) else -1) (mem_univ i)]
  have e : ∏ j ∈ univ.erase i, (if flip i x j then (1:ℝ) else -1) =
      ∏ j ∈ univ.erase i, (if x j then (1:ℝ) else -1) := by
    exact prod_congr rfl fun j hj => by simp [flip,(mem_erase.mp hj).1]
  rw [e]
  simp only [flip,Function.update_self]
  cases x i <;> simp

theorem invisible (i : Fin n) (f : Panel n → ℝ)
    (blind : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) :
    ∑ x, sign x * f x = 0 := by
  have inv : Function.Involutive (flip i) := by intro x; simp [flip]
  have e := Equiv.sum_comp (Equiv.ofBijective _ inv.bijective) (fun x => sign x * f x)
  have same (x) : f (flip i x) = f x := blind _ _ (by intro j hj; simp [flip,hj])
  change ∑ x, sign (flip i x) * f (flip i x) = ∑ x, sign x * f x at e
  simp_rw [negate,same,neg_mul,sum_neg_distrib] at e
  linarith

theorem lower_orders (i : Fin n) (f : Panel n → ℝ)
    (blind : ∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) (p t : ℝ) :
    ∑ x, tilt p t x * f x = ∑ x, independent p x * f x := by
  simp only [tilt,add_mul,mul_assoc,sum_add_distrib,← mul_sum,invisible i f blind,mul_zero,add_zero]

end
end CoalitionOrigin

namespace CoalitionOrigin
noncomputable section
open Finset
variable {n : ℕ}

theorem admissible (i : Fin n) (p t : ℝ) (adv : 1/2 ≤ p) (hi : p ≤ 1)
    (small : |t| ≤ (1-p)^n) : Valid (tilt (n := n) p t) := by
  constructor
  · intro x
    have one : |sign x| = 1 := by
      unfold sign
      rw [Finset.abs_prod]
      have h (j : Fin n) : |(if x j then (1:ℝ) else -1)| = 1 := by split <;> norm_num
      simp [h]
    have lb : (1-p)^n ≤ independent p x := by
      have h : ∏ _i : Fin n, (1-p) = (1-p)^n := by simp
      rw [← h]
      unfold independent
      apply Finset.prod_le_prod₀
      · intro j _; linarith
      · intro j _; split <;> linarith
    have b := neg_abs_le (t * sign x)
    rw [abs_mul,one,mul_one] at b
    unfold tilt
    linarith
  · have h := lower_orders i (fun _ => 1) (fun _ _ _ => rfl) p t
    simp only [mul_one] at h
    exact h.trans (product_law p (by linarith) hi).2

theorem endpoints (p t : ℝ) :
    mass (n := n) (tilt p t) true = p^n+t ∧
    mass (n := n) (tilt p t) false = (1-p)^n+t*(-1)^n := by
  simp [wins,tilt,sign,independent]

/-- Proper marginals determine the two endpoint shifts up to one
parameter. The sign alternates along every single-role change. -/
def SameProper (μ ν : Law n) :=
  ∀ (i : Fin n) (f : Panel n → ℝ),
    (∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) →
    ∑ x, μ x * f x = ∑ x, ν x * f x

theorem edge (μ ν : Law n) (h : SameProper μ ν) (i : Fin n) (x : Panel n) :
    μ (flip i x) - ν (flip i x) = -(μ x - ν x) := by
  classical
  let f : Panel n → ℝ := fun y => if ∀ j, j ≠ i → y j = x j then 1 else 0
  have test := h i f (by
    intro u v e
    have iff : (∀ j, j ≠ i → u j = x j) ↔ ∀ j, j ≠ i → v j = x j :=
      ⟨fun a j hj => (e j hj).symm.trans (a j hj),fun a j hj => (e j hj).trans (a j hj)⟩
    simp only [f,iff])
  have eval (w : Law n) : ∑ y, w y * f y = w x + w (flip i x) := by
    have ne : x ≠ flip i x := by
      intro eq
      have a := congrFun eq i
      simp [flip] at a
    rw [← sum_subset (subset_univ ({x,flip i x} : Finset (Panel n))) (by
      intro y _ out
      have diff : ¬ ∀ j, j ≠ i → y j = x j := by
        intro e
        apply out
        by_cases a : y i = x i
        · exact mem_insert.mpr (.inl (funext fun j => by
            by_cases b : j = i
            · exact b.symm ▸ a
            · exact e j b))
        · apply mem_insert.mpr
          right
          apply mem_singleton.mpr
          funext j
          by_cases b : j = i
          · subst j
            simp only [flip,Function.update_self]
            revert a
            cases y i <;> cases x i <;> decide
          · simpa [flip,b] using e j b
      simp [f,diff])]
    have same : f (flip i x) = 1 := by
      exact ite_eq_left (by intro j hj; simp [flip,hj])
    rw [sum_pair ne,same]
    simp [f]
  rw [eval,eval] at test
  linarith

end
end CoalitionOrigin

namespace CoalitionOrigin
noncomputable section
open Finset
variable {n : ℕ}

theorem identified (μ ν : Law n) (h : SameProper μ ν) (x : Panel n) :
    μ x - ν x = (mass μ true - mass ν true)*sign x := by
  classical
  let panel (s : Finset (Fin n)) : Panel n := fun j => decide (j ∉ s)
  have step (s : Finset (Fin n)) : μ (panel s) - ν (panel s) =
      (mass μ true - mass ν true)*sign (panel s) := by
    induction s using Finset.induction_on with
    | empty => simp [panel,sign,wins]
    | @insert i s out ih =>
      have eq : panel (insert i s) = flip i (panel s) := by
        funext j
        by_cases e : j = i
        · subst j
          simp [panel,flip,out]
        · simp [panel,flip,e]
      rw [eq,edge μ ν h,negate,ih,mul_neg]
  have rep : panel (univ.filter fun i => x i = false) = x := by
    funext i
    simp [panel]
  simpa only [rep] using step (univ.filter fun i => x i = false)

theorem parity_boundary (μ ν : Law n) (h : SameProper μ ν) :
    mass μ false - mass ν false = (mass μ true - mass ν true)*(-1)^n := by
  simpa [sign,wins] using identified μ ν h (fun _ => false)

theorem even_margin (μ ν : Law n) (h : SameProper μ ν) (even : Even n) :
    mass μ true - mass μ false = mass ν true - mass ν false := by
  have e := parity_boundary μ ν h
  rw [even.neg_one_pow] at e
  linarith

theorem odd_turnout (μ ν : Law n) (h : SameProper μ ν) (odd : Odd n) :
    mass μ true + mass μ false = mass ν true + mass ν false := by
  have e := parity_boundary μ ν h
  rw [odd.neg_one_pow] at e
  linarith

end
end CoalitionOrigin

namespace CoalitionOrigin
noncomputable section
open Finset
variable {n : ℕ}

/-- Probability of simultaneous support on a designated subset of roles. -/
def support (μ : Law n) (s : Finset (Fin n)) :=
  ∑ x, μ x * ∏ j ∈ s, if x j then (1:ℝ) else 0

theorem proper_support (p t : ℝ) (s : Finset (Fin n)) (i : Fin n) (out : i ∉ s) :
    support (tilt p t) s = p^s.card := by
  let f (x : Panel n) := ∏ j ∈ s, if x j then (1:ℝ) else 0
  have blind (x y : Panel n) (h : ∀ j, j ≠ i → x j = y j) : f x = f y := by
    exact prod_congr rfl fun j hj => by rw [h j (by rintro rfl; contradiction)]
  unfold support
  rw [lower_orders i f blind]
  have extend (x : Panel n) : f x =
      ∏ j, if j ∈ s then (if x j then (1:ℝ) else 0) else 1 := by
    rw [← prod_filter]
    simp [f]
  unfold independent
  simp_rw [extend,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j (b : Bool) =>
    (if b then p else 1-p) * (if j ∈ s then (if b then (1:ℝ) else 0) else 1))]
  have e (j : Fin n) : (∑ b : Bool, (if b then p else 1-p) *
      (if j ∈ s then (if b then (1:ℝ) else 0) else 1)) = if j ∈ s then p else 1 := by
    by_cases h : j ∈ s <;> simp [h]
  simp_rw [e]
  rw [← prod_filter]
  simp

end
end CoalitionOrigin
