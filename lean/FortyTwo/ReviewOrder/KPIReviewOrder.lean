import FortyTwo.ReviewOrder.MarginalGame

namespace KPIReviewOrder
open CoalitionOrigin MarginalGame Finset
noncomputable section
variable {n : ℕ}

-- One promotion, split among the visible projects, or all managers if none.
def bit (b : Bool) : ℝ := if b then 1 else 0
def count (x : Panel n) := ∑ j, bit (x j)
def splitWin (i : Fin n) (x : Panel n) :=
  if count x = 0 then (1:ℝ)/n else bit (x i)/count x

theorem budget (i : Fin n) (x : Panel n) : ∑ j, splitWin j x = 1 := by
  have pos : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from (Nat.zero_lt_of_lt i.isLt).ne')
  by_cases z : count x = 0
  · simp [splitWin,z,pos]
  · simp only [splitWin,ite_eq_right z,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ z

theorem symmetric (i j : Fin n) : contrast (splitWin i) = contrast (splitWin j) := by
  let e := Equiv.swap i j
  let perm : Panel n → Panel n := fun x => x ∘ e
  have inv : Function.Involutive perm := by
    intro x; funext k; simp [perm,e]
  have eq (x : Panel n) : sign (perm x) * splitWin i (perm x) = sign x * splitWin j x := by
    have s : sign (perm x) = sign x := Equiv.prod_comp e (fun k => if x k then (1:ℝ) else -1)
    have c : count (perm x) = count x := Equiv.sum_comp e (fun k => bit (x k))
    rw [s,splitWin,c,splitWin]
    simp [perm,e]
  have h := Equiv.sum_comp (Equiv.ofBijective _ inv.bijective) (fun x => sign x * splitWin i x)
  change (∑ x, sign (perm x) * splitWin i (perm x)) = contrast (splitWin i) at h
  simp only [eq] at h
  exact h.symm

theorem cancel (i : Fin n) : contrast (splitWin i) = 0 := by
  have e : (∑ j : Fin n, contrast (splitWin j)) = 0 := by
    unfold contrast
    rw [sum_comm]
    simp only [← mul_sum,budget i,mul_one]
    simpa using invisible i (fun _ => 1) (by intros; rfl)
  simp only [fun j => symmetric j i,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast (show n ≠ 0 from (Nat.zero_lt_of_lt i.isLt).ne'))

-- For a mixed plan the visibility of any exclusive buyer is irrelevant.
def seen (plan x : Panel n) : Panel n := fun j => plan j && x j
def prize (plan : Panel n) (i : Fin n) (x : Panel n) :=
  if ∀ j, plan j = true then splitWin i x
  else if count (seen plan x) = 0 then (1-bit (plan i))/((n:ℝ)-count plan)
  else splitWin i (seen plan x)

theorem highest (plan : Panel n) (i : Fin n) : contrast (prize plan i) = 0 := by
  by_cases all : ∀ j, plan j = true
  · have e : prize plan i = splitWin i := by funext x; simp [prize,all]
    rw [e,cancel]
  obtain ⟨j,h⟩ := not_forall.mp all
  apply invisible j
  intro x y same
  have eq : seen plan x = seen plan y := by
    funext k
    by_cases z : k = j
    · subst k; simp [seen,h]
    · simp [seen,same k z]
  simp only [prize,ite_eq_right all,eq]

theorem identifiedPay (μ ν : Law n) (same : SameProper μ ν) (plan : Panel n) (i : Fin n) :
    avg μ (prize plan i) = avg ν (prize plan i) := by
  have e : μ = shift ν (mass μ true - mass ν true) := by
    funext x; unfold shift; linarith [identified μ ν same x]
  rw [e,affine,highest,mul_zero,add_zero]

def nash (μ : Law n) (plan : Panel n) :=
  ∀ i, avg μ (prize (CoalitionOrigin.flip i plan) i) ≤ avg μ (prize plan i)

theorem invariance (μ ν : Law n) (same : SameProper μ ν) (plan : Panel n) :
    nash μ plan ↔ nash ν plan := by
  simp only [nash,identifiedPay μ ν same]

-- Weights per pattern in an exchangeable pair of worlds. The shared
-- extra mass at the empty pattern is accounted for separately.
def change (n k : ℕ) : ℝ := (-1:ℝ)^k*((n:ℝ)-2*k)

theorem hideTwo (n k : ℕ) :
    change n k + 2*change n (k+1) + change n (k+2) = 0 := by
  unfold change
  simp only [pow_succ,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem positive (n k : ℕ) (hk : k ≤ n) :
    0 < (n:ℝ)+1+change n k ∧ 0 < (n:ℝ)+1-change n k := by
  have e : |change n k| ≤ (n:ℝ) := by
    have h : (k:ℝ) ≤ n := by exact_mod_cast hk
    rw [change,abs_mul,abs_pow]
    norm_num
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [abs_le] at e
  constructor <;> linarith

-- A common extra weight T at the empty pattern sets the baseline
-- miss probability at 1/n. The perturbations then move it by ±2/total.
theorem crossing (n : ℕ) (hn : 2 ≤ n) (T total : ℝ) (pos : 0 < total)
    (balance : (n:ℝ)*(2*(n+1)+T) = total) :
    let lower := (2*((n:ℝ)+1)+T-change n 0-change n 1)/total
    let upper := (2*((n:ℝ)+1)+T+change n 0+change n 1)/total
    lower < 1/(n:ℝ) ∧ 1/(n:ℝ) < upper := by
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  dsimp only
  simp only [change,pow_zero,pow_one,Nat.cast_zero,Nat.cast_one]
  rw [div_lt_div_iff₀ pos p,div_lt_div_iff₀ p pos]
  exact ⟨by linarith,by linarith⟩

theorem baseline (n : ℕ) (hn : 2 ≤ n) :
    ∃ T : ℝ, 0 ≤ T ∧ 0 < (n+1:ℝ)*2^n+T ∧
      (n:ℝ)*(2*(n+1)+T) = (n+1:ℝ)*2^n+T := by
  have h : 2*n ≤ 2^n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases lo : 2 ≤ n
      · rw [pow_succ]; have := ih lo; omega
      · have : n = 1 := by omega
        subst n; decide
  have r : 2*(n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast h
  have k : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  let T := ((n:ℝ)+1)*(2^n-2*n)/(n-1)
  have t : 0 ≤ T := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  refine ⟨T,t,by positivity,?_⟩
  have e : T*((n:ℝ)-1) = ((n:ℝ)+1)*(2^n-2*n) :=
    div_mul_cancel₀ _ (by linarith)
  linarith
end
end KPIReviewOrder
