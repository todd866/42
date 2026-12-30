import FortyTwo.ReviewOrder.CoalitionOrigin

/-! Robustness of a fixed contingent strategy profile over all common
priors with given proper marginals. Strategies and feasible deviations
are held fixed across completions. -/
namespace MarginalGame
open CoalitionOrigin Finset
noncomputable section
variable {n : ℕ}
def shift (μ : Law n) (t : ℝ) : Law n := fun x => μ x + t * sign x
def avg (μ f : Law n) := ∑ x, μ x * f x
def contrast (f : Law n) := ∑ x, sign x * f x

theorem affine (μ f : Law n) (t : ℝ) :
    avg (shift μ t) f = avg μ f + t * contrast f := by
  simp [avg,shift,contrast,add_mul,mul_assoc,mul_sum,sum_add_distrib]

theorem invisible_shift (μ : Law n) (t : ℝ) : SameProper (shift μ t) μ := by
  intro i f h
  change avg (shift μ t) f = avg μ f
  rw [affine,contrast,invisible i f h,mul_zero,add_zero]

theorem parity (x : Panel n) : sign x = 1 ∨ sign x = -1 := by
  have h : |sign x| = 1 := by
    unfold sign
    rw [Finset.abs_prod]
    exact prod_eq_one (fun i _ => by split <;> norm_num)
  exact (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h

structure Window (μ : Law n) where
  lo : ℝ
  hi : ℝ
  exact_range : ∀ ν, Valid ν ∧ SameProper ν μ ↔
    ∃ t, lo ≤ t ∧ t ≤ hi ∧ ν = shift μ t

theorem endpoints_exist (i : Fin n) (μ : Law n) (ok : Valid μ) :
    Nonempty (Window μ) := by
  let base : Panel n := fun _ => true
  have plus : sign base = 1 := by simp [base,sign]
  have minus : sign (flip i base) = -1 := by rw [negate,plus]
  obtain ⟨x,hx,px⟩ := exists_min_image (univ.filter fun x => sign x = 1) μ
    ⟨base,by simp [plus]⟩
  obtain ⟨y,hy,py⟩ := exists_min_image (univ.filter fun x => sign x = -1) μ
    ⟨flip i base,by simp [minus]⟩
  have sx := (mem_filter.mp hx).2
  have sy := (mem_filter.mp hy).2
  refine ⟨⟨-μ x,μ y,?_⟩⟩
  intro ν
  constructor
  · rintro ⟨v,same⟩
    refine ⟨mass ν true - mass μ true,?_,?_,?_⟩
    · have e := identified _ _ same x
      rw [sx] at e
      linarith [v.1 x]
    · have e := identified _ _ same y
      rw [sy] at e
      linarith [v.1 y]
    · funext z
      unfold shift
      linarith [identified _ _ same z]
  · rintro ⟨t,l,u,rfl⟩
    have same := invisible_shift μ t
    refine ⟨⟨?_,?_⟩,same⟩
    · intro z
      unfold shift
      rcases parity z with e|e
      · rw [e]
        linarith [px z (by simp [e])]
      · rw [e]
        linarith [py z (by simp [e])]
    · have h := same i (fun _ => 1) (fun _ _ _ => rfl)
      simpa using h.trans (by simpa using ok.2 : ∑ x, μ x * 1 = 1)

theorem origin (μ : Law n) (ok : Valid μ) (w : Window μ) :
    w.lo ≤ 0 ∧ 0 ≤ w.hi := by
  obtain ⟨t,l,h,e⟩ := (w.exact_range μ).mp ⟨ok,fun _ _ _ => rfl⟩
  have z := congrFun e (fun _ => true)
  simp [shift,sign] at z
  subst t
  exact ⟨l,h⟩

variable {I S : Type} [DecidableEq I]
abbrev Game (n : ℕ) (I S : Type) := I → (I → S) → Law n

def gain (g : Game n I S) (p : I → S) (i : I) (a : S) : Law n :=
  fun x => g i (Function.update p i a) x - g i p x

def Nash (μ : Law n) (g : Game n I S) (p : I → S) :=
  ∀ i a, avg μ (gain g p i a) ≤ 0

def Robust (μ : Law n) (g : Game n I S) (p : I → S) :=
  ∀ ν, Valid ν → SameProper ν μ → Nash ν g p

theorem extremes (μ : Law n) (ok : Valid μ) (w : Window μ)
    (g : Game n I S) (p : I → S) :
    Robust μ g p ↔ Nash (shift μ w.lo) g p ∧ Nash (shift μ w.hi) g p := by
  have bounds := origin μ ok w
  have le := bounds.1.trans bounds.2
  constructor
  · intro h
    have atEnd (t : ℝ) (a : w.lo ≤ t) (b : t ≤ w.hi) : Nash (shift μ t) g p := by
      have info := (w.exact_range _).mpr ⟨t,a,b,rfl⟩
      exact h _ info.1 info.2
    exact ⟨atEnd _ le_rfl le,atEnd _ le le_rfl⟩
  · rintro ⟨l,r⟩ ν v same i a
    obtain ⟨t,lt,gt,rfl⟩ := (w.exact_range _).mp ⟨v,same⟩
    have hl := l i a
    have hr := r i a
    rw [affine] at hl hr ⊢
    rcases le_total 0 (contrast (gain g p i a)) with pos|neg
    · exact (add_le_add_right (mul_le_mul_of_nonneg_right gt pos) _).trans hr
    · exact (add_le_add_right (mul_le_mul_of_nonpos_right lt neg) _).trans hl


-- A strategically irrelevant component may change utility levels.
-- What matters for a fixed profile is whether it changes a deviation.
theorem immunity (μ : Law n) (w : Window μ) (wide : w.lo < w.hi)
    (f : Law n) :
    (∀ ν, Valid ν → SameProper ν μ → avg ν f = avg μ f) ↔ contrast f = 0 := by
  constructor
  · intro h
    have e (t : ℝ) (a : w.lo ≤ t) (b : t ≤ w.hi) : t * contrast f = 0 := by
      obtain ⟨v,s⟩ := (w.exact_range _).mpr ⟨t,a,b,rfl⟩
      have r := h _ v s
      rw [affine] at r
      linarith
    have z : (w.hi-w.lo)*contrast f = 0 := by
      rw [sub_mul,e w.hi wide.le le_rfl,e w.lo le_rfl wide.le,sub_zero]
    exact (mul_eq_zero.mp z).resolve_left (sub_pos.mpr wide).ne'
  · intro h ν v s
    obtain ⟨t,_,_,rfl⟩ := (w.exact_range _).mp ⟨v,s⟩
    rw [affine,h,mul_zero,add_zero]

theorem omitted (g : Game n I S) (p : I → S) (i : I) (a : S) (j : Fin n)
    (blind : ∀ x y, (∀ k, k ≠ j → x k = y k) → gain g p i a x = gain g p i a y) :
    contrast (gain g p i a) = 0 := invisible j _ blind

end
end MarginalGame
