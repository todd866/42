/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import FortyTwo.Law.Enforcement.Dixit

/-!
# Hold-up after performance: the litigation discount, reach, shame and a shared record

A principal (a person who commissions work) owes a contractor `P` once the work is done. Nothing
stops the principal offering less except what the contractor can do about it.

## 1. The litigation discount

Suing costs the contractor `L ≥ 0` and recovers `P` with probability `π`, so a contractor accepts
an offer `s` iff `s ≥ π·P - L` (`Accepts`, DEFINITION). A rejected offer leads to suit, costing the
principal `π·P` plus their own legal cost `Lp ≥ 0`.

* `optimal_offer`: the offer `s⋆ = max 0 (π·P - L)` is accepted, is the least accepted offer
  among `s ≥ 0`, and minimises the principal's expected outlay over all offers `s ≥ 0`. (When
  `π·P < L`, negative offers down to `π·P - L` are also accepted; they are not considered.) The principal
  keeps the *litigation discount* `P - s⋆`.
* `discount_mono`, `discount_strictMono`: the discount rises with `L` (strictly while
  `L < π·P`).
* `aggressive_increment`: if the principal's known willingness to fight adds `a ≥ 0` to the
  contractor's cost, the discount rises by exactly `min a (max 0 (π·P - L))`.

## 2–4. Reach, shame and a shared record

The principal deals with a stream of one-shot contractors and earns `V ≥ 0` a job when paying in
full. Underpaying a contractor gains the discount `D` but costs the principal a private cost `h`
(shame: an internalised norm against breaking a promise; compare the culture branch's
`Anthro.Culture.Internalisation`), so the net gain is `d = D - h`. After the first underpayment,
each later contractor has heard of it with probability `ρ` (reach) and then costs the principal
`ℓ ≥ 0` (a premium demanded, or a refusal and the surplus lost); one who has not heard can be
underpaid again.

* `tainted_best`: once tainted, underpaying every uninformed contractor when `d > 0` (and none
  when `d ≤ 0`) is optimal among all action sequences; the tainted phase is worth
  `(V - ρℓ + (1 - ρ)·max d 0)/(1 - δ)`.
* `fair_optimal_iff`: with that continuation, paying in full forever is optimal among all plans of
  when to underpay first iff `(D - h)(1 - δρ) ≤ δρℓ`.
* `underpays_iff`: the principal underpays (some plan beats fair dealing) iff
  `D > h + δρ(ℓ + D - h)`: the discount exceeds shame plus the reputational loss.
* `critical_reach`: for `d > 0`, `δ > 0`, underpaying pays iff `ρ < d / (δ(d + ℓ))`.
* `once_then_fair_pays_iff`: a principal who underpays once and then pays in full gains iff
  `d > δρℓ/(1 - δ)`; `once_pays_implies_habitual_pays`: for `d > 0` the habitual threshold above
  is the binding one.
* `stiffing_pays_in_large_markets`: with reach averaged over social distance as in
  `FortyTwo.Law.Enforcement.Dixit` (summable decay), underpaying pays in every large enough market.
* `shared_record_threshold`: if contractors share a record (a lien registry, an association, a
  code), `ρ = 1`, and underpaying stops paying iff `d ≤ δ(d + ℓ)`; `shared_record_dominates`:
  a principal disciplined at reach `ρ` is disciplined at `ρ = 1`.

That shamelessness (`h = 0`) is a strategic asset when enforcement is costly is a THESIS.
-/

namespace FortyTwo.Law.Enforcement.Holdup

open FortyTwo.Law.Enforcement.Reputation

noncomputable section

/-! ### 1. The litigation discount -/

/-- DEFINITION. The contractor accepts `s` iff it is at least the expected value of suing. -/
def Accepts (π P L s : ℝ) : Prop := π * P - L ≤ s

/-- DEFINITION. The principal's expected outlay from offering `s`. -/
def outlay (π P L Lp s : ℝ) : ℝ :=
  open Classical in if Accepts π P L s then s else π * P + Lp

/-- DEFINITION. The optimal offer `max 0 (π·P - L)`. -/
def offerStar (π P L : ℝ) : ℝ := max 0 (π * P - L)

/-- DEFINITION. The litigation discount `P - s⋆`. -/
def discount (π P L : ℝ) : ℝ := P - offerStar π P L

/-- **PROVED. The principal's optimal offer is `max 0 (π·P - L)`.** With `π, P, L, Lp ≥ 0`:
`s⋆` is accepted, every accepted nonnegative offer is at least `s⋆`, and `s⋆` minimises the
expected outlay over all offers `s ≥ 0`. -/
theorem optimal_offer {π P L Lp : ℝ} (hπ : 0 ≤ π) (hP : 0 ≤ P) (hL : 0 ≤ L) (hLp : 0 ≤ Lp) :
    Accepts π P L (offerStar π P L) ∧
      (∀ s, 0 ≤ s → Accepts π P L s → offerStar π P L ≤ s) ∧
      ∀ s, 0 ≤ s → outlay π P L Lp (offerStar π P L) ≤ outlay π P L Lp s := by
  have hacc : Accepts π P L (offerStar π P L) := le_max_right _ _
  have hleast : ∀ s, 0 ≤ s → Accepts π P L s → offerStar π P L ≤ s :=
    fun s hs ha => max_le hs ha
  refine ⟨hacc, hleast, fun s hs => ?_⟩
  unfold outlay
  simp only [hacc, ↓reduceIte]
  split_ifs with ha
  · exact hleast s hs ha
  · have : 0 ≤ π * P := mul_nonneg hπ hP
    exact max_le (by linarith) (by linarith)

/-- PROVED. The discount rises with the contractor's cost of suing. -/
theorem discount_mono (π P : ℝ) : Monotone fun L => discount π P L := by
  intro L L' h
  simp only [discount, offerStar]
  have : max 0 (π * P - L') ≤ max 0 (π * P - L) := max_le_max le_rfl (by linarith)
  linarith

/-- PROVED. Strictly, while suing is still worth something (`L < π·P`). -/
theorem discount_strictMono {π P L L' : ℝ} (hLL' : L < L') (hL : L < π * P) :
    discount π P L < discount π P L' := by
  simp only [discount, offerStar]
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ π * P - L)]
  have : max 0 (π * P - L') < π * P - L := max_lt (by linarith) (by linarith)
  linarith

/-- **PROVED. What a reputation for fighting extracts.** If the principal's known willingness to
litigate adds `a ≥ 0` to the contractor's cost, the discount rises by exactly
`min a (max 0 (π·P - L))`. -/
theorem aggressive_increment {π P L a : ℝ} (ha : 0 ≤ a) :
    discount π P (L + a) - discount π P L = min a (max 0 (π * P - L)) := by
  simp only [discount, offerStar]
  rcases le_total (π * P - L) 0 with h | h
  · rw [max_eq_left h, max_eq_left (by linarith), min_eq_right ha]; ring
  · rw [max_eq_right h]
    rcases le_total a (π * P - L) with h' | h'
    · rw [max_eq_right (by linarith), min_eq_left h']; ring
    · rw [max_eq_left (by linarith), min_eq_right h']; ring

/-! ### 2. Reach: the tainted phase -/

/-- DEFINITION. Discounted value of a payoff stream. -/
def dval (δ : ℝ) (x : ℕ → ℝ) : ℝ := ∑' t, δ ^ t * x t

/-- DEFINITION. Expected payoff in a tainted period: informed with probability `ρ` (payoff
`V - ℓ`), otherwise `V` plus the net gain `d` if the principal underpays (`a = true`). -/
def taintedPayoff (V ℓ d ρ : ℝ) (a : Bool) : ℝ :=
  ρ * (V - ℓ) + (1 - ρ) * (V + if a then d else 0)

/-- DEFINITION. Value of the tainted phase under the best policy. -/
def taintedValue (V ℓ d ρ δ : ℝ) : ℝ := (V - ρ * ℓ + (1 - ρ) * max d 0) / (1 - δ)

lemma summable_bounded {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) {x : ℕ → ℝ} {M : ℝ}
    (hx : ∀ t, |x t| ≤ M) : Summable fun t => δ ^ t * x t := by
  refine (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun t => ?_)
    ((summable_geometric_of_lt_one hδ0 hδ1).mul_right M)).of_abs
  rw [abs_mul, abs_of_nonneg (pow_nonneg hδ0 t)]
  exact mul_le_mul_of_nonneg_left (hx t) (pow_nonneg hδ0 t)

/-- **PROVED. Once tainted, underpay every uninformed contractor iff it pays.** For `ρ ≤ 1`
and `0 ≤ δ < 1`, every tainted-phase action sequence is worth at most `taintedValue`, and the
sequence that underpays exactly when `d > 0` attains it. -/
theorem tainted_best {V ℓ d ρ δ : ℝ} (hρ1 : ρ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ a : ℕ → Bool, dval δ (fun t => taintedPayoff V ℓ d ρ (a t)) ≤ taintedValue V ℓ d ρ δ) ∧
      dval δ (fun _ => taintedPayoff V ℓ d ρ (decide (0 < d))) = taintedValue V ℓ d ρ δ := by
  have hbest : taintedPayoff V ℓ d ρ (decide (0 < d)) = V - ρ * ℓ + (1 - ρ) * max d 0 := by
    unfold taintedPayoff
    by_cases hd : 0 < d
    · simp [hd, max_eq_left hd.le]; ring
    · simp [hd, max_eq_right (not_lt.1 hd)]; ring
  have hconst : dval δ (fun _ => taintedPayoff V ℓ d ρ (decide (0 < d))) =
      taintedValue V ℓ d ρ δ := by
    rw [dval, hbest, tsum_mul_right, tsum_geometric_of_lt_one hδ0 hδ1, taintedValue,
      div_eq_inv_mul]
  refine ⟨fun a => ?_, hconst⟩
  rw [← hconst]
  have hle : ∀ b : Bool, taintedPayoff V ℓ d ρ b ≤ taintedPayoff V ℓ d ρ (decide (0 < d)) := by
    intro b
    rw [hbest]
    unfold taintedPayoff
    have h1 : 0 ≤ 1 - ρ := by linarith
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      nlinarith [le_max_right d 0, mul_le_mul_of_nonneg_left (le_max_right d 0) h1]
    · simp only [↓reduceIte]
      nlinarith [le_max_left d 0, mul_le_mul_of_nonneg_left (le_max_left d 0) h1]
  set M := |taintedPayoff V ℓ d ρ false| + |taintedPayoff V ℓ d ρ true|
  have hM : ∀ b : Bool, |taintedPayoff V ℓ d ρ b| ≤ M := by
    intro b; cases b
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  refine Summable.tsum_le_tsum (fun t => mul_le_mul_of_nonneg_left (hle (a t))
    (pow_nonneg hδ0 t)) (summable_bounded hδ0 hδ1 fun t => hM (a t))
    (summable_bounded hδ0 hδ1 fun _ => hM _)

/-! ### 2–3. When underpaying pays -/

/-- DEFINITION. The principal's keep-or-break problem: pay in full `(V, δ)`; underpay
`(V + d + δ·taintedValue, 0)` (after which the tainted phase is played optimally). -/
def principal (V ℓ d ρ δ : ℝ) : Problem := ⟨V, δ, V + d + δ * taintedValue V ℓ d ρ δ, 0⟩

/-- DEFINITION. Fair dealing is optimal among all plans of when first to underpay. -/
def FairOptimal (V ℓ d ρ δ : ℝ) : Prop :=
  ∀ plan, (principal V ℓ d ρ δ).value plan ≤ (principal V ℓ d ρ δ).value Problem.keepAlways

/-- **PROVED. Fair dealing is optimal iff `(D - h)(1 - δρ) ≤ δρℓ`.** (Here `d = D - h`.) With
`V ≥ 0`, `ℓ ≥ 0`, `0 ≤ ρ ≤ 1`, `0 ≤ δ < 1`. -/
theorem fair_optimal_iff {V ℓ d ρ δ : ℝ} (hV : 0 ≤ V) (hℓ : 0 ≤ ℓ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    FairOptimal V ℓ d ρ δ ↔ d * (1 - δ * ρ) ≤ δ * ρ * ℓ := by
  unfold FairOptimal
  rw [Problem.keep_optimal_iff ⟨hV, hδ0, hδ1, le_rfl, zero_lt_one⟩]
  show V + d + δ * taintedValue V ℓ d ρ δ ≤ (1 - 0) * (V / (1 - δ)) ↔ _
  have h1 : 0 < 1 - δ := by linarith
  unfold taintedValue
  rw [sub_zero, one_mul, mul_div_assoc', add_div' _ _ _ h1.ne', div_le_div_iff_of_pos_right h1]
  rcases le_total d 0 with hd | hd
  · rw [max_eq_right hd]
    constructor
    · intro _
      have : d * (1 - δ * ρ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hd (by nlinarith)
      have : 0 ≤ δ * ρ * ℓ := by positivity
      linarith
    · intro _
      have : 0 ≤ δ * ρ * ℓ := by positivity
      nlinarith
  · rw [max_eq_left hd]
    constructor <;> intro h <;> nlinarith

/-- **PROVED. Underpayment occurs iff the discount exceeds shame plus the reputational loss.**
With `d = D - h`: some plan beats fair dealing iff `h + δρ(ℓ + D - h) < D`. -/
theorem underpays_iff {V ℓ D h ρ δ : ℝ} (hV : 0 ≤ V) (hℓ : 0 ≤ ℓ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    ¬ FairOptimal V ℓ (D - h) ρ δ ↔ h + δ * ρ * (ℓ + (D - h)) < D := by
  rw [fair_optimal_iff hV hℓ hρ0 hρ1 hδ0 hδ1, not_le]
  constructor <;> intro h <;> nlinarith

/-- **PROVED. The critical reach.** For `d > 0`, `ℓ ≥ 0`, `0 < δ < 1`, `0 ≤ ρ ≤ 1`: underpaying
pays iff `ρ < d / (δ(d + ℓ))`. -/
theorem critical_reach {V ℓ d ρ δ : ℝ} (hV : 0 ≤ V) (hℓ : 0 ≤ ℓ) (hd : 0 < d) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ¬ FairOptimal V ℓ d ρ δ ↔ ρ < d / (δ * (d + ℓ)) := by
  rw [fair_optimal_iff hV hℓ hρ0 hρ1 hδ0.le hδ1, not_le, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **PROVED. With no shared record, stiffing pays in large markets.** Take reach averaged over
social distance as in `Dixit.reach` (decay in `[0, 1]`, summable tail); here reach is the chance
that a given future contractor has heard, not exclusion by everyone. If
`d > 0`, then in every market of `n ≥ N` contractors underpaying beats fair dealing. -/
theorem stiffing_pays_in_large_markets {V ℓ d δ : ℝ} {φ : ℕ → ℝ} (hV : 0 ≤ V) (hℓ : 0 ≤ ℓ)
    (hd : 0 < d) (hδ0 : 0 < δ) (hδ1 : δ < 1) (h0 : ∀ k, 0 ≤ φ k) (h1 : ∀ k, φ k ≤ 1)
    (hs : Summable fun k => φ (k + 1)) :
    ∃ N : ℕ, ∀ n, N ≤ n → ¬ FairOptimal V ℓ d (Dixit.reach φ (n - 1)) δ := by
  set θ := d / (δ * (d + ℓ)) with hθ
  have hθpos : 0 < θ := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt ((∑' k, φ (k + 1)) / θ)
  refine ⟨K + 2, fun n hn => ?_⟩
  rw [critical_reach hV hℓ hd (Dixit.reach_nonneg h0 _) (Dixit.reach_le_one h1 _) hδ0 hδ1, ← hθ]
  have hr := Dixit.reach_le h0 hs (n - 1)
  have hm : (K : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by
    have : K + 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hS0 : 0 ≤ ∑' k, φ (k + 1) := tsum_nonneg fun k => h0 _
  refine lt_of_le_of_lt hr ?_
  rw [div_lt_iff₀ (by linarith)]
  rw [div_lt_iff₀ hθpos] at hK
  nlinarith

/-! ### The one-shot variant: underpay once, then pay in full -/

/-- DEFINITION. A principal who underpays once and then pays in full forever: after the
underpayment, informed contractors (probability `ρ`) still cost `ℓ`, so each later job is worth
`V - ρℓ`. -/
def principalOnce (V ℓ d ρ δ : ℝ) : Problem := ⟨V, δ, V + d + δ * ((V - ρ * ℓ) / (1 - δ)), 0⟩

/-- **PROVED. Underpaying once and then reforming pays iff `d > δρℓ/(1 - δ)`**: the per-job net
gain exceeds the discounted expected loss from informed future contractors. -/
theorem once_then_fair_pays_iff {V ℓ d ρ δ : ℝ} (hV : 0 ≤ V) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (principalOnce V ℓ d ρ δ).value Problem.keepAlways <
        (principalOnce V ℓ d ρ δ).value Problem.breakOnce ↔ δ * ρ * ℓ / (1 - δ) < d := by
  have hP : (principalOnce V ℓ d ρ δ).Valid := ⟨hV, hδ0, hδ1, le_rfl, zero_lt_one⟩
  rw [Problem.value_keepAlways hP, Problem.value_breakOnce hP]
  show V / (1 - δ) < V + d + δ * ((V - ρ * ℓ) / (1 - δ)) + 0 * (V / (1 - δ)) ↔ _
  have h1 : 0 < 1 - δ := by linarith
  rw [zero_mul, add_zero, mul_div_assoc', add_div' _ _ _ h1.ne', div_lt_div_iff_of_pos_right h1,
    div_lt_iff₀ h1]
  constructor <;> intro h <;> nlinarith

/-- **PROVED. The habitual threshold binds.** If `d > 0` and underpaying once then reforming pays,
then (habitual) underpaying beats fair dealing in the sense of `FairOptimal`; by `tainted_best`
a tainted principal does best to keep underpaying, so the binding condition is
`fair_optimal_iff`, not the one-shot one. -/
theorem once_pays_implies_habitual_pays {V ℓ d ρ δ : ℝ} (hV : 0 ≤ V) (hℓ : 0 ≤ ℓ) (hd : 0 < d)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (h : (principalOnce V ℓ d ρ δ).value Problem.keepAlways <
        (principalOnce V ℓ d ρ δ).value Problem.breakOnce) :
    ¬ FairOptimal V ℓ d ρ δ := by
  rw [once_then_fair_pays_iff hV hδ0 hδ1, div_lt_iff₀ (by linarith)] at h
  rw [fair_optimal_iff hV hℓ hρ0 hρ1 hδ0 hδ1, not_le]
  have : d * (1 - δ) ≤ d * (1 - δ * ρ) := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    nlinarith
  linarith

/-- **ILLUSTRATION (witness). The habitual threshold is strictly weaker than the one-shot one.**
At `V = 0`, `ℓ = 1`, `d = 2/5`, `ρ = δ = 1/2`, habitual underpaying beats fair dealing
(`d(1 - δρ) = 3/10 > 1/4 = δρℓ`) although underpaying once and then reforming does not pay
(`d = 2/5 ≤ 1/2 = δρℓ/(1 - δ)`). -/
theorem habitual_pays_once_does_not :
    ¬ FairOptimal 0 1 (2 / 5) (1 / 2) (1 / 2) ∧
      ¬ (principalOnce 0 1 (2 / 5) (1 / 2) (1 / 2)).value Problem.keepAlways <
          (principalOnce 0 1 (2 / 5) (1 / 2) (1 / 2)).value Problem.breakOnce := by
  rw [fair_optimal_iff le_rfl zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    once_then_fair_pays_iff le_rfl (by norm_num) (by norm_num)]
  norm_num

/-! ### 4. A shared record -/

/-- **PROVED. With a shared record (`ρ = 1`) underpaying stops paying exactly when
`d ≤ δ(d + ℓ)`.** -/
theorem shared_record_threshold {V ℓ d δ : ℝ} (hV : 0 ≤ V) (hℓ : 0 ≤ ℓ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) : FairOptimal V ℓ d 1 δ ↔ d ≤ δ * (d + ℓ) := by
  rw [fair_optimal_iff hV hℓ zero_le_one le_rfl hδ0 hδ1]
  constructor <;> intro h <;> nlinarith

/-- **PROVED. A shared record disciplines whoever reach disciplines.** If fair dealing is optimal
at reach `ρ ∈ [0, 1]`, it is optimal at `ρ = 1`. -/
theorem shared_record_dominates {V ℓ d ρ δ : ℝ} (hV : 0 ≤ V) (hℓ : 0 ≤ ℓ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (h : FairOptimal V ℓ d ρ δ) :
    FairOptimal V ℓ d 1 δ := by
  rw [fair_optimal_iff hV hℓ hρ0 hρ1 hδ0 hδ1] at h
  rw [fair_optimal_iff hV hℓ zero_le_one le_rfl hδ0 hδ1]
  rcases le_total d 0 with hd | hd
  · have : 0 ≤ δ * ℓ := by positivity
    nlinarith
  · have h2 : δ * ρ * ℓ ≤ δ * 1 * ℓ := by
      have := mul_le_mul_of_nonneg_left hρ1 hδ0
      nlinarith
    have h3 : d * (1 - δ * 1) ≤ d * (1 - δ * ρ) := by
      apply mul_le_mul_of_nonneg_left _ hd
      nlinarith
    linarith

end

end FortyTwo.Law.Enforcement.Holdup
