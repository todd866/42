/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false

/-!
# The email game, the knowledge hierarchy, and public announcements

**The email game (Rubinstein 1989).** Two games: `Gₐ` (prior `1 - p`, `p < 1/2`) and `G_b`
(prior `p`). In each, actions `A` (safe) and `B` (attack); `B` against `A` costs the attacker
`L`; in `Gₐ` mutual `A` pays both `M`, in `G_b` mutual `B` pays both `M`; everything else
pays `0`; `0 < M < L`. Only individual 1 learns the game. If it is `G_b`, a message goes to
individual 2, each received message triggers an automatic confirmation back, and each message
is lost independently with probability `ε ∈ (0, 1)`. The states are `s : ℕ`: `s = 0` is `Gₐ`,
and `s ≥ 1` is `G_b` with the `s`-th message lost (`s - 1` delivered); prior
`π 0 = 1 - p`, `π (s + 1) = p ε (1 - ε)^s`. Individual 1 knows how many messages it sent,
`t₁ s = ⌈s/2⌉`; individual 2 likewise, `t₂ s = ⌊s/2⌋` (`cell₁`, `cell₂`). A behaviour strategy
gives, for each type, the probability of `B` (`σ₁`, `σ₂`); `IsBNE` asks that a type plays an
action with positive probability only if it is a best reply. `allA_isBNE`: always playing `A`
is such an equilibrium.

* `email_game` (BRIDGE, Rubinstein 1989): in every Bayesian Nash equilibrium in which
  individual 1 plays `A` in `Gₐ`, every type of both individuals plays `A`;
  `never_attack`: coordinated attack has probability `0` at every state, whatever the number of
  delivered confirmations.

**The knowledge hierarchy.** `K₁ E`, `K₂ E` (an individual knows `E`: `E` holds at every state
it cannot tell apart), `Kall E = K₁ E ∧ K₂ E`, `Kn n E` (everyone knows, `n` deep), and common
knowledge `CK E` (all depths).

* `depth_iff` (PROVED): the event "the game is `G_b`" is known to depth `n` exactly at the
  states `s ≥ n + 1`. With `s - 1` messages delivered it is mutual knowledge of depth `s - 1`,
  as deep as one likes; `not_common_knowledge` (BRIDGE, Halpern & Moses 1990 [verify]): at no
  state is it common knowledge. Almost common knowledge does not support coordinated attack.

**Public announcement.** In any partition model, announcing an event `E` publicly (each
individual's cell is cut down to `E`) makes `E` common knowledge at every state of `E` in one
step (`public_announcement_ck`, PROVED). The same event communicated by private, unreliable
messages is never common knowledge after any finite number of deliveries
(`not_common_knowledge`). This is the formal content of the claim that a public event does what
a chain of private ties cannot.

Author's reading (THESIS, not proved here): a public ritual is such an announcement; it creates
common knowledge among people who need no tie to each other.

## References
* A. Rubinstein, *The electronic mail game: strategic behavior under "almost common knowledge"*,
  American Economic Review 79 (1989), 385–391.
* J. Y. Halpern & Y. Moses, *Knowledge and common knowledge in a distributed environment*,
  Journal of the ACM 37 (1990), 549–587.
-/

namespace Unification.Signalling.GameTheory.EmailGame

open Finset

noncomputable section

/-! ### Information -/

/-- DEFINITION. Messages sent by individual 1 at state `s`. -/
def t₁ (s : ℕ) : ℕ := (s + 1) / 2

/-- DEFINITION. Messages sent by individual 2 at state `s`. -/
def t₂ (s : ℕ) : ℕ := s / 2

/-- DEFINITION. The states individual 1 of type `m` cannot tell apart. -/
def cell₁ (m : ℕ) : Finset ℕ := if m = 0 then {0} else {2 * m - 1, 2 * m}

/-- DEFINITION. The states individual 2 of type `m` cannot tell apart. -/
def cell₂ (m : ℕ) : Finset ℕ := {2 * m, 2 * m + 1}

/-- PROVED. `cell₁ m` is exactly the set of states where individual 1 has type `m`. -/
theorem mem_cell₁ (m s : ℕ) : s ∈ cell₁ m ↔ t₁ s = m := by
  unfold cell₁ t₁
  split_ifs with h
  · subst h; simp; omega
  · simp; omega

/-- PROVED. `cell₂ m` is exactly the set of states where individual 2 has type `m`. -/
theorem mem_cell₂ (m s : ℕ) : s ∈ cell₂ m ↔ t₂ s = m := by
  unfold cell₂ t₂; simp; omega

/-! ### The game -/

variable (p ε L M : ℝ)

/-- DEFINITION. The prior on states. -/
def π : ℕ → ℝ
  | 0 => 1 - p
  | s + 1 => p * ε * (1 - ε) ^ s

/-- DEFINITION. Payoff of playing `own` (`true` = `B`) against `opp`, in `G_b` iff `bad`. -/
def u (own opp bad : Bool) : ℝ :=
  match own, opp with
  | false, false => if bad then 0 else M
  | false, true => 0
  | true, false => -L
  | true, true => if bad then M else 0

/-- DEFINITION. The game is `G_b`. -/
def bad (s : ℕ) : Bool := decide (1 ≤ s)

/-- DEFINITION. Weighted payoff at state `s` of action `a` against an opponent who plays `B`
with probability `β`. -/
def term (β : ℝ) (a : Bool) (s : ℕ) : ℝ :=
  π p ε s * ((1 - β) * u L M a false (bad s) + β * u L M a true (bad s))

/-- DEFINITION. Individual 1's expected payoff (unnormalised) of type `m` playing `a`. -/
def EU₁ (σ₂ : ℕ → ℝ) (m : ℕ) (a : Bool) : ℝ := ∑ s ∈ cell₁ m, term p ε L M (σ₂ (t₂ s)) a s

/-- DEFINITION. Individual 2's expected payoff (unnormalised) of type `m` playing `a`. -/
def EU₂ (σ₁ : ℕ → ℝ) (m : ℕ) (a : Bool) : ℝ := ∑ s ∈ cell₂ m, term p ε L M (σ₁ (t₁ s)) a s

/-- DEFINITION. Bayesian Nash equilibrium in behaviour strategies (probabilities of `B`): a
type puts positive weight on an action only if that action is a best reply. -/
def IsBNE (σ₁ σ₂ : ℕ → ℝ) : Prop :=
  (∀ m, 0 ≤ σ₁ m ∧ σ₁ m ≤ 1) ∧ (∀ m, 0 ≤ σ₂ m ∧ σ₂ m ≤ 1) ∧
  (∀ m, 0 < σ₁ m → EU₁ p ε L M σ₂ m false ≤ EU₁ p ε L M σ₂ m true) ∧
  (∀ m, 0 < σ₂ m → EU₂ p ε L M σ₁ m false ≤ EU₂ p ε L M σ₁ m true) ∧
  (∀ m, σ₁ m < 1 → EU₁ p ε L M σ₂ m true ≤ EU₁ p ε L M σ₂ m false) ∧
  (∀ m, σ₂ m < 1 → EU₂ p ε L M σ₁ m true ≤ EU₂ p ε L M σ₁ m false)

variable {p ε L M}

/-- PROVED. Auxiliary step: the prior is positive. -/
theorem π_pos (hp : 0 < p) (hp2 : p < 1 / 2) (hε : 0 < ε) (hε1 : ε < 1) (s : ℕ) :
    0 < π p ε s := by
  cases s with
  | zero => simp [π]; linarith
  | succ s => simp only [π]; have : 0 < 1 - ε := by linarith
              positivity

/-- PROVED. Auxiliary step: `A` never earns less than `0`. -/
theorem term_A_nonneg (hp : 0 < p) (hp2 : p < 1 / 2) (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 < M)
    {β : ℝ} (hβ : 0 ≤ β ∧ β ≤ 1) (s : ℕ) : 0 ≤ term p ε L M β false s := by
  have hu : ∀ b bd : Bool, 0 ≤ u L M false b bd := by
    intro b bd; cases b <;> cases bd <;> simp [u, hM.le]
  unfold term
  have := π_pos hp hp2 hε hε1 s
  apply mul_nonneg this.le
  have : 0 ≤ 1 - β := by linarith
  have := hu false (bad s); have := hu true (bad s)
  have := hβ.1
  positivity

/-- PROVED. Auxiliary step: `B` against an opponent sure to play `A` costs `L`. -/
theorem term_B_safe (s : ℕ) : term p ε L M 0 true s = -L * π p ε s := by
  simp [term, u]; ring

/-- PROVED. Auxiliary step: `B` never earns more than `M` per unit of prior. -/
theorem term_B_le (hp : 0 < p) (hp2 : p < 1 / 2) (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 < M)
    (hL : 0 < L) {β : ℝ} (hβ : 0 ≤ β ∧ β ≤ 1) (s : ℕ) :
    term p ε L M β true s ≤ M * π p ε s := by
  unfold term u
  have := π_pos hp hp2 hε hε1 s
  have h1 : (1 - β) * -L + β * (if bad s = true then M else 0) ≤ M := by
    split_ifs <;> nlinarith
  nlinarith

/-- PROVED. Auxiliary step: a type whose cell is `{lo, hi}`, `π hi ≤ π lo`, and whose
opponent plays `A` for sure at `lo`, strictly prefers `A`. -/
theorem prefers_A (hp : 0 < p) (hp2 : p < 1 / 2) (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 < M)
    (hML : M < L) {lo hi : ℕ} (hπ : π p ε hi ≤ π p ε lo) {βlo βhi : ℝ}
    (h0 : βlo = 0) (hβ : 0 ≤ βhi ∧ βhi ≤ 1) :
    term p ε L M βlo true lo + term p ε L M βhi true hi <
      term p ε L M βlo false lo + term p ε L M βhi false hi := by
  subst h0
  rw [term_B_safe]
  have hL : 0 < L := by linarith
  have h1 := term_B_le (L := L) hp hp2 hε hε1 hM hL hβ hi
  have h2 := term_A_nonneg (L := L) hp hp2 hε hε1 hM (β := 0) ⟨le_rfl, zero_le_one⟩ lo
  have h3 := term_A_nonneg (L := L) hp hp2 hε hε1 hM hβ hi
  have hlo := π_pos hp hp2 hε hε1 lo
  nlinarith

/-- PROVED. Auxiliary step: a BNE type that strictly prefers `A` puts no weight on `B`. -/
theorem zero_of_prefers {σ yA yB : ℝ} (hσ : 0 ≤ σ) (hbr : 0 < σ → yA ≤ yB) (h : yB < yA) :
    σ = 0 := by
  by_contra hne
  have := hbr (lt_of_le_of_ne hσ (Ne.symm hne))
  linarith

/-- PROVED. Auxiliary step: the prior falls from an odd state to the next. -/
theorem π_odd_ge (hε : 0 < ε) (hε1 : ε < 1) (hp : 0 < p) (m : ℕ) :
    π p ε (2 * m + 2) ≤ π p ε (2 * m + 1) := by
  show p * ε * (1 - ε) ^ (2 * m + 1) ≤ p * ε * (1 - ε) ^ (2 * m)
  have : 0 < p * ε := by positivity
  rw [pow_succ]
  have h1 : 0 ≤ (1 - ε) ^ (2 * m) := pow_nonneg (by linarith) _
  have := mul_nonneg (mul_nonneg this.le h1) hε.le
  nlinarith

/-- PROVED. Auxiliary step: the prior falls from an even state to the next (uses `p < 1/2`). -/
theorem π_even_ge (hε : 0 < ε) (hε1 : ε < 1) (hp : 0 < p) (hp2 : p < 1 / 2) (m : ℕ) :
    π p ε (2 * m + 1) ≤ π p ε (2 * m) := by
  cases m with
  | zero =>
    show p * ε * (1 - ε) ^ 0 ≤ 1 - p
    simp; nlinarith
  | succ m =>
    show p * ε * (1 - ε) ^ (2 * m + 2) ≤ p * ε * (1 - ε) ^ (2 * m + 1)
    have : 0 < p * ε := by positivity
    rw [pow_succ (1 - ε) (2 * m + 1)]
    have h1 : 0 ≤ (1 - ε) ^ (2 * m + 1) := pow_nonneg (by linarith) _
    have := mul_nonneg (mul_nonneg this.le h1) hε.le
    nlinarith

/-- BRIDGE (Rubinstein 1989). In every Bayesian Nash equilibrium in which individual 1 plays
`A` in `Gₐ`, every type of both individuals plays `A`. -/
theorem email_game (hp : 0 < p) (hp2 : p < 1 / 2) (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 < M)
    (hML : M < L) {σ₁ σ₂ : ℕ → ℝ} (h : IsBNE p ε L M σ₁ σ₂) (h0 : σ₁ 0 = 0) :
    ∀ m, σ₁ m = 0 ∧ σ₂ m = 0 := by
  obtain ⟨h1, h2, b1, b2, -, -⟩ := h
  -- individual 2 of type `m`, once individual 1's type `m` plays `A`
  have step₂ : ∀ m, σ₁ m = 0 → σ₂ m = 0 := by
    intro m hm
    apply zero_of_prefers (h2 m).1 (b2 m)
    have hc : cell₂ m = {2 * m, 2 * m + 1} := rfl
    unfold EU₂
    rw [hc, sum_pair (by omega), sum_pair (by omega)]
    have e1 : t₁ (2 * m) = m := by unfold t₁; omega
    have e2 : t₁ (2 * m + 1) = m + 1 := by unfold t₁; omega
    rw [e1, e2]
    exact prefers_A hp hp2 hε hε1 hM hML (π_even_ge hε hε1 hp hp2 m) hm (h1 (m + 1))
  -- individual 1 of type `m + 1`, once individual 2's type `m` plays `A`
  have step₁ : ∀ m, σ₂ m = 0 → σ₁ (m + 1) = 0 := by
    intro m hm
    apply zero_of_prefers (h1 (m + 1)).1 (b1 (m + 1))
    have hc : cell₁ (m + 1) = {2 * m + 1, 2 * m + 2} := by
      unfold cell₁; rw [ite_eq_right (by omega : ¬ (m + 1 = 0))]; congr 1
    unfold EU₁
    rw [hc, sum_pair (by omega), sum_pair (by omega)]
    have e1 : t₂ (2 * m + 1) = m := by unfold t₂; omega
    have e2 : t₂ (2 * m + 2) = m + 1 := by unfold t₂; omega
    rw [e1, e2]
    exact prefers_A hp hp2 hε hε1 hM hML (π_odd_ge hε hε1 hp m) hm (h2 (m + 1))
  intro m
  induction m with
  | zero => exact ⟨h0, step₂ 0 h0⟩
  | succ m ih =>
    have := step₁ m ih.2
    exact ⟨this, step₂ (m + 1) this⟩

/-- PROVED. Always playing `A` is a Bayesian Nash equilibrium, so `email_game` is not vacuous. -/
theorem allA_isBNE (hp : 0 < p) (hp2 : p < 1 / 2) (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 < M)
    (hL : 0 < L) : IsBNE p ε L M (fun _ => 0) (fun _ => 0) := by
  have key : ∀ s : ℕ, term p ε L M 0 true s ≤ term p ε L M 0 false s := by
    intro s
    rw [term_B_safe]
    have := π_pos hp hp2 hε hε1 s
    have := term_A_nonneg (L := L) hp hp2 hε hε1 hM (β := 0) ⟨le_rfl, zero_le_one⟩ s
    nlinarith
  refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, fun _ => ⟨le_rfl, zero_le_one⟩,
    fun _ h => absurd h (lt_irrefl _), fun _ h => absurd h (lt_irrefl _),
    fun m _ => ?_, fun m _ => ?_⟩
  · exact sum_le_sum fun s _ => key s
  · exact sum_le_sum fun s _ => key s

/-- BRIDGE (Rubinstein 1989). Coordinated attack has probability `0` at every state. -/
theorem never_attack (hp : 0 < p) (hp2 : p < 1 / 2) (hε : 0 < ε) (hε1 : ε < 1) (hM : 0 < M)
    (hML : M < L) {σ₁ σ₂ : ℕ → ℝ} (h : IsBNE p ε L M σ₁ σ₂) (h0 : σ₁ 0 = 0) (s : ℕ) :
    σ₁ (t₁ s) * σ₂ (t₂ s) = 0 := by
  rw [(email_game hp hp2 hε hε1 hM hML h h0 (t₁ s)).1, zero_mul]

/-! ### The knowledge hierarchy -/

/-- DEFINITION. Individual 1 knows `E` at `s`. -/
def K₁ (E : ℕ → Prop) (s : ℕ) : Prop := ∀ s', t₁ s' = t₁ s → E s'

/-- DEFINITION. Individual 2 knows `E` at `s`. -/
def K₂ (E : ℕ → Prop) (s : ℕ) : Prop := ∀ s', t₂ s' = t₂ s → E s'

/-- DEFINITION. Everyone knows `E`, `n` levels deep. -/
def Kn : ℕ → (ℕ → Prop) → ℕ → Prop
  | 0, E => E
  | n + 1, E => fun s => K₁ (Kn n E) s ∧ K₂ (Kn n E) s

/-- DEFINITION. Common knowledge: known at every depth. -/
def CK (E : ℕ → Prop) (s : ℕ) : Prop := ∀ n, Kn n E s

/-- PROVED. The bad game is known to depth `n` exactly at the states `s ≥ n + 1`. -/
theorem depth_iff (n s : ℕ) : Kn n (fun s => 1 ≤ s) s ↔ n + 1 ≤ s := by
  induction n generalizing s with
  | zero => simp [Kn]
  | succ n ih =>
    simp only [Kn, K₁, K₂, ih]
    constructor
    · rintro ⟨k1, k2⟩
      by_contra hs
      push Not at hs
      -- the state just below `n + 1` shares a cell with `n + 1`, or `s` itself is too low
      rcases Nat.lt_or_ge s (n + 1) with hs' | hs'
      · have := k1 s rfl; omega
      · have hsn : s = n + 1 := by omega
        subst hsn
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · have := k2 n (by unfold t₂; omega); omega
        · have := k1 n (by unfold t₁; omega); omega
    · intro hs
      constructor
      · intro s' h; unfold t₁ at h; omega
      · intro s' h; unfold t₂ at h; omega

/-- BRIDGE (Halpern & Moses 1990 [verify]; Rubinstein 1989). After any finite number of
delivered messages the bad game is not common knowledge. -/
theorem not_common_knowledge (s : ℕ) : ¬ CK (fun s => 1 ≤ s) s := by
  intro h
  have := (depth_iff s s).mp (h s)
  omega

/-! ### Public announcement -/

section Public

variable {Ω : Type*}

/-- DEFINITION. Knowledge from an accessibility relation (`R x y`: at `x` the individual
cannot rule out `y`). -/
def Knows (R : Ω → Ω → Prop) (E : Ω → Prop) (x : Ω) : Prop := ∀ y, R x y → E y

/-- DEFINITION. Everyone (of two) knows, `n` deep. -/
def KnR (R₁ R₂ : Ω → Ω → Prop) : ℕ → (Ω → Prop) → Ω → Prop
  | 0, E => E
  | n + 1, E => fun x => Knows R₁ (KnR R₁ R₂ n E) x ∧ Knows R₂ (KnR R₁ R₂ n E) x

/-- DEFINITION. After the public announcement of `E`, states outside `E` are ruled out by both. -/
def announce (R : Ω → Ω → Prop) (E : Ω → Prop) (x y : Ω) : Prop := R x y ∧ E y

/-- PROVED. A public announcement of `E` makes `E` common knowledge at every state of `E`, in
one step: after it, `E` is known to every depth. -/
theorem public_announcement_ck (R₁ R₂ : Ω → Ω → Prop) (E : Ω → Prop) :
    ∀ n x, E x → KnR (announce R₁ E) (announce R₂ E) n E x := by
  intro n
  induction n with
  | zero => intro x hx; exact hx
  | succ n ih =>
    intro x _
    exact ⟨fun y hy => ih y hy.2, fun y hy => ih y hy.2⟩

end Public

end

end Unification.Signalling.GameTheory.EmailGame

#print axioms Unification.Signalling.GameTheory.EmailGame.email_game
#print axioms Unification.Signalling.GameTheory.EmailGame.never_attack
#print axioms Unification.Signalling.GameTheory.EmailGame.depth_iff
#print axioms Unification.Signalling.GameTheory.EmailGame.not_common_knowledge
#print axioms Unification.Signalling.GameTheory.EmailGame.public_announcement_ck
