/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/

import Mathlib.Tactic
import Mathlib.Combinatorics.Pigeonhole

/-!
# Unicity: when a record cannot pick out its reading

Abstract model of an undeciphered record. There is a finite set `Ks` of candidate **keys**
(sign-to-meaning assignments a reader might hold), a finite set `Ps` of admissible **messages**,
and a finite set `Cs` of **records** (sign sequences that could be written down). A family
`enc : K → P → C` says which record a message becomes under a key. A **reading** of a record
`c` is a pair `(k, p)` with `enc k p = c`.

Readers are individuals: a key is what one reader holds, a reading is what one reader proposes.
No collective reader appears.

## Results

* `sum_readings`: double counting, `∑_{c ∈ Cs} #readings(c) = |Ks|·|Ps|`.
* `readings_card_le_keys`: when each key is injective on messages, a record has at most `|Ks|`
  readings, one per key; so all ambiguity comes from not knowing the key
  (`readings_card_le_one_of_single_key`).
* `exists_ambiguous`: pigeonhole; if `|Cs| < |Ks|·|Ps|` some record has at least two readings.
* `avgReadings_eq`, `exists_readings_ge_avg`: the average number of readings per record is
  `|Ks|·|Ps|/|Cs|`, and some record reaches it.
* `readings_anchor_subset`, `avgReadings_anchor`, `total_readings_anchor`: an anchor or crib
  (a calendar sequence, a bilingual) cuts the keys to `K' ⊆ Ks`; the same bounds hold with `|K'|`
  and the average falls by exactly the factor `|K'|/|Ks|`.
* `parallelKeys_*`: two records that share a segment must be read with one key, and the two
  messages must agree on the shared positions. The surviving key set shrinks monotonically as
  more shared positions are found (`parallelKeys_antitone_segment`) or as the anchor tightens
  (`parallelKeys_mono_keys`), and is never larger than the set of keys that read either record
  alone. For letter-by-letter keys the agreement is automatic
  (`substitution_agrees_on_shared`): the same sign gets the same meaning in both records.

The counting is the combinatorial core of Shannon's unicity distance (1949) (BRIDGE in
`docs/SCRIPT.md`). Any reading of a particular script is THESIS and stays out of the statements.
-/

namespace Unification.Anthro.Script.Unicity

open Finset

variable {K P C : Type*} [DecidableEq C]

/-! ## Readings of a record -/

/-- Readings of the record `c`: key–message pairs from `Ks ×ˢ Ps` that `enc` sends to `c`. -/
def readings (enc : K → P → C) (Ks : Finset K) (Ps : Finset P) (c : C) : Finset (K × P) :=
  (Ks ×ˢ Ps).filter fun kp => enc kp.1 kp.2 = c

/-- Every candidate key sends every admissible message into the record set. -/
def MapsInto (enc : K → P → C) (Ks : Finset K) (Ps : Finset P) (Cs : Finset C) : Prop :=
  ∀ k ∈ Ks, ∀ p ∈ Ps, enc k p ∈ Cs

/-- Each key is injective on the admissible messages (a key is a cipher, not a hash). -/
def KeyInjective (enc : K → P → C) (Ks : Finset K) (Ps : Finset P) : Prop :=
  ∀ k ∈ Ks, Set.InjOn (enc k) Ps

theorem mem_readings {enc : K → P → C} {Ks : Finset K} {Ps : Finset P} {c : C} {kp : K × P} :
    kp ∈ readings enc Ks Ps c ↔ kp.1 ∈ Ks ∧ kp.2 ∈ Ps ∧ enc kp.1 kp.2 = c := by
  simp [readings, and_assoc]

/-- **Double counting.** Summed over all records, the readings number `|Ks|·|Ps|`. -/
theorem sum_readings {enc : K → P → C} {Ks : Finset K} {Ps : Finset P} {Cs : Finset C}
    (h : MapsInto enc Ks Ps Cs) :
    ∑ c ∈ Cs, (readings enc Ks Ps c).card = Ks.card * Ps.card := by
  rw [← card_product]
  refine (card_eq_sum_card_fiberwise (f := fun kp : K × P => enc kp.1 kp.2) ?_).symm
  intro kp hkp
  rw [mem_coe, mem_product] at hkp
  exact h _ hkp.1 _ hkp.2

/-- **One reading per key.** If each key is injective on messages, a record has at most `|Ks|`
readings. -/
theorem readings_card_le_keys {enc : K → P → C} {Ks : Finset K} {Ps : Finset P}
    (hinj : KeyInjective enc Ks Ps) (c : C) :
    (readings enc Ks Ps c).card ≤ Ks.card := by
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro kp hkp
    exact (mem_readings.1 hkp).1
  · rintro ⟨k, p⟩ h₁ ⟨k', p'⟩ h₂ hk
    simp only at hk
    subst hk
    have h₁ := mem_readings.1 h₁
    have h₂ := mem_readings.1 h₂
    have : p = p' := hinj k h₁.1 h₁.2.1 h₂.2.1 (h₁.2.2.trans h₂.2.2.symm)
    rw [this]

/-- With at most one candidate key and injective keys, no record is ambiguous. -/
theorem readings_card_le_one_of_single_key {enc : K → P → C} {Ks : Finset K} {Ps : Finset P}
    (hinj : KeyInjective enc Ks Ps) (hK : Ks.card ≤ 1) (c : C) :
    (readings enc Ks Ps c).card ≤ 1 :=
  (readings_card_le_keys hinj c).trans hK

/-- **Pigeonhole.** If key–message pairs outnumber records, some record has at least two
readings. -/
theorem exists_ambiguous {enc : K → P → C} {Ks : Finset K} {Ps : Finset P} {Cs : Finset C}
    (h : MapsInto enc Ks Ps Cs) (hlt : Cs.card < Ks.card * Ps.card) :
    ∃ c ∈ Cs, 1 < (readings enc Ks Ps c).card := by
  have hmaps : ∀ kp ∈ Ks ×ˢ Ps, (fun kp : K × P => enc kp.1 kp.2) kp ∈ Cs := by
    intro kp hkp
    rw [mem_product] at hkp
    exact h _ hkp.1 _ hkp.2
  obtain ⟨c, hc, hcard⟩ :=
    exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps (n := 1)
      (by rw [card_product, mul_one]; exact hlt)
  exact ⟨c, hc, hcard⟩

/-- Average number of readings per record. -/
noncomputable def avgReadings (enc : K → P → C) (Ks : Finset K) (Ps : Finset P)
    (Cs : Finset C) : ℚ :=
  (∑ c ∈ Cs, ((readings enc Ks Ps c).card : ℚ)) / Cs.card

/-- **The average is `|Ks|·|Ps|/|Cs|`.** -/
theorem avgReadings_eq {enc : K → P → C} {Ks : Finset K} {Ps : Finset P} {Cs : Finset C}
    (h : MapsInto enc Ks Ps Cs) :
    avgReadings enc Ks Ps Cs = (Ks.card * Ps.card : ℚ) / Cs.card := by
  unfold avgReadings
  rw [← Nat.cast_sum, sum_readings h]
  push_cast
  rfl

/-- **Some record reaches the average**: `|Ks|·|Ps| ≤ |Cs|·#readings(c)` for some `c ∈ Cs`. -/
theorem exists_readings_ge_avg {enc : K → P → C} {Ks : Finset K} {Ps : Finset P}
    {Cs : Finset C} (h : MapsInto enc Ks Ps Cs) (hC : Cs.Nonempty) :
    ∃ c ∈ Cs, Ks.card * Ps.card ≤ Cs.card * (readings enc Ks Ps c).card := by
  by_contra hne
  push Not at hne
  have hlt : ∑ c ∈ Cs, Cs.card * (readings enc Ks Ps c).card <
      ∑ _c ∈ Cs, Ks.card * Ps.card := sum_lt_sum_of_nonempty hC hne
  rw [← mul_sum, sum_readings h, sum_const, smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-! ## Anchors and cribs -/

/-- An anchor that cuts the keys to `K' ⊆ Ks` can only remove readings. -/
theorem readings_anchor_subset {enc : K → P → C} {Ks K' : Finset K} {Ps : Finset P}
    (hsub : K' ⊆ Ks) (c : C) :
    readings enc K' Ps c ⊆ readings enc Ks Ps c := by
  intro kp hkp
  rw [mem_readings] at hkp ⊢
  exact ⟨hsub hkp.1, hkp.2⟩

omit [DecidableEq C] in
/-- The maps-into hypothesis passes to an anchored key set. -/
theorem MapsInto.anchor {enc : K → P → C} {Ks K' : Finset K} {Ps : Finset P} {Cs : Finset C}
    (h : MapsInto enc Ks Ps Cs) (hsub : K' ⊆ Ks) : MapsInto enc K' Ps Cs :=
  fun k hk => h k (hsub hk)

omit [DecidableEq C] in
/-- Key injectivity passes to an anchored key set. -/
theorem KeyInjective.anchor {enc : K → P → C} {Ks K' : Finset K} {Ps : Finset P}
    (h : KeyInjective enc Ks Ps) (hsub : K' ⊆ Ks) : KeyInjective enc K' Ps :=
  fun k hk => h k (hsub hk)

/-- **Improvement factor, in totals.** After the anchor, total readings times `|Ks|` equal total
readings before times `|K'|`: the anchor divides the readings by exactly `|Ks|/|K'|`. -/
theorem total_readings_anchor {enc : K → P → C} {Ks K' : Finset K} {Ps : Finset P}
    {Cs : Finset C} (h : MapsInto enc Ks Ps Cs) (hsub : K' ⊆ Ks) :
    Ks.card * ∑ c ∈ Cs, (readings enc K' Ps c).card =
      K'.card * ∑ c ∈ Cs, (readings enc Ks Ps c).card := by
  rw [sum_readings h, sum_readings (h.anchor hsub)]
  ring

/-- **Improvement factor, in averages.** The anchored average is the old average times
`|K'|/|Ks|`. -/
theorem avgReadings_anchor {enc : K → P → C} {Ks K' : Finset K} {Ps : Finset P}
    {Cs : Finset C} (h : MapsInto enc Ks Ps Cs) (hsub : K' ⊆ Ks) (hK : Ks.Nonempty) :
    avgReadings enc K' Ps Cs = ((K'.card : ℚ) / Ks.card) * avgReadings enc Ks Ps Cs := by
  rw [avgReadings_eq h, avgReadings_eq (h.anchor hsub)]
  have : (Ks.card : ℚ) ≠ 0 := by exact_mod_cast hK.card_pos.ne'
  rcases Nat.eq_zero_or_pos Cs.card with hC | hC
  · simp [hC]
  · field_simp

/-- **Pigeonhole after the anchor.** Ambiguity is still forced while `|Cs| < |K'|·|Ps|`. -/
theorem exists_ambiguous_anchor {enc : K → P → C} {Ks K' : Finset K} {Ps : Finset P}
    {Cs : Finset C} (h : MapsInto enc Ks Ps Cs) (hsub : K' ⊆ Ks)
    (hlt : Cs.card < K'.card * Ps.card) :
    ∃ c ∈ Cs, 1 < (readings enc K' Ps c).card :=
  exists_ambiguous (h.anchor hsub) hlt

/-! ## Parallel passages -/

variable {n : ℕ} {M Sg : Type*}

/-- Two messages agree on the shared positions `S`: position `i` of the first and position `j`
of the second carry the same meaning for every `(i, j) ∈ S`. -/
def AgreeOn (S : Finset (Fin n × Fin n)) (p₁ p₂ : Fin n → M) : Prop :=
  ∀ ij ∈ S, p₁ ij.1 = p₂ ij.2

/-- Two records share the segment `S`: they carry the same sign at each pair of positions. -/
def SharesSegment (S : Finset (Fin n × Fin n)) (c₁ c₂ : Fin n → Sg) : Prop :=
  ∀ ij ∈ S, c₁ ij.1 = c₂ ij.2

open Classical in
/-- Keys that read `c` at all. -/
noncomputable def keysReading (enc : K → P → C) (Ks : Finset K) (Ps : Finset P) (c : C) : Finset K :=
  Ks.filter fun k => ∃ p ∈ Ps, enc k p = c

open Classical in
/-- **Keys surviving a parallel passage.** One key reads both records, and the two messages agree
on the shared positions. -/
noncomputable def parallelKeys (enc : K → (Fin n → M) → (Fin n → Sg)) (Ks : Finset K)
    (Ps : Finset (Fin n → M)) (c₁ c₂ : Fin n → Sg) (S : Finset (Fin n × Fin n)) : Finset K :=
  Ks.filter fun k => ∃ p₁ ∈ Ps, ∃ p₂ ∈ Ps, enc k p₁ = c₁ ∧ enc k p₂ = c₂ ∧ AgreeOn S p₁ p₂

variable [DecidableEq K] [DecidableEq Sg]

omit [DecidableEq K] [DecidableEq Sg] in
/-- **The cut is monotone in the segment.** Finding more shared positions can only remove
keys. -/
theorem parallelKeys_antitone_segment {enc : K → (Fin n → M) → (Fin n → Sg)} {Ks : Finset K}
    {Ps : Finset (Fin n → M)} {c₁ c₂ : Fin n → Sg} {S S' : Finset (Fin n × Fin n)}
    (hS : S ⊆ S') :
    parallelKeys enc Ks Ps c₁ c₂ S' ⊆ parallelKeys enc Ks Ps c₁ c₂ S := by
  intro k hk
  simp only [parallelKeys, mem_filter] at hk ⊢
  obtain ⟨hkK, p₁, hp₁, p₂, hp₂, e₁, e₂, hag⟩ := hk
  exact ⟨hkK, p₁, hp₁, p₂, hp₂, e₁, e₂, fun ij hij => hag ij (hS hij)⟩

omit [DecidableEq K] [DecidableEq Sg] in
/-- **The cut is monotone in the anchor.** Fewer candidate keys, fewer survivors. -/
theorem parallelKeys_mono_keys {enc : K → (Fin n → M) → (Fin n → Sg)} {Ks K' : Finset K}
    {Ps : Finset (Fin n → M)} {c₁ c₂ : Fin n → Sg} {S : Finset (Fin n × Fin n)}
    (hsub : K' ⊆ Ks) :
    parallelKeys enc K' Ps c₁ c₂ S ⊆ parallelKeys enc Ks Ps c₁ c₂ S := by
  intro k hk
  simp only [parallelKeys, mem_filter] at hk ⊢
  exact ⟨hsub hk.1, hk.2⟩

/-- The survivors read the first record and the second record. -/
theorem parallelKeys_subset_inter {enc : K → (Fin n → M) → (Fin n → Sg)} {Ks : Finset K}
    {Ps : Finset (Fin n → M)} {c₁ c₂ : Fin n → Sg} {S : Finset (Fin n × Fin n)} :
    parallelKeys enc Ks Ps c₁ c₂ S ⊆
      keysReading enc Ks Ps c₁ ∩ keysReading enc Ks Ps c₂ := by
  intro k hk
  simp only [parallelKeys, keysReading, mem_filter, mem_inter] at hk ⊢
  obtain ⟨hkK, p₁, hp₁, p₂, hp₂, e₁, e₂, -⟩ := hk
  exact ⟨⟨hkK, p₁, hp₁, e₁⟩, hkK, p₂, hp₂, e₂⟩

/-- With no shared positions recorded, the survivors are exactly the keys that read both
records. -/
theorem parallelKeys_empty {enc : K → (Fin n → M) → (Fin n → Sg)} {Ks : Finset K}
    {Ps : Finset (Fin n → M)} {c₁ c₂ : Fin n → Sg} :
    parallelKeys enc Ks Ps c₁ c₂ ∅ = keysReading enc Ks Ps c₁ ∩ keysReading enc Ks Ps c₂ := by
  ext k
  simp only [parallelKeys, keysReading, mem_filter, mem_inter, AgreeOn, notMem_empty,
    IsEmpty.forall_iff, implies_true, and_true]
  constructor
  · rintro ⟨hkK, p₁, hp₁, p₂, hp₂, e₁, e₂⟩
    exact ⟨⟨hkK, p₁, hp₁, e₁⟩, hkK, p₂, hp₂, e₂⟩
  · rintro ⟨⟨hkK, p₁, hp₁, e₁⟩, -, p₂, hp₂, e₂⟩
    exact ⟨hkK, p₁, hp₁, p₂, hp₂, e₁, e₂⟩

/-- The keys reading a record are at most its readings in number. -/
theorem card_keysReading_le (enc : K → P → C) (Ks : Finset K) (Ps : Finset P) (c : C) :
    (keysReading enc Ks Ps c).card ≤ (readings enc Ks Ps c).card := by
  classical
  have hsub : keysReading enc Ks Ps c ⊆ (readings enc Ks Ps c).image Prod.fst := by
    intro k hk
    simp only [keysReading, mem_filter] at hk
    obtain ⟨hkK, p, hp, e⟩ := hk
    exact mem_image.2 ⟨(k, p), mem_readings.2 ⟨hkK, hp, e⟩, rfl⟩
  exact (card_le_card hsub).trans card_image_le

/-- **Survivors are bounded by either record's readings.** -/
theorem card_parallelKeys_le {enc : K → (Fin n → M) → (Fin n → Sg)} {Ks : Finset K}
    {Ps : Finset (Fin n → M)} {c₁ c₂ : Fin n → Sg} {S : Finset (Fin n × Fin n)} :
    (parallelKeys enc Ks Ps c₁ c₂ S).card ≤
      min (readings enc Ks Ps c₁).card (readings enc Ks Ps c₂).card := by
  have h := card_le_card (parallelKeys_subset_inter (enc := enc) (Ks := Ks) (Ps := Ps)
    (c₁ := c₁) (c₂ := c₂) (S := S))
  refine le_min ?_ ?_
  · exact h.trans ((card_le_card inter_subset_left).trans (card_keysReading_le _ _ _ _))
  · exact h.trans ((card_le_card inter_subset_right).trans (card_keysReading_le _ _ _ _))

omit [DecidableEq K] [DecidableEq Sg] in
/-- **Same sign, same meaning.** If a key acts sign by sign (`enc k p = σ k ∘ p` with `σ k`
injective on meanings), any two messages it sends to records sharing a segment agree on the
segment. -/
theorem substitution_agrees_on_shared {σ : K → M → Sg} (hσ : ∀ k, Function.Injective (σ k))
    {k : K} {p₁ p₂ : Fin n → M} {c₁ c₂ : Fin n → Sg} {S : Finset (Fin n × Fin n)}
    (e₁ : σ k ∘ p₁ = c₁) (e₂ : σ k ∘ p₂ = c₂) (hshare : SharesSegment S c₁ c₂) :
    AgreeOn S p₁ p₂ := by
  intro ij hij
  apply hσ k
  have h := hshare ij hij
  rw [← e₁, ← e₂] at h
  exact h

/-- For sign-by-sign keys, the shared segment adds no cut beyond reading both records with one
key: the survivors are the keys reading both. -/
theorem parallelKeys_substitution {σ : K → M → Sg} (hσ : ∀ k, Function.Injective (σ k))
    {Ks : Finset K} {Ps : Finset (Fin n → M)} {c₁ c₂ : Fin n → Sg}
    {S : Finset (Fin n × Fin n)} (hshare : SharesSegment S c₁ c₂) :
    parallelKeys (fun k p => σ k ∘ p) Ks Ps c₁ c₂ S =
      keysReading (fun k p => σ k ∘ p) Ks Ps c₁ ∩ keysReading (fun k p => σ k ∘ p) Ks Ps c₂ := by
  refine subset_antisymm parallelKeys_subset_inter ?_
  intro k hk
  simp only [parallelKeys, keysReading, mem_filter, mem_inter] at hk ⊢
  obtain ⟨⟨hkK, p₁, hp₁, e₁⟩, -, p₂, hp₂, e₂⟩ := hk
  exact ⟨hkK, p₁, hp₁, p₂, hp₂, e₁, e₂, substitution_agrees_on_shared hσ e₁ e₂ hshare⟩

end Unification.Anthro.Script.Unicity

open Lean in
run_cmd do
  let declarations := (← getEnv).constants.foldStage2
    (fun names name _ => names.push name) (#[] : Array Name)
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  for name in declarations do
    let axioms ← collectAxioms name
    let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
    unless unexpected.isEmpty do
      throwError "collectAxioms {name}: unexpected axioms {unexpected.toList}"
    for axiomName in axioms do
      unless used.contains axiomName do
        used := used.push axiomName
  let found := allowed.filter used.contains
  logInfo m!"Lean.collectAxioms: {declarations.size} declarations, axioms {found.toList}, 0 unexpected"
