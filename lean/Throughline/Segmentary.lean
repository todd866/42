/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Anthro.Legibility.Segmentary
import Anthro.SocialStructure.NestedLayers

/-!
# Throughline: a segmentary lineage is a multilevel society

`Anthro.Legibility.Segmentary` models segmentary opposition with a `Lineage`: persons
grouped by their `k`-th ancestor, segments nested as `k` grows. The upstream library and
`Anthro.SocialStructure.NestedLayers` model multilevel societies as a monotone chain of
partitions (`Unification.Anthro.Nested.MultilevelSociety`). The two were formalised
separately.

* `lineageSociety`: a lineage whose generation-0 ancestor identifies each person and whose
  generation-`D` ancestor is shared by everyone is a `MultilevelSociety` of depth `D`
  (DEFINITION, built with the upstream `MultilevelSociety.ofMapChain`, which applies
  `ofSetoidChain` to `mapKerSetoid`).
* `part_eq_group`: its level-`l` unit containing `x` is exactly the segment `group L l x`
  (PROVED).
* `segment_card_le_pow`: hence the branching bound of `NestedLayers` applies to segments:
  if every segment splits into at most `b` sub-segments one generation down, a level-`l`
  segment has at most `b ^ l` members (PROVED, an instance of
  `card_part_le_pow_of_branching`).
-/

namespace Unification.Throughline.Segmentary

open Finset Unification.Anthro.Nested Unification.Anthro.Legibility.Segmentary

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- DEFINITION. Persons related at level `l`: they share their `l`-th ancestor.
Alias of `Unification.Anthro.Nested.mapKerSetoid` in the upstream package `whole`. -/
abbrev ancSetoid (L : Lineage P V) (l : ℕ) : Setoid P :=
  Unification.Anthro.Nested.mapKerSetoid (L.anc l)

/-- DEFINITION. A segmentary lineage as a multilevel society of depth `D`.
Built with `Unification.Anthro.Nested.MultilevelSociety.ofMapChain` in the upstream package
`whole` (which applies `ofSetoidChain` to `mapKerSetoid`). -/
def lineageSociety (L : Lineage P V) (D : ℕ)
    (hbot : ∀ x y : P, L.anc 0 x = L.anc 0 y ↔ x = y)
    (htop : ∀ x y : P, L.anc D x = L.anc D y) :
    MultilevelSociety (univ : Finset P) D :=
  MultilevelSociety.ofMapChain univ D L.anc
    (fun x _ y _ => hbot x y) (fun x _ y _ => htop x y)
    (fun l _ x y h => L.nested l x y h)

/-- PROVED. **Units are segments.** The level-`l` unit of `lineageSociety` containing `x`
is the segment `group L l x` of `Anthro.Legibility.Segmentary`.
Proof: the general lemma `Unification.Anthro.Nested.MultilevelSociety.ofMapChain_part` in the upstream package `whole`. -/
theorem part_eq_group (L : Lineage P V) (D : ℕ)
    (hbot : ∀ x y : P, L.anc 0 x = L.anc 0 y ↔ x = y)
    (htop : ∀ x y : P, L.anc D x = L.anc D y) (l : ℕ) (x : P) :
    ((lineageSociety L D hbot htop).level l).part x = group L l x := by
  rw [lineageSociety, MultilevelSociety.ofMapChain_part univ D L.anc _ _ _ l (mem_univ x)]
  ext y
  simp [mem_group, eq_comm]

/-- PROVED. **Segment sizes obey the multilevel branching bound.** If every unit one
level up has at most `b` child units (`childCount` of `NestedLayers`), then every
level-`l` segment of the lineage, `l ≤ D`, has at most `b ^ l` members. -/
theorem segment_card_le_pow (L : Lineage P V) (D : ℕ)
    (hbot : ∀ x y : P, L.anc 0 x = L.anc 0 y ↔ x = y)
    (htop : ∀ x y : P, L.anc D x = L.anc D y) {b : ℕ}
    (hbranch : ∀ l (hl : l < D), ∀ a ∈ ((lineageSociety L D hbot htop).level (l + 1)).parts,
      Unification.Anthro.SocialStructure.childCount (lineageSociety L D hbot htop) hl a ≤ b)
    {l : ℕ} (hl : l ≤ D) (x : P) :
    (group L l x).card ≤ b ^ l := by
  rw [← part_eq_group L D hbot htop l x]
  exact Unification.Anthro.SocialStructure.card_part_le_pow_of_branching _ hbranch l hl _
    (((lineageSociety L D hbot htop).level l).part_mem.2 (mem_univ x))

end Unification.Throughline.Segmentary
