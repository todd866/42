/-
Copyright (c) 2026 Ian Todd. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

set_option linter.unusedSectionVars false

/-!
# Weak ties: bridges lie in no triangle, so under strong triadic closure they are weak

A social network is a simple graph `G`. An edge `uv` is a bridge (Mathlib's `IsBridge`) if
removing it leaves `u` and `v` unreachable from each other; it is a local bridge if `u` and `v`
have no common neighbour (the edge lies in no triangle). Each edge is labelled strong or weak.
Strong triadic closure (`StrongTriadicClosure`): if `u` has strong ties to `v` and to `w`
(`v ≠ w`), then `v` and `w` are adjacent.

* `bridge_no_triangle` (BRIDGE): a bridge lies in no triangle; so every bridge is a local
  bridge (`IsBridge.isLocalBridge`).
* `localBridge_weak` (BRIDGE, Granovetter 1973 in the formulation of Easley & Kleinberg 2010):
  under strong triadic closure, if `u` has at least two strong ties, every local bridge at `u`
  is weak. `bridge_weak`: the same for bridges.

Author's reading (THESIS, not proved here): the ties that join otherwise separate parts of a
network carry the low-bandwidth record between them; the dense strong-tie clusters are where
the high-dimensional exchange happens.

## References
* M. S. Granovetter, *The strength of weak ties*, American Journal of Sociology 78 (1973),
  1360–1380.
* D. Easley & J. Kleinberg, *Networks, Crowds, and Markets*, Cambridge University Press (2010),
  Chapter 3. [verify: chapter]
-/

namespace Unification.Signalling.GameTheory.WeakTies

variable {V : Type*} (G : SimpleGraph V)

/-- DEFINITION. `uv` is a local bridge: an edge whose endpoints have no common neighbour. -/
def IsLocalBridge (u v : V) : Prop := G.Adj u v ∧ ∀ w, ¬ (G.Adj u w ∧ G.Adj v w)

/-- DEFINITION. Strong triadic closure for a labelling `strong` of the edges: two strong ties
at a common individual close into an edge. -/
def StrongTriadicClosure (strong : V → V → Prop) : Prop :=
  ∀ u v w, v ≠ w → G.Adj u v → G.Adj u w → strong u v → strong u w → G.Adj v w

/-- BRIDGE. A bridge lies in no triangle: if `u` and `v` have a common neighbour `w`, the walk
`u – w – v` avoids the edge `uv`. -/
theorem bridge_no_triangle {u v w : V} (hb : G.IsBridge s(u, v)) (hu : G.Adj u w)
    (hv : G.Adj v w) : False := by
  rw [SimpleGraph.isBridge_iff] at hb
  apply hb
  have huv : u ≠ v := by
    rintro rfl
    exact hb (SimpleGraph.Reachable.refl _)
  have hwu : w ≠ u := (G.ne_of_adj hu).symm
  have hwv : w ≠ v := (G.ne_of_adj hv).symm
  have h1 : (G.deleteEdges {s(u, v)}).Adj u w := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hu, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hwv h
    · exact huv.symm (h.symm.trans rfl) |>.elim
  have h2 : (G.deleteEdges {s(u, v)}).Adj w v := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hv.symm, ?_⟩
    simp only [Set.mem_singleton_iff, Sym2.eq_iff]
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact hwu h
    · exact hwv h
  exact h1.reachable.trans h2.reachable

/-- BRIDGE. Every bridge (between adjacent individuals) is a local bridge. -/
theorem IsBridge.isLocalBridge {u v : V} (hb : G.IsBridge s(u, v)) (huv : G.Adj u v) :
    IsLocalBridge G u v :=
  ⟨huv, fun _ ⟨hu, hv⟩ => bridge_no_triangle G hb hu hv⟩

/-- BRIDGE (Granovetter 1973; Easley & Kleinberg 2010). Under strong triadic closure, if `u`
has a strong tie to some `w ≠ v`, a local bridge `uv` is not strong. -/
theorem localBridge_weak (strong : V → V → Prop) (hstc : StrongTriadicClosure G strong)
    {u v w : V} (hlb : IsLocalBridge G u v) (hw : w ≠ v) (huw : G.Adj u w)
    (hsw : strong u w) : ¬ strong u v := by
  intro hsv
  have := hstc u v w hw.symm hlb.1 huw hsv hsw
  exact hlb.2 w ⟨huw, this⟩

/-- BRIDGE (Granovetter 1973). Under strong triadic closure, if `u` has a strong tie to some
`w ≠ v`, a bridge `uv` is weak. -/
theorem bridge_weak (strong : V → V → Prop) (hstc : StrongTriadicClosure G strong)
    {u v w : V} (hb : G.IsBridge s(u, v)) (huv : G.Adj u v) (hw : w ≠ v) (huw : G.Adj u w)
    (hsw : strong u w) : ¬ strong u v :=
  localBridge_weak G strong hstc (IsBridge.isLocalBridge G hb huv) hw huw hsw

end Unification.Signalling.GameTheory.WeakTies

#print axioms Unification.Signalling.GameTheory.WeakTies.bridge_no_triangle
#print axioms Unification.Signalling.GameTheory.WeakTies.localBridge_weak
#print axioms Unification.Signalling.GameTheory.WeakTies.bridge_weak
