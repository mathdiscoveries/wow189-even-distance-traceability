/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Geodesic.Ledger
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace Wow189Traceability.Case21

/-! Counting even distances along a shortest path. -/


/- Diameter split for the traceability conjecture. -/



/-! Bridges and complementary distance parities. -/


namespace Wow189Separator
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M006.Wow189Cut (Attached no_three_branches)
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
variable [DecidableRel G.Adj] [Nontrivial V]

/-- In every finite connected graph satisfying the even-distance bound, deleting any one vertex leaves at most two connected components. -/
theorem components_after_deletion (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (v : V) : Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 2 := by
  classical
  let H := G.induce {w : V | w ≠ v}
  change Nat.card H.ConnectedComponent ≤ 2
  by_contra! hn
  have h3 : Fintype.card (Fin 3) ≤ Fintype.card H.ConnectedComponent := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h3
  let part (c : H.ConnectedComponent) := Finset.univ.filter
    (fun w : V => ∃ hw : w ≠ v, H.connectedComponentMk ⟨w,hw⟩ = c)
  have mem (c : H.ConnectedComponent) (w : V) :
      w ∈ part c ↔ ∃ hw : w ≠ v, H.connectedComponentMk ⟨w,hw⟩ = c := by simp [part]
  have att (c : H.ConnectedComponent) : Attached (G := G) v (part c) := by
    refine ⟨by simp [mem], ?_, ?_⟩
    · obtain ⟨x,hx⟩ := c.exists_rep
      exact ⟨x.val,(mem _ _).mpr ⟨x.property,hx⟩⟩
    · intro x hx y hxy
      by_cases hy : y = v
      · exact Or.inr hy
      obtain ⟨hx',hm⟩ := (mem _ _).mp hx
      have adj : H.Adj ⟨x,hx'⟩ ⟨y,hy⟩ := hxy
      exact Or.inl ((mem _ _).mpr ⟨hy,(ConnectedComponent.connectedComponentMk_eq_of_adj adj).symm.trans hm⟩)
  have dis (i j : Fin 3) (hne : i ≠ j) : Disjoint (part (e i)) (part (e j)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,ha⟩ := (mem _ _).mp hx
    obtain ⟨_,hb⟩ := (mem _ _).mp hy
    exact hne (e.injective (ha.symm.trans hb))
  exact no_three_branches h hs (att (e 0)) (att (e 1)) (att (e 2))
    (dis 0 1 (by decide)) (dis 0 2 (by decide)) (dis 1 2 (by decide))

end Wow189Separator


/-! Equality in the cardinal bound for a side of a cut. -/


/-! End-layer saturation on a geodesic of length five. -/

open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (low_unique)
open _root_.Wow189Traceability.Geodesic.M025.Wow189FiveFar (low_far_neighbor)
open _root_.Wow189Traceability.Geodesic.M028.Wow189EvenSpheres (sphere_two_four_card_le)
open _root_.Wow189Traceability.Geodesic.M030.Wow189ThinLayer (two_le_internal_sphere eccentric_low_deficit)
open _root_.Wow189Traceability.Geodesic.M031.Wow189FarLayer (far_layer_internal_degree near_layer_size far_layer_size)


open SimpleGraph
/-! Degree bounds from the distance profiles of witnesses to a five-edge geodesic. -/


/- Degree bounds from the distance profiles of witnesses to a five-edge geodesic. -/


/-! Endpoint restrictions for a tight second sphere. -/


/-! High vertices at distance at least three. -/

end Wow189Traceability.Case21
