/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Geodesic.M001
public import Wow189Traceability.Geodesic.M002
public import Wow189Traceability.Geodesic.M003
public import Wow189Traceability.Geodesic.M004
public import Wow189Traceability.Geodesic.M005
public import Wow189Traceability.Geodesic.M006
public import Wow189Traceability.Geodesic.M007
public import Wow189Traceability.Geodesic.M008
public import Wow189Traceability.Geodesic.M009
public import Wow189Traceability.Geodesic.M011
public import Wow189Traceability.Geodesic.M012
public import Wow189Traceability.Geodesic.M013
public import Wow189Traceability.Geodesic.M014
public import Wow189Traceability.Geodesic.M015
public import Wow189Traceability.Geodesic.M016
public import Wow189Traceability.Geodesic.M017
public import Wow189Traceability.Geodesic.M018
public import Wow189Traceability.Geodesic.M019
public import Wow189Traceability.Geodesic.M020
public import Wow189Traceability.Geodesic.M021
public import Wow189Traceability.Geodesic.M022
public import Wow189Traceability.Geodesic.M023
public import Wow189Traceability.Geodesic.M024
public import Wow189Traceability.Geodesic.M025
public import Wow189Traceability.Geodesic.M026
public import Wow189Traceability.Geodesic.M027
public import Wow189Traceability.Geodesic.M028
public import Wow189Traceability.Geodesic.M029
public import Wow189Traceability.Geodesic.M030

@[expose] public section

namespace Wow189Traceability.Geodesic.M031

/-! Lower bounds for the farthest layer of a hypothetical low endpoint. -/

namespace Wow189FarLayer
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (low_unique)
open _root_.Wow189Traceability.Geodesic.M023.Wow189Five (diameter_le_five)
open _root_.Wow189Traceability.Geodesic.M028.Wow189EvenSpheres (sphere_two_four_card_le)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each vertex five steps from the low endpoint has at least |S₂(z)|
neighbors in the same farthest layer. -/
theorem far_layer_internal_degree (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z v : V} (hz : G.degree z < G.secondSmallestDegree) (hv : G.dist z v = 5) :
    (Finset.univ.filter fun w => G.dist z w = 2).card ≤
      ((G.neighborFinset v).filter fun w => G.dist z w = 5).card := by
  classical
  have high : G.secondSmallestDegree ≤ G.degree v := by
    by_contra! lo
    have eq := low_unique lo hz
    rw [eq, dist_self] at hv
    contradiction
  let B := G.neighborFinset v
  let F := B.filter fun w => G.dist z w = 5
  let L := Finset.univ.filter fun w => G.dist z w = 4
  have incl : B ⊆ L ∪ F := by
    intro w hw
    have adj := (G.mem_neighborFinset v w).mp hw
    have tri := h.dist_triangle (u := z) (v := w) (w := v)
    rw [dist_eq_one_iff_adj.mpr adj.symm] at tri
    have cap := diameter_le_five h hs z w
    rcases (show G.dist z w = 4 ∨ G.dist z w = 5 by omega) with e | e
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,e⟩)
  have count := (Finset.card_le_card incl).trans (Finset.card_union_le _ _)
  have budget := sphere_two_four_card_le hs z
  dsimp only [B,L,F] at count
  rw [G.card_neighborFinset_eq_degree] at count
  omega

/-- A high neighbor of z fits inside the first two layers together with z.
Consequently its second layer is at least sigma minus the degree of z. -/
theorem near_layer_size (h : G.Connected) {z a : V}
    (ha : G.Adj z a) (high : G.secondSmallestDegree ≤ G.degree a) :
    G.secondSmallestDegree ≤ G.degree z + (Finset.univ.filter fun w => G.dist z w = 2).card := by
  classical
  let A := insert a (G.neighborFinset a)
  let Z := insert z (G.neighborFinset z)
  let C := Finset.univ.filter fun w => G.dist z w = 2
  have inc : A ⊆ Z ∪ C := by
    intro w hw
    have bound : G.dist z w ≤ 2 := by
      rcases Finset.mem_insert.mp hw with rfl | adj
      · rw [dist_eq_one_iff_adj.mpr ha]; decide
      · have tri := h.dist_triangle (u := z) (v := a) (w := w)
        rw [dist_eq_one_iff_adj.mpr ha, dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset a w).mp adj)] at tri
        exact tri
    by_cases zero : G.dist z w = 0
    · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl (h.dist_eq_zero_iff.mp zero).symm))
    by_cases one : G.dist z w = 1
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem ((G.mem_neighborFinset z w).mpr
        (dist_eq_one_iff_adj.mp one)))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩)
  have count := (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
  simp [A,Z,C,Finset.card_insert_of_notMem] at count
  omega

/-- Every distance-five low endpoint forces its farthest layer to have
more vertices than its degree deficit from sigma. -/
theorem far_layer_size (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z v : V} (hz : G.degree z < G.secondSmallestDegree) (hv : G.dist z v = 5) :
    G.secondSmallestDegree + 1 ≤ G.degree z + (Finset.univ.filter fun w => G.dist z w = 5).card := by
  classical
  obtain ⟨a,ha⟩ := h.preconnected.exists_adj_of_nontrivial z
  have high : G.secondSmallestDegree ≤ G.degree a := by
    by_contra! lo
    exact ha.ne (low_unique hz lo)
  have near := near_layer_size h ha high
  have far := far_layer_internal_degree h hs hz hv
  let S := (G.neighborFinset v).filter fun w => G.dist z w = 5
  have inc : insert v S ⊆ (Finset.univ.filter fun w => G.dist z w = 5) := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
  have card := Finset.card_le_card inc
  have nv : v ∉ S := fun hv => G.notMem_neighborFinset_self v (Finset.mem_filter.mp hv).1
  rw [Finset.card_insert_of_notMem nv] at card
  dsimp only [S] at card
  omega

end Wow189FarLayer
