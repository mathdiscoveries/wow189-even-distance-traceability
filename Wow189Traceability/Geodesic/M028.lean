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

@[expose] public section

namespace Wow189Traceability.Geodesic.M028

/-! Even spheres around a vertex at the far end of the lone sub-σ vertex.

Toward `no_uncut_geodesic_five`: the spheres of radius two and four around any
vertex together hold at most `σ` vertices, and when the low vertex `z` sits at
distance five from `v`, its whole neighbourhood lies in the radius-four sphere
of `v`, so `deg z + |S₂(v)| ≤ σ`. -/

namespace Wow189EvenSpheres
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The spheres of radius two and four around `v` hold at most `σ` vertices. -/
theorem sphere_two_four_card_le
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (v : V) :
    (Finset.univ.filter fun w => G.dist v w = 2).card +
      (Finset.univ.filter fun w => G.dist v w = 4).card ≤ G.secondSmallestDegree := by
  have h1 := _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.even_pos_card G v
  have h2 := _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs v
  have disj : Disjoint (Finset.univ.filter fun w => G.dist v w = 2)
      (Finset.univ.filter fun w => G.dist v w = 4) := by
    rw [Finset.disjoint_filter]
    intro w _ e
    omega
  have sub : (Finset.univ.filter fun w => G.dist v w = 2) ∪
      (Finset.univ.filter fun w => G.dist v w = 4) ⊆
      Finset.univ.filter fun w => Even (G.dist v w) ∧ w ≠ v := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rcases hw with e | e
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rintro rfl
      simp at e
    · refine ⟨⟨2, by omega⟩, ?_⟩
      rintro rfl
      simp at e
  have := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj] at this
  omega

/-- If every neighbour of `z` lies at distance four from `v`, then
`deg z + |S₂(v)| ≤ σ`. -/
theorem degree_add_sphere_two_le
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z v : V} (hz : ∀ y, G.Adj z y → G.dist y v = 4) :
    G.degree z + (Finset.univ.filter fun w => G.dist v w = 2).card ≤
      G.secondSmallestDegree := by
  have key := sphere_two_four_card_le hs v
  have sub : G.neighborFinset z ⊆ Finset.univ.filter fun w => G.dist v w = 4 := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [dist_comm]
    exact hz y ((G.mem_neighborFinset z y).mp hy)
  have := Finset.card_le_card sub
  rw [G.card_neighborFinset_eq_degree] at this
  omega

/-- A sub-σ vertex `z` at distance five from `v` satisfies
`deg z + |S₂(v)| ≤ σ`. -/
theorem low_far_degree_add_sphere_two_le (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z v : V} (hz : G.degree z < G.secondSmallestDegree) (hzv : G.dist z v = 5) :
    G.degree z + (Finset.univ.filter fun w => G.dist v w = 2).card ≤
      G.secondSmallestDegree :=
  degree_add_sphere_two_le hs fun _ hy =>
    _root_.Wow189Traceability.Geodesic.M025.Wow189FiveFar.low_far_neighbor h hs hz hzv hy

end Wow189EvenSpheres
