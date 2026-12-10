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
public import Wow189Traceability.Geodesic.M031
public import Wow189Traceability.Geodesic.M032

@[expose] public section

namespace Wow189Traceability.Geodesic.M033

/-! Structural sphere bounds around an eccentric sub-σ vertex at distance five. -/
namespace Wow189EccentricFive
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M023.Wow189Five (diameter_le_five)
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (far_pair_low_vertex low_unique)
open _root_.Wow189Traceability.Geodesic.M025.Wow189FiveFar (low_far_neighbor)
open _root_.Wow189Traceability.Geodesic.M028.Wow189EvenSpheres (sphere_two_four_card_le)
open _root_.Wow189Traceability.Geodesic.M029.Wow189FiveInterval (no_low_interior_five_strong)
open _root_.Wow189Traceability.Geodesic.M030.Wow189ThinLayer (two_le_internal_sphere eccentric_low_deficit)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every pair of vertices distinct from the unique sub-σ vertex lies at distance at most four. -/
theorem dist_le_four_of_ne_low (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z u w : V} (hz : G.degree z < G.secondSmallestDegree)
    (hu : u ≠ z) (hw : w ≠ z) : G.dist u w ≤ 4 := by
  have h5le := diameter_le_five h hs u w
  by_contra! hgt
  have h5 : G.dist u w = 5 := by omega
  obtain ⟨z', _, huniq, hgeo⟩ := far_pair_low_vertex h hs ⟨u, w, by omega⟩
  have hzz' : z = z' := huniq z hz
  subst hzz'
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u w
  have hplen : p.length = 5 := hp.trans h5
  have hhigh : ∀ y, y ≠ z → G.secondSmallestDegree ≤ G.degree y :=
    fun y hy => Nat.le_of_not_gt fun hlt => hy (huniq y hlt)
  rcases hgeo p hp hplen with e | e | e | e
  · rw [Walk.getVert_zero] at e
    exact hu e.symm
  · exact no_low_interior_five_strong G h hs p hp hplen 2 (Or.inl rfl)
      (by rw [← e]; exact hz) (fun y hy => hhigh y (by rw [e]; exact hy))
  · exact no_low_interior_five_strong G h hs p hp hplen 3 (Or.inr rfl)
      (by rw [← e]; exact hz) (fun y hy => hhigh y (by rw [e]; exact hy))
  · have hlast : p.getVert 5 = w := by rw [← hplen]; exact Walk.getVert_length p
    rw [hlast] at e
    exact hw e.symm

/-- For a sub-σ vertex `z` with a distance-five partner `v`, the fourth and fifth spheres
around `z` together contain at least `1 + σ` vertices. -/
theorem sphere_four_add_five_ge (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z v : V} (hz : G.degree z < G.secondSmallestDegree) (hzv : G.dist z v = 5) :
    1 + G.secondSmallestDegree ≤
      (Finset.univ.filter fun w => G.dist z w = 4).card +
      (Finset.univ.filter fun w => G.dist z w = 5).card := by
  have hne : v ≠ z := by
    rintro rfl
    simp at hzv
  have hvdeg : G.secondSmallestDegree ≤ G.degree v :=
    Nat.le_of_not_gt fun hlt => hne (low_unique hlt hz)
  have hdisj : Disjoint (Finset.univ.filter fun w => G.dist z w = 4)
      (Finset.univ.filter fun w => G.dist z w = 5) := by
    rw [Finset.disjoint_filter]
    intro w _ e
    omega
  have hsub : insert v (G.neighborFinset v) ⊆
      (Finset.univ.filter fun w => G.dist z w = 4) ∪
      (Finset.univ.filter fun w => G.dist z w = 5) := by
    intro w hw
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.mp hw with rfl | hnbr
    · exact Or.inr hzv
    · have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hnbr
      have htri := h.dist_triangle (u := z) (v := w) (w := v)
      rw [dist_eq_one_iff_adj.mpr hadj.symm] at htri
      have hle := diameter_le_five h hs z w
      omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree] at hcard
  omega

/-- Every neighbour `a` of the sub-σ vertex `z` sees the entire fifth sphere of `z`
inside its own fourth sphere, so `|S₂(a)| + |S₅(z)| ≤ σ`. -/
theorem sphere_two_add_far_layer_le (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z a : V} (hz : G.degree z < G.secondSmallestDegree) (hza : G.Adj z a) :
    (Finset.univ.filter fun w => G.dist a w = 2).card +
      (Finset.univ.filter fun w => G.dist z w = 5).card ≤ G.secondSmallestDegree := by
  have hsub : (Finset.univ.filter fun w => G.dist z w = 5) ⊆
      (Finset.univ.filter fun w => G.dist a w = 4) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact low_far_neighbor h hs hz hw hza
  have hcard := Finset.card_le_card hsub
  have hcap := sphere_two_four_card_le hs a
  omega

/-- For any neighbour `a` of `z`, `|S₄(z)| ≤ deg(z)` and `|S₂(a)| + 1 ≤ |S₄(z)|`. -/
theorem sphere_four_le_degree (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z a : V} (hz : G.degree z < G.secondSmallestDegree) (hza : G.Adj z a) :
    (Finset.univ.filter fun w => G.dist z w = 4).card ≤ G.degree z := by
  have ha_deg : G.secondSmallestDegree ≤ G.degree a :=
    Nat.le_of_not_gt fun hlt => hza.ne.symm (low_unique hlt hz)
  have hdisj : Disjoint (G.neighborFinset z) (Finset.univ.filter fun w => G.dist z w = 2) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have h1 : G.dist z w = 1 := dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset z w).mp hw1)
    have h2 : G.dist z w = 2 := (Finset.mem_filter.mp hw2).2
    omega
  have hsub : insert a (G.neighborFinset a) ⊆
      insert z (G.neighborFinset z ∪ (Finset.univ.filter fun w => G.dist z w = 2)) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_neighborFinset]
    rcases Finset.mem_insert.mp hw with rfl | hnbr
    · exact Or.inr (Or.inl hza)
    · have hadj : G.Adj a w := (G.mem_neighborFinset a w).mp hnbr
      have htri := h.dist_triangle (u := z) (v := a) (w := w)
      rw [dist_eq_one_iff_adj.mpr hza, dist_eq_one_iff_adj.mpr hadj] at htri
      by_cases hwz : w = z
      · exact Or.inl hwz
      · have hpos : 0 < G.dist z w :=
          Nat.pos_of_ne_zero fun h0 => hwz (h.dist_eq_zero_iff.mp h0).symm
        by_cases hd1 : G.dist z w = 1
        · exact Or.inr (Or.inl (dist_eq_one_iff_adj.mp hd1))
        · exact Or.inr (Or.inr (by omega))
  have hznot : z ∉ G.neighborFinset z ∪ (Finset.univ.filter fun w => G.dist z w = 2) := by
    simp [G.notMem_neighborFinset_self z]
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self a),
    G.card_neighborFinset_eq_degree,
    Finset.card_insert_of_notMem hznot,
    Finset.card_union_of_disjoint hdisj,
    G.card_neighborFinset_eq_degree] at hcard
  have hcap := sphere_two_four_card_le hs z
  omega

/-- Strict layer drop: for any neighbour `a` of an eccentric low vertex `z`,
`|S₂(a)| + 1 ≤ |S₄(z)|`. -/
theorem sphere_two_lt_sphere_four (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z v a : V} (hz : G.degree z < G.secondSmallestDegree)
    (hzv : G.dist z v = 5) (hza : G.Adj z a) :
    (Finset.univ.filter fun w => G.dist a w = 2).card + 1 ≤
      (Finset.univ.filter fun w => G.dist z w = 4).card := by
  have h1 := sphere_four_add_five_ge h hs hz hzv
  have h2 := sphere_two_add_far_layer_le h hs hz hza
  omega

/-- The first and fifth spheres around `z` together hold at least `σ + 1` vertices. -/
theorem degree_add_far_layer_ge (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z v : V} (hz : G.degree z < G.secondSmallestDegree) (hzv : G.dist z v = 5) :
    G.secondSmallestDegree + 1 ≤
      G.degree z + (Finset.univ.filter fun w => G.dist z w = 5).card := by
  obtain ⟨a, hza⟩ := h.preconnected.exists_adj_of_nontrivial z
  have h1 := sphere_four_add_five_ge h hs hz hzv
  have h2 := sphere_four_le_degree h hs hz hza
  omega

/-- In an uncut graph, an eccentric sub-σ vertex at distance five has degree at least three
and forces `σ ≥ 5`. -/
theorem three_le_degree_of_eccentric_five (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hc : ∀ v, Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 1)
    {z v : V} (hz : G.degree z < G.secondSmallestDegree) (hzv : G.dist z v = 5) :
    3 ≤ G.degree z ∧ 5 ≤ G.secondSmallestDegree := by
  obtain ⟨a, hza⟩ := h.preconnected.exists_adj_of_nontrivial z
  have hav : G.dist a v = 4 := low_far_neighbor h hs hz hzv hza
  have hS2a : 2 ≤ (Finset.univ.filter fun w => G.dist a w = 2).card :=
    two_le_internal_sphere h hc (a := a) (b := v) (k := 2) (by decide) (by omega)
  have hlt := sphere_two_lt_sphere_four h hs hz hzv hza
  have hle := sphere_four_le_degree h hs hz hza
  have hdef := eccentric_low_deficit h hs hc hz hzv
  omega

end Wow189EccentricFive
