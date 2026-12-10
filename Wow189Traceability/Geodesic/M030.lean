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

@[expose] public section

namespace Wow189Traceability.Geodesic.M030

/-! Separating distance layers and the degree deficit of a diametral endpoint. -/
namespace Wow189ThinLayer
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five (shortest_coords)
open _root_.Wow189Traceability.Geodesic.M028.Wow189EvenSpheres (low_far_degree_add_sphere_two_le)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every internal distance layer has at least two vertices when deleting
any one vertex leaves at most one connected component. -/
theorem two_le_internal_sphere (h : G.Connected)
    (hc : ∀ v, Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 1)
    {a b : V} {k : ℕ} (hk : 0 < k) (hkb : k < G.dist a b) :
    2 ≤ (Finset.univ.filter fun w => G.dist a w = k).card := by
  classical
  by_contra! small
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a b
  let c := p.getVert k
  have ac : G.dist a c = k := by
    have dst := shortest_coords h p hp (i := 0) (j := k) (by omega) (by omega)
    simpa [c, Nat.dist] using dst
  let S := Finset.univ.filter fun w => G.dist a w = k
  have unique (t : V) (eq : G.dist a t = k) : t = c := by
    by_contra ne
    have sub : ({t,c} : Finset V) ⊆ S := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huc
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩
      · rw [Finset.mem_singleton.mp huc]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ac⟩
    have le := Finset.card_le_card sub
    rw [Finset.card_pair ne] at le
    dsimp only [S] at le
    omega
  let H := G.induce {w : V | w ≠ c}
  have all : Subsingleton H.ConnectedComponent := Finite.card_le_one_iff_subsingleton.mp (hc c)
  have an : a ≠ c := fun e => by rw [← e,dist_self] at ac; omega
  have bn : b ≠ c := fun e => by rw [← e] at ac; omega
  have inside {x y : {w : V // w ≠ c}} (q : H.Walk x y) :
      G.dist a x.val < k → G.dist a y.val < k := by
    induction q with
    | nil => exact id
    | @cons u w _ edge _ ih =>
      intro near
      apply ih
      have step : G.Adj u.val w.val := edge
      have tri := h.dist_triangle (u := a) (v := u.val) (w := w.val)
      rw [dist_eq_one_iff_adj.mpr step] at tri
      have ne : G.dist a w.val ≠ k := fun eq => w.property (unique _ eq)
      omega
  let u : {w : V // w ≠ c} := ⟨a,an⟩
  let v : {w : V // w ≠ c} := ⟨b,bn⟩
  obtain ⟨q⟩ := ConnectedComponent.exact (all.elim (H.connectedComponentMk u) (H.connectedComponentMk v))
  have bad : G.dist a b < k := inside q (by simpa [u] using hk)
  omega

/-- In an uncut graph a low vertex with a distance-five partner has
degree at least two below sigma. -/
theorem eccentric_low_deficit (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hc : ∀ v, Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 1)
    {z v : V} (hz : G.degree z < G.secondSmallestDegree) (hv : G.dist z v = 5) :
    G.degree z + 2 ≤ G.secondSmallestDegree := by
  have far : G.dist v z = 5 := dist_comm.trans hv
  have wide := two_le_internal_sphere h hc (a := v) (b := z) (k := 2) (by decide) (by omega)
  have cap := low_far_degree_add_sphere_two_le h hs hz hv
  omega

end Wow189ThinLayer
