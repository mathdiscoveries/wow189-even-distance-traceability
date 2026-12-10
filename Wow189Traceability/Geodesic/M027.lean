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

@[expose] public section

namespace Wow189Traceability.Geodesic.M027

/-! Far partners of the lone sub-σ vertex.

Toward `no_uncut_geodesic_five`: if the low vertex `z` is at distance five from
`v`, then `z` is the only vertex at distance five from `v`, and every neighbour
of `z` sits at distance exactly four from `v`. -/

namespace Wow189FiveFar
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five (shortest_coords)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A vertex of degree below `σ` at distance five from `v` is the unique
vertex at distance five from `v`. -/
theorem low_far_unique (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z v w : V} (hz : G.degree z < G.secondSmallestDegree)
    (hzv : G.dist z v = 5) (hwv : G.dist w v = 5) : w = z := by
  obtain ⟨z', hz', huniq, hgeo⟩ :=
    _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow.far_pair_low_vertex h hs
      ⟨z, v, by omega⟩
  have e : z = z' := huniq z hz
  subst e
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist w v
  have h5 : p.length = 5 := by omega
  have coord (i : ℕ) (hi : i ≤ 5) : G.dist (p.getVert i) v = Nat.dist i 5 := by
    have := shortest_coords h p hp (i := i) (j := 5) (by omega) (by omega)
    rw [← h5, Walk.getVert_length] at this
    rwa [h5] at this
  rcases hgeo p hp h5 with e | e | e | e
  · rw [e, Walk.getVert_zero]
  · have := coord 2 (by omega)
    rw [← e, hzv] at this
    simp [Nat.dist] at this
  · have := coord 3 (by omega)
    rw [← e, hzv] at this
    simp [Nat.dist] at this
  · have := coord 5 (by omega)
    rw [← e, hzv] at this
    simp [Nat.dist] at this

/-- Every neighbour of a low vertex at distance five from `v` is at distance
exactly four from `v`. -/
theorem low_far_neighbor (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z v y : V} (hz : G.degree z < G.secondSmallestDegree)
    (hzv : G.dist z v = 5) (hy : G.Adj z y) : G.dist y v = 4 := by
  have tri := h.dist_triangle (u := z) (v := y) (w := v)
  rw [dist_eq_one_iff_adj.mpr hy] at tri
  have le := _root_.Wow189Traceability.Geodesic.M023.Wow189Five.diameter_le_five h hs y v
  have ne : G.dist y v ≠ 5 := by
    intro e
    exact hy.ne (low_far_unique h hs hz hzv e).symm
  omega

end Wow189FiveFar
