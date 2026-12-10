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

@[expose] public section

namespace Wow189Traceability.Geodesic.M023

/-! Excluding diameter six by overlapping geodesics. -/
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five


namespace Wow189Five
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The even-distance hypothesis excludes every geodesic of length six. -/
theorem diameter_le_five (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (a b : V) : G.dist a b ≤ 5 := by
  by_contra! far
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a b
  let x (i : Fin 7) := p.getVert i.val
  have hd (i j : Fin 7) : G.dist (x i) (x j) = Nat.dist i.val j.val :=
    shortest_coords h p hp (by have := i.isLt; omega) (by have := j.isLt; omega)
  have ub := _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs
  have low := six_geodesic_midpoint_low h ub x hd
  have high (i : Fin 7) (hi : i ≠ 3) : G.secondSmallestDegree ≤ G.degree (x i) := by
    have ne : x i ≠ x 3 := by
      intro eq
      have d := hd i 3
      rw [eq,dist_self] at d
      apply hi
      exact Fin.ext (by simp [Nat.dist] at d; omega)
    have := _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree G ne
    omega
  exact forbidden_profiles h ub (x 5) (x 4) (x 3) (x 6) (x 2) (x 0)
    (hd 5 4) (hd 4 3) (hd 5 6) (hd 3 6) (hd 5 2) (hd 3 2) (hd 5 0) (hd 3 0)
    (high 6 (by decide)) (high 2 (by decide)) (high 0 (by decide))

#print axioms diameter_le_five
end Wow189Five
