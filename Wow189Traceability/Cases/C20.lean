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

namespace Wow189Traceability.Case20

/-! Counting even distances along a shortest path. -/


/- Diameter split for the traceability conjecture. -/



/-! Bridges and complementary distance parities. -/


/-! Equality in the cardinal bound for a side of a cut. -/


namespace Wow189HighDistance
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (five_geodesic_low low_unique)
open _root_.Wow189Traceability.Geodesic.M029.Wow189FiveInterval (no_low_interior_five_strong)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- In a connected graph satisfying the even-distance bound,
any two vertices of degree at least the second-smallest degree have distance at most four. -/
theorem high_pair_distance_le_four (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {a b : V} (ha : G.secondSmallestDegree ≤ G.degree a)
    (hb : G.secondSmallestDegree ≤ G.degree b) : G.dist a b ≤ 4 := by
  by_contra! far
  have bound := _root_.Wow189Traceability.Geodesic.M023.Wow189Five.diameter_le_five h hs a b
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a b
  have h5 : p.length = 5 := by omega
  have ex (i : ℕ) (hi : i = 2 ∨ i = 3) (lo : G.degree (p.getVert i) < G.secondSmallestDegree) : False := by
    apply no_low_interior_five_strong G h hs p hp h5 i hi lo
    intro y ne
    by_contra! low
    exact ne (low_unique low lo)
  rcases five_geodesic_low h hs p hp h5 with e | e | e | e
  · rw [Walk.getVert_zero] at e
    omega
  · exact ex 2 (Or.inl rfl) e
  · exact ex 3 (Or.inr rfl) e
  · rw [← h5, Walk.getVert_length] at e
    omega

end Wow189HighDistance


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

end Wow189Traceability.Case20
