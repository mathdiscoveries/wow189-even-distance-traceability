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

namespace Wow189Traceability.Case27

/-! Counting even distances along a shortest path. -/


/- Diameter split for the traceability conjecture. -/



/-! Bridges and complementary distance parities. -/


/-! Equality in the cardinal bound for a side of a cut. -/


namespace Wow189Antipodes
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def ball (v : V) : Finset V := insert v (G.neighborFinset v)

private theorem card_ball (v : V) : (ball G v).card = G.degree v + 1 := by
  simp [ball, Finset.card_insert_of_notMem]


private theorem ball_disjoint_of_far (h : G.Connected) {v w : V} (far : 2 < G.dist v w) :
    Disjoint (ball G v) (ball G w) := by
  have near (a b : V) (hb : b ∈ ball G a) : G.dist a b ≤ 1 := by
    rcases Finset.mem_insert.mp hb with rfl | he
    · simp
    · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp he)).le
  apply Finset.disjoint_left.mpr
  intro t ht hu
  have h1 := near v t ht
  have h2 := near w t hu
  have := h.dist_triangle (u := v) (v := t) (w := w)
  rw [dist_comm (u := w)] at h2
  omega

/-- At boundary order two distant vertices of degree at least σ have
complementary closed neighborhoods. -/
private theorem ball_compl_of_far (h : G.Connected) {v w : V} {k : ℕ}
    (order : Fintype.card V = 2*k+2) (hv : k ≤ G.degree v)
    (hw : k ≤ G.degree w) (far : 2 < G.dist v w) :
    ball G w = (ball G v)ᶜ := by
  classical
  have dis := ball_disjoint_of_far G h far
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    exact Finset.mem_compl.mpr (fun ht => Finset.disjoint_left.mp dis ht hz)
  · rw [Finset.card_compl, card_ball, card_ball, order]
    omega

/-- The parity bound supplies a distant vertex for every vertex of
degree at most σ when the order is at least 2σ+2. -/
private theorem exists_far_of_small_degree [Nontrivial V]
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (order : 2 * G.secondSmallestDegree + 2 ≤ Fintype.card V)
    {v : V} (hv : G.degree v ≤ G.secondSmallestDegree) :
    ∃ w, 2 < G.dist v w := by
  classical
  by_contra! close
  have sub : (G.neighborFinset v)ᶜ ⊆ Finset.univ.filter (fun w => Even (G.dist v w)) := by
    intro w hw
    have ha : ¬ G.Adj v w := fun e => (Finset.mem_compl.mp hw) ((G.mem_neighborFinset v w).mpr e)
    have hn : G.dist v w ≠ 1 := fun e => ha (dist_eq_one_iff_adj.mp e)
    have := close w
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Nat.even_iff]; omega⟩
  have sz := Finset.card_le_card sub
  have ub := _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs v
  change (Finset.univ.filter (fun w => Even (G.dist v w))).card ≤ _ at ub
  rw [Finset.card_compl, G.card_neighborFinset_eq_degree] at sz
  omega

/-- At order 2σ+2 the parity bound forces a complementary closed
neighborhood for every vertex of a regular connected graph. -/
theorem regular_boundary_partners [Nontrivial V] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (order : Fintype.card V = 2 * G.secondSmallestDegree + 2)
    (reg : ∀ v, G.degree v = G.secondSmallestDegree) (v : V) :
    ∃ w, ball G w = (ball G v)ᶜ := by
  obtain ⟨w, far⟩ := exists_far_of_small_degree G hs order.ge (reg v).le
  exact ⟨w, ball_compl_of_far G h order (reg v).ge (reg w).ge far⟩

end Wow189Antipodes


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

end Wow189Traceability.Case27
