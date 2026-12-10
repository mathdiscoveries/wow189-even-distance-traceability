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

@[expose] public section

namespace Wow189Traceability.Geodesic.M024

/-! Where the lone sub-σ vertex must sit on a five-edge geodesic.

Toward `no_uncut_geodesic_five`: under the even-distance bound, at most one
vertex has degree below `σ`, and every geodesic of length five passes through
it at position 0, 2, 3 or 5. -/

namespace Wow189FiveLow
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five (five_geodesic shortest_coords)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two distinct vertices cannot both have degree below the second-smallest degree. -/
theorem low_unique {x y : V} (hx : G.degree x < G.secondSmallestDegree)
    (hy : G.degree y < G.secondSmallestDegree) : x = y := by
  by_contra ne
  have := _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree
    G ne
  rcases le_max_iff.mp this with e | e <;> omega

/-- On every five-edge geodesic, some vertex at position 0, 2, 3 or 5 has degree below `σ`. -/
theorem five_geodesic_low (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {a b : V} (p : G.Walk a b) (hp : p.length = G.dist a b) (h5 : p.length = 5) :
    G.degree (p.getVert 0) < G.secondSmallestDegree ∨
      G.degree (p.getVert 2) < G.secondSmallestDegree ∨
      G.degree (p.getVert 3) < G.secondSmallestDegree ∨
      G.degree (p.getVert 5) < G.secondSmallestDegree := by
  by_contra! hi
  obtain ⟨h0, h2, h3, h5'⟩ := hi
  let x (i : Fin 6) := p.getVert i.val
  exact five_geodesic h (_root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs) x
    (fun i j => shortest_coords h p hp (by have := i.isLt; omega) (by have := j.isLt; omega))
    h0 h2 h3 h5'

/-- If the diameter exceeds four, there is a unique vertex `z` of degree below `σ`,
and every five-edge geodesic visits `z` at position 0, 2, 3 or 5. -/
theorem far_pair_low_vertex (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hfive : ∃ u v, 4 < G.dist u v) :
    ∃ z, G.degree z < G.secondSmallestDegree ∧
      (∀ y, G.degree y < G.secondSmallestDegree → y = z) ∧
      ∀ {a b : V} (p : G.Walk a b), p.length = G.dist a b → p.length = 5 →
        z = p.getVert 0 ∨ z = p.getVert 2 ∨ z = p.getVert 3 ∨ z = p.getVert 5 := by
  obtain ⟨u, v, uv⟩ := hfive
  have le5 := _root_.Wow189Traceability.Geodesic.M023.Wow189Five.diameter_le_five h hs u v
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
  have h5 : p.length = 5 := by omega
  have pick (i : ℕ) (hi : G.degree (p.getVert i) < G.secondSmallestDegree) :
      ∃ z, G.degree z < G.secondSmallestDegree := ⟨_, hi⟩
  obtain ⟨z, hz⟩ : ∃ z, G.degree z < G.secondSmallestDegree := by
    rcases five_geodesic_low h hs p hp h5 with e | e | e | e
    · exact pick _ e
    · exact pick _ e
    · exact pick _ e
    · exact pick _ e
  refine ⟨z, hz, fun y hy => low_unique hy hz, ?_⟩
  intro a b q hq hq5
  rcases five_geodesic_low h hs q hq hq5 with e | e | e | e
  · exact Or.inl (low_unique hz e)
  · exact Or.inr (Or.inl (low_unique hz e))
  · exact Or.inr (Or.inr (Or.inl (low_unique hz e)))
  · exact Or.inr (Or.inr (Or.inr (low_unique hz e)))

end Wow189FiveLow
