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

namespace Wow189Traceability.Case23

/-! Counting even distances along a shortest path. -/


/- Diameter split for the traceability conjecture. -/



/-! Bridges and complementary distance parities. -/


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

namespace Wow189FarWitness
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (low_unique)
open _root_.Wow189Traceability.Geodesic.M023.Wow189Five (diameter_le_five)
open _root_.Wow189Traceability.Geodesic.M033.Wow189EccentricFive (dist_le_four_of_ne_low)

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def N (d : ℕ) := if d ≤ 1 then 1 else 0
private def E (d : ℕ) := if d % 2 = 0 then 1 else 0
private def Z (d : ℕ) := if d = 0 then 1 else 0

/-- The weighted local inequality for a vertex's distances to seven fixed vertices. -/
private theorem profile :
    ∀ a b : Fin 6, a.val ≤ b.val + 1 → (b.val ≤ 4 ∨ a.val = 0) →
    ∀ c : Fin 6, b.val ≤ c.val + 1 → c.val ≤ a.val + 2 →
    ∀ d : Fin 6, d.val ≤ c.val + 1 →
    ∀ e : Fin 6, d.val ≤ e.val + 1 → e.val ≤ d.val + 1 →
    ∀ f : Fin 6, 5 ≤ a.val + f.val → f.val ≤ e.val+1 → e.val ≤ f.val+1 →
    ∀ g : Fin 6, 5 ≤ a.val + g.val → f.val ≤ g.val+1 → 3 ≤ d.val+g.val →
    N b + 2*N c + N d + N f + 3*N g +
      (3*Z a + 2*Z b + 2*Z d + 2*Z e + Z f) ≤
      2*E a + 2*E b + 2*E d + 2*E e + E f := by decide

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Nontrivial V] in
private theorem nsum (h : G.Connected) (v : V) :
    ∑ t, N (G.dist v t) = G.degree v + 1 := by
  rw [← sum_near (G := G) v]
  apply Finset.sum_congr rfl
  intro t _
  have eq : G.dist v t ≤ 1 ↔ t ∈ _root_.Wow189Traceability.Geodesic.M022.Wow189Five.ball G v := by
    simp only [_root_.Wow189Traceability.Geodesic.M022.Wow189Five.ball, Finset.mem_insert, mem_neighborFinset]
    constructor
    · intro ht
      rcases Nat.eq_zero_or_pos (G.dist v t) with e | e
      · exact Or.inl (h.dist_eq_zero_iff.mp e).symm
      · exact Or.inr (dist_eq_one_iff_adj.mp (by omega))
    · rintro (rfl | edge)
      · simp
      · exact (dist_eq_one_iff_adj.mpr edge).le
  simp [N, nearMark, eq]

omit [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
private theorem esum (v : V) : ∑ t, E (G.dist v t) = G.distEven v := by
  simpa only [E, evenMark, Nat.even_iff] using (sum_even (G := G) v)

omit [Nontrivial V] [DecidableRel G.Adj] in
private theorem zsum (h : G.Connected) (v : V) : ∑ t, Z (G.dist v t) = 1 := by
  simp [Z, h.dist_eq_zero_iff]

/-- A second far vertex adjacent to the end of a five-edge geodesic and at
distance three from its third vertex forces second-smallest degree at least nine. -/
private theorem nine_le_of_far_witness (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (x : Fin 6 → V) (hd : ∀ i j, G.dist (x i) (x j) = Nat.dist i.val j.val)
    (hz : G.degree (x 0) < G.secondSmallestDegree) (y : V)
    (h0 : G.dist (x 0) y = 5) (h3 : G.dist (x 3) y = 3) (h5 : G.Adj (x 5) y) :
    9 ≤ G.secondSmallestDegree := by
  let D (v t : V) : Fin 6 := ⟨G.dist v t, by have := diameter_le_five h hs v t; omega⟩
  have triangle (u v t : V) : G.dist u t ≤ G.dist u v + G.dist v t := h.dist_triangle
  have lower (u v t : V) : G.dist u v ≤ G.dist u t + G.dist v t := by
    simpa only [dist_comm (u := t) (v := v)] using triangle u t v
  have high {t : V} (ht : t ≠ x 0) : G.secondSmallestDegree ≤ G.degree t :=
    Nat.le_of_not_gt fun lo => ht (low_unique lo hz)
  have nz (i : Fin 6) (hi : i ≠ 0) : x i ≠ x 0 := by
    intro eq
    have d := hd i 0
    rw [eq, dist_self] at d
    apply hi
    apply Fin.ext
    simpa [Nat.dist] using d.symm
  have point (t : V) := by
    apply profile (D (x 0) t) (D (x 1) t) ?_ ?_ (D (x 2) t) ?_ ?_
      (D (x 3) t) ?_ (D (x 4) t) ?_ ?_ (D (x 5) t) ?_ ?_ ?_ (D y t) ?_ ?_ ?_
    all_goals dsimp only [D]
    · have := triangle (x 0) (x 1) t; simpa [hd, Nat.dist, Nat.add_comm] using this
    · by_cases eq : t = x 0
      · exact Or.inr (by simp [eq])
      · exact Or.inl (dist_le_four_of_ne_low h hs hz (nz 1 (by decide)) eq)
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 1) (x 2) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 2) (x 0) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 3) (x 2) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 3) (x 4) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 4) (x 3) t
    · simpa [hd, Nat.dist] using lower (x 0) (x 5) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 5) (x 4) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 4) (x 5) t
    · simpa [h0] using lower (x 0) y t
    · simpa [dist_eq_one_iff_adj.mpr h5, Nat.add_comm] using triangle (x 5) y t
    · simpa [h3] using lower (x 3) y t
  have total := Finset.sum_le_sum (s := Finset.univ) (fun t _ => point t)
  simp only [D, Finset.sum_add_distrib, ← Finset.mul_sum, nsum h, zsum h, esum] at total
  have cap := _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs
  have e0 := cap (x 0)
  have e1 := cap (x 1)
  have e3 := cap (x 3)
  have e4 := cap (x 4)
  have e5 := cap (x 5)
  have n1 := high (nz 1 (by decide))
  have n2 := high (nz 2 (by decide))
  have n3 := high (nz 3 (by decide))
  have n5 := high (nz 5 (by decide))
  have ny := high (t := y) (by rintro rfl; simp at h0)
  omega



private def exceptional (a b d f : ℕ) : ℕ :=
  if d = 3 ∧ ((a = 1 ∧ b = 1) ∨ (a = 5 ∧ f = 1)) then 1 else 0

private theorem witnessProfile :
    ∀ a b d f : Fin 6, a.val ≤ b.val+1 → 5 ≤ a.val+f.val →
    b.val ≤ d.val+2 → d.val ≤ b.val+2 → d.val ≤ f.val+2 → f.val ≤ d.val+2 →
    N b + N f + Z d ≤ E a + E d + exceptional a b d f := by decide

omit [Nontrivial V] in
/-- The combined degree surplus of the first and last geodesic vertices gives
a lower bound on the number of exceptional witnesses at the third vertex. -/
private theorem witness_count (h : G.Connected)
    (x : Fin 6 → V) (hd : ∀ i j, G.dist (x i) (x j) = Nat.dist i.val j.val)
    (cap : ∀ s t, G.dist s t ≤ 5) :
    G.degree (x 1) + G.degree (x 5) + 3 ≤ G.distEven (x 0) + G.distEven (x 3) +
      (Finset.univ.filter fun y => G.dist (x 3) y = 3 ∧
        ((G.Adj (x 0) y ∧ G.Adj (x 1) y) ∨ (G.dist (x 0) y = 5 ∧ G.Adj (x 5) y))).card := by
  let D (i : Fin 6) (t : V) : Fin 6 := ⟨G.dist (x i) t, by have := cap (x i) t; omega⟩
  have tri (i j : Fin 6) (t : V) : G.dist (x i) t ≤ G.dist (x j) t + Nat.dist i.val j.val := by
    simpa [hd, Nat.add_comm] using h.dist_triangle (u := x i) (v := x j) (w := t)
  have pt (t : V) := by
    apply witnessProfile (D 0 t) (D 1 t) (D 3 t) (D 5 t) (tri 0 1 t) ?_
      (tri 1 3 t) (tri 3 1 t) (tri 3 5 t) (tri 5 3 t)
    change 5 ≤ G.dist (x 0) t + G.dist (x 5) t
    simpa [hd, Nat.dist, dist_comm (u := t) (v := x 5)] using
      h.dist_triangle (u := x 0) (v := t) (w := x 5)
  have total := Finset.sum_le_sum (s := Finset.univ) (fun t _ => pt t)
  simp only [D, Finset.sum_add_distrib, nsum h, zsum h, esum] at total
  simp [exceptional, dist_eq_one_iff_adj] at total
  omega


end Wow189FarWitness


/- Degree bounds from the distance profiles of witnesses to a five-edge geodesic. -/

namespace Wow189NearWitness
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (low_unique)
open _root_.Wow189Traceability.Geodesic.M023.Wow189Five (diameter_le_five)
open _root_.Wow189Traceability.Geodesic.M033.Wow189EccentricFive (dist_le_four_of_ne_low)

set_option synthInstance.maxSize 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def N (d : ℕ) := if d ≤ 1 then 1 else 0
private def E (d : ℕ) := if d % 2 = 0 then 1 else 0
private def Z (d : ℕ) := if d = 0 then 1 else 0

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Nontrivial V] in
private theorem nsum (h : G.Connected) (v : V) :
    ∑ t, N (G.dist v t) = G.degree v + 1 := by
  rw [← sum_near (G := G) v]
  apply Finset.sum_congr rfl
  intro t _
  have eq : G.dist v t ≤ 1 ↔ t ∈ _root_.Wow189Traceability.Geodesic.M022.Wow189Five.ball G v := by
    simp only [_root_.Wow189Traceability.Geodesic.M022.Wow189Five.ball, Finset.mem_insert, mem_neighborFinset]
    constructor
    · intro ht
      rcases Nat.eq_zero_or_pos (G.dist v t) with e | e
      · exact Or.inl (h.dist_eq_zero_iff.mp e).symm
      · exact Or.inr (dist_eq_one_iff_adj.mp (by omega))
    · rintro (rfl | edge)
      · simp
      · exact (dist_eq_one_iff_adj.mpr edge).le
  simp [N, nearMark, eq]

omit [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
private theorem esum (v : V) : ∑ t, E (G.dist v t) = G.distEven v := by
  simpa only [E, evenMark, Nat.even_iff] using (sum_even (G := G) v)

omit [Nontrivial V] [DecidableRel G.Adj] in
private theorem zsum (h : G.Connected) (v : V) : ∑ t, Z (G.dist v t) = 1 := by
  simp [Z, h.dist_eq_zero_iff]

private def atLayer (i d : ℕ) := if d = i then 1 else 0
private def farContact (a f : ℕ) := if a = 5 ∧ f = 1 then 1 else 0

private theorem profile :
    ∀ a b : Fin 6, a.val ≤ b.val+1 →
    ∀ c : Fin 6, b.val ≤ c.val+1 → c.val ≤ b.val+1 →
    ∀ d : Fin 6, d.val ≤ c.val+1 → c.val ≤ d.val+1 →
    ∀ f : Fin 6, 5 ≤ a.val+f.val → d.val ≤ f.val+2 →
    (a.val = 5 → f.val = 1 → d.val ≠ 3) →
    ∀ g : Fin 6, a.val ≤ g.val+1 → b.val ≤ g.val+1 → 3 ≤ d.val+g.val →
    N d + 3*N g + 2*farContact a f + (Z b + 2*Z c + Z d + 2*Z f) ≤
    E b + E c + E d + 2*atLayer 1 a + 2*atLayer 2 a + 2*Z a := by decide

/-- If a geodesic has a near witness and lacks a far witness, then twice the
low endpoint degree exceeds the second-smallest degree by at least five. -/
private theorem near_witness_degree_budget (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (x : Fin 6 → V) (hd : ∀ i j, G.dist (x i) (x j) = Nat.dist i.val j.val)
    (hz : G.degree (x 0) < G.secondSmallestDegree) (y : V)
    (h0 : G.Adj (x 0) y) (h1 : G.Adj (x 1) y) (h3 : G.dist (x 3) y = 3)
    (noFar : ∀ t, G.dist (x 0) t = 5 → G.Adj (x 5) t → G.dist (x 3) t ≠ 3) :
    G.secondSmallestDegree + 5 ≤ 2 * G.degree (x 0) := by
  let D (v t : V) : Fin 6 := ⟨G.dist v t, by have := diameter_le_five h hs v t; omega⟩
  have triangle (u v t : V) : G.dist u t ≤ G.dist u v + G.dist v t := h.dist_triangle
  have lower (u v t : V) : G.dist u v ≤ G.dist u t + G.dist v t := by
    simpa only [dist_comm (u := t) (v := v)] using triangle u t v
  have high {t : V} (ht : t ≠ x 0) : G.secondSmallestDegree ≤ G.degree t :=
    Nat.le_of_not_gt fun lo => ht (low_unique lo hz)
  have nz (i : Fin 6) (hi : i ≠ 0) : x i ≠ x 0 := by
    intro eq
    have d := hd i 0
    rw [eq, dist_self] at d
    apply hi
    apply Fin.ext
    simpa [Nat.dist] using d.symm
  have point (t : V) := by
    apply profile (D (x 0) t) (D (x 1) t) ?_ (D (x 2) t) ?_ ?_
      (D (x 3) t) ?_ ?_ (D (x 5) t) ?_ ?_ ?_ (D y t) ?_ ?_ ?_
    all_goals dsimp only [D]
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 0) (x 1) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 1) (x 2) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 2) (x 1) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 3) (x 2) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 2) (x 3) t
    · simpa [hd, Nat.dist] using lower (x 0) (x 5) t
    · simpa [hd, Nat.dist, Nat.add_comm] using triangle (x 3) (x 5) t
    · exact fun ht hf => noFar t ht (dist_eq_one_iff_adj.mp hf)
    · simpa [dist_eq_one_iff_adj.mpr h0, Nat.add_comm] using triangle (x 0) y t
    · simpa [dist_eq_one_iff_adj.mpr h1, Nat.add_comm] using triangle (x 1) y t
    · simpa [h3] using lower (x 3) y t
  have total := Finset.sum_le_sum (s := Finset.univ) (fun t _ => point t)
  have one : ∑ t, atLayer 1 (G.dist (x 0) t) = G.degree (x 0) := by
    rw [← G.card_neighborFinset_eq_degree]
    calc
      _ = (Finset.univ.filter fun t => G.dist (x 0) t = 1).card := by simp [atLayer]
      _ = _ := congrArg Finset.card (by ext t; simp [dist_eq_one_iff_adj])
  have two : ∑ t, atLayer 2 (G.dist (x 0) t) =
      (Finset.univ.filter fun t => G.dist (x 0) t = 2).card := by simp [atLayer]
  have contact : ∑ t, farContact (G.dist (x 0) t) (G.dist (x 5) t) =
      ((G.neighborFinset (x 5)).filter fun t => G.dist (x 0) t = 5).card := by
    calc
      _ = (Finset.univ.filter fun t => G.dist (x 0) t = 5 ∧ G.dist (x 5) t = 1).card := by
        simp [farContact]
      _ = _ := congrArg Finset.card (by ext t; simp [dist_eq_one_iff_adj, and_comm])
  have far := _root_.Wow189Traceability.Geodesic.M031.Wow189FarLayer.far_layer_internal_degree h hs hz
    (show G.dist (x 0) (x 5) = 5 from hd 0 5)
  simp only [D, Finset.sum_add_distrib, ← Finset.mul_sum, nsum h, zsum h, esum,
    one, two, contact] at total
  have cap := _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs
  have e1 := cap (x 1)
  have e2 := cap (x 2)
  have e3 := cap (x 3)
  have n3 := high (nz 3 (by decide))
  have ny := high h0.ne.symm
  omega

end Wow189NearWitness

namespace Wow189FarWitness
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (low_unique)
open _root_.Wow189Traceability.Geodesic.M023.Wow189Five (diameter_le_five)
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a five-edge geodesic starting at the low vertex, either twice its degree
exceeds the second-smallest degree by at least five or the second-smallest degree is at least nine. -/
private theorem degree_budget_alternative_of_five (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z v : V} (hz : G.degree z < G.secondSmallestDegree) (hv : G.dist z v = 5) :
    G.secondSmallestDegree + 5 ≤ 2 * G.degree z ∨ 9 ≤ G.secondSmallestDegree := by
  classical
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist z v
  have plen := hp.trans hv
  let x (i : Fin 6) := p.getVert i.val
  have hd (i j : Fin 6) : G.dist (x i) (x j) = Nat.dist i.val j.val :=
    shortest_coords h p hp (by have := i.isLt; omega) (by have := j.isLt; omega)
  have hx : x 0 = z := Walk.getVert_zero p
  have low : G.degree (x 0) < G.secondSmallestDegree := hx.symm ▸ hz
  have high (i : Fin 6) (hi : i ≠ 0) : G.secondSmallestDegree ≤ G.degree (x i) := by
    by_contra! lo
    have d := hd i 0
    rw [low_unique lo low, dist_self] at d
    exact hi (Fin.ext (by simp [Nat.dist] at d; omega))
  by_cases far : ∃ t, G.dist (x 0) t = 5 ∧ G.Adj (x 5) t ∧ G.dist (x 3) t = 3
  · obtain ⟨y, h0, h5, h3⟩ := far
    exact Or.inr (nine_le_of_far_witness h hs x hd low y h0 h3 h5)
  have noFar (t : V) (h0 : G.dist (x 0) t = 5) (h5 : G.Adj (x 5) t) : G.dist (x 3) t ≠ 3 :=
    fun h3 => far ⟨t, h0, h5, h3⟩
  have count := witness_count h x hd (diameter_le_five h hs)
  have high1 := high 1 (by decide)
  have high5 := high 5 (by decide)
  have cap := _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs
  have e0 := cap (x 0)
  have e3 := cap (x 3)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun y =>
    G.dist (x 3) y = 3 ∧ ((G.Adj (x 0) y ∧ G.Adj (x 1) y) ∨
      (G.dist (x 0) y = 5 ∧ G.Adj (x 5) y))).card by omega)
  obtain ⟨h3,⟨h0,h1⟩ | ⟨h0,h5⟩⟩ := (Finset.mem_filter.mp hy).2
  · exact Or.inl (hx ▸ Wow189NearWitness.near_witness_degree_budget h hs x hd low y h0 h1 h3 noFar)
  · exact (noFar y h0 h5 h3).elim

/-- A finite connected graph satisfying the even-distance bound
with no cut vertex and second-smallest degree at most eight has diameter at most four. -/
theorem distance_le_four_of_second_degree_le_eight (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hc : ∀ v, Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 1)
    (small : G.secondSmallestDegree ≤ 8) (a b : V) : G.dist a b ≤ 4 := by
  by_contra! far
  have ab : G.dist a b = 5 := by have := diameter_le_five h hs a b; omega
  have exclude {z v : V} (hz : G.degree z < G.secondSmallestDegree) (hv : G.dist z v = 5) : False := by
    have := degree_budget_alternative_of_five h hs hz hv
    have := _root_.Wow189Traceability.Geodesic.M030.Wow189ThinLayer.eccentric_low_deficit h hs hc hz hv
    omega
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a b
  have len := hp.trans ab
  have mid (i : ℕ) (hi : i = 2 ∨ i = 3) (lo : G.degree (p.getVert i) < G.secondSmallestDegree) : False := by
    apply _root_.Wow189Traceability.Geodesic.M029.Wow189FiveInterval.no_low_interior_five_strong G h hs p hp len i hi lo
    intro y ne
    exact Nat.le_of_not_gt fun low => ne (low_unique low lo)
  rcases _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow.five_geodesic_low h hs p hp len with lo | lo | lo | lo
  · rw [Walk.getVert_zero] at lo
    exact exclude lo ab
  · exact mid 2 (Or.inl rfl) lo
  · exact mid 3 (Or.inr rfl) lo
  · rw [← len, Walk.getVert_length] at lo
    exact exclude lo (dist_comm.trans ab)


end Wow189FarWitness


/-! Endpoint restrictions for a tight second sphere. -/


/-! High vertices at distance at least three. -/

end Wow189Traceability.Case23
