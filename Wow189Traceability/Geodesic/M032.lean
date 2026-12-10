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

@[expose] public section

namespace Wow189Traceability.Geodesic.M032

/-! Metric intervals of diametral pairs under the even-distance bound. -/

namespace Wow189FiveInterval
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five (shortest_coords)
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (far_pair_low_vertex)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every distance-five pair has one of four ordered distance profiles
relative to the unique vertex of degree below sigma. -/
theorem low_profile_of_five (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z a b : V} (hz : G.degree z < G.secondSmallestDegree) (hab : G.dist a b = 5) :
    (G.dist a z, G.dist z b) ∈ ([(0,5), (2,3), (3,2), (5,0)] : List (ℕ × ℕ)) := by
  obtain ⟨w, _, uniq, geo⟩ := far_pair_low_vertex h hs ⟨a,b,by omega⟩
  have zw := uniq z hz
  subst w
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a b
  have plen : p.length = 5 := hp.trans hab
  have ends (i : ℕ) (hi : i ≤ 5) :
      (G.dist a (p.getVert i), G.dist (p.getVert i) b) = (i, 5-i) := by
    have l := shortest_coords h p hp (i := 0) (j := i) (by omega) (by omega)
    have r := shortest_coords h p hp (i := i) (j := p.length) (by omega) le_rfl
    rw [Walk.getVert_length] at r
    simp only [Walk.getVert_zero, plen, Nat.dist] at l r
    exact Prod.ext (by omega) (by omega)
  rcases geo p hp plen with e | e | e | e <;> rw [e, ends _ (by decide)] <;> decide

/-- In the interior-low case, the metric interval has just one vertex
at the level of the low vertex. This covers either middle level. -/
theorem singleton_middle_layer (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z a b t : V} (hz : G.degree z < G.secondSmallestDegree) (hab : G.dist a b = 5)
    (hat : G.dist a t = G.dist a z) (htb : G.dist a t + G.dist t b = 5) : t = z := by
  obtain ⟨w, _, uniq, geo⟩ := far_pair_low_vertex h hs ⟨a,b,by omega⟩
  have zw := uniq z hz
  subst w
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a t
  obtain ⟨q,hq⟩ := h.exists_walk_length_eq_dist t b
  let r := p.append q
  have hr : r.length = 5 := by simp [r, hp, hq, htb]
  have hshort := hr.trans hab.symm
  have eq_at (i : ℕ) (hi : i ≤ 5) (he : z = r.getVert i) : t = z := by
    have coords := shortest_coords h r hshort (i := 0) (j := i) (by omega) (by omega)
    simp only [Walk.getVert_zero, ← he, Nat.dist] at coords
    have ii : i = p.length := by omega
    simpa [r, ii, Walk.getVert_append] using he.symm
  rcases geo r hshort hr with e | e | e | e <;> exact eq_at _ (by decide) e

end Wow189FiveInterval

namespace Wow189FiveInterval
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five (shortest_coords)
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (far_pair_low_vertex)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On the entire metric interval of a distance-five pair, distance
from the low vertex is determined by distance from the first endpoint. -/
theorem interval_coordinate (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {z a b t : V} (hz : G.degree z < G.secondSmallestDegree) (hab : G.dist a b = 5)
    (ht : G.dist a t + G.dist t b = 5) :
    G.dist z t = Nat.dist (G.dist a z) (G.dist a t) := by
  obtain ⟨w, _, uniq, geo⟩ := far_pair_low_vertex h hs ⟨a,b,by omega⟩
  have zw := uniq z hz
  subst w
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a t
  obtain ⟨q,hq⟩ := h.exists_walk_length_eq_dist t b
  let r := p.append q
  have hr : r.length = 5 := by simp [r, hp, hq, ht]
  have hshort := hr.trans hab.symm
  have ht' : r.getVert p.length = t := by simp [r, Walk.getVert_append]
  have at_pos (i : ℕ) (hi : i ≤ 5) (he : z = r.getVert i) :
      G.dist z t = Nat.dist (G.dist a z) (G.dist a t) := by
    have coords := shortest_coords h r hshort (i := 0) (j := i) (by omega) (by omega)
    simp only [Walk.getVert_zero, ← he, Nat.dist] at coords
    have ii : G.dist a z = i := by omega
    have cc := shortest_coords h r hshort (i := i) (j := p.length) (by omega) (by omega)
    rwa [← he, ht', ← ii, hp] at cc
  rcases geo r hshort hr with e | e | e | e <;> exact at_pos _ (by decide) e

end Wow189FiveInterval

namespace Wow189FiveInterval
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five
open _root_.Wow189Traceability.Geodesic.M023.Wow189Five (diameter_le_five)
open _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds (distEven_le)

private def N (d : ℕ) : ℕ := if d ≤ 1 then 1 else 0
private def E (d : ℕ) : ℕ := if d % 2 = 0 then 1 else 0

private theorem two_counts (a z r b : ℕ) (ab : 5 ≤ a+b)
    (az : a = 5 → z = 3) (bz : b = 5 → z = 2) (al : a ≤ 5) (bl : b ≤ 5)
    (zr : z ≤ r+1 ∧ r ≤ z+1) (rb : r ≤ b+2 ∧ b ≤ r+2)
    (mid : a+b = 5 → z = Nat.dist 2 a) (exc : ¬ (r = 3 ∧ b = 1)) :
    N a + N b ≤ E z + E r := by
  simp only [Nat.dist] at mid
  simp only [N,E]
  split_ifs <;> omega

private theorem three_counts (a l z r b y : ℕ) (ab : 5 ≤ a+b)
    (ll : a ≤ l+1 ∧ l ≤ a+1) (lz : l ≤ z+1 ∧ z ≤ l+1)
    (zr : z ≤ r+1 ∧ r ≤ z+1) (rb : r ≤ b+2 ∧ b ≤ r+2)
    (mid : a+b = 5 → z = Nat.dist 2 a)
    (near : y ≤ 1 → 2 ≤ r ∧ r ≤ 4 ∧ b ≤ 2) :
    N a + N r + N y ≤ E l + E z + E b := by
  simp only [Nat.dist] at mid
  simp only [N,E]
  split_ifs <;> omega

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Nontrivial V] in
private theorem n_sum (h : G.Connected) (v : V) :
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
  simp [N,nearMark,eq]

omit [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
private theorem e_sum (v : V) : ∑ t, E (G.dist v t) = G.distEven v := by
  simpa only [E, evenMark, Nat.even_iff] using (sum_even (G := G) v)

/-- The middle vertex two steps from the chosen endpoint of a five-edge
geodesic cannot be the unique vertex below the second-smallest degree. -/
theorem exclude_low_at_two (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (x : Fin 6 → V) (hd : ∀ i j, G.dist (x i) (x j) = Nat.dist i.val j.val)
    (hz : G.degree (x 2) < G.secondSmallestDegree)
    (high : ∀ t, t ≠ x 2 → G.secondSmallestDegree ≤ G.degree t) : False := by
  classical
  let d (i : Fin 6) (t : V) := G.dist (x i) t
  have enddist : G.dist (x 0) (x 5) = 5 := hd 0 5
  have az : G.dist (x 0) (x 2) = 2 := hd 0 2
  have bz : G.dist (x 5) (x 2) = 3 := hd 5 2
  have ab (t : V) : 5 ≤ d 0 t + d 5 t := by
    simpa only [d, enddist, dist_comm (u := t) (v := x 5)] using
      (h.dist_triangle (u := x 0) (v := t) (w := x 5))
  have mid (t : V) (eq : d 0 t + d 5 t = 5) : d 2 t = Nat.dist 2 (d 0 t) := by
    have e : G.dist (x 0) t + G.dist t (x 5) = 5 := by
      rw [dist_comm (u := t) (v := x 5)]
      exact eq
    simpa only [az, d] using interval_coordinate h hs hz enddist e
  have lip (i j : Fin 6) (t : V) :
      d i t ≤ d j t + Nat.dist i.val j.val ∧ d j t ≤ d i t + Nat.dist i.val j.val := by
    have l := h.dist_triangle (u := x i) (v := x j) (w := t)
    have r := h.dist_triangle (u := x j) (v := x i) (w := t)
    rw [dist_comm (u := x j) (v := x i)] at r
    rw [hd] at l r
    dsimp only [d]
    omega
  have highx (i : Fin 6) (ne : i ≠ 2) : G.secondSmallestDegree ≤ G.degree (x i) := by
    apply high
    intro e
    have hdist := hd i 2
    rw [e, dist_self] at hdist
    exact ne (Fin.ext (Nat.eq_of_dist_eq_zero hdist.symm))
  have bound := distEven_le G hs
  have noBad (y : V) (yr : d 3 y = 3) (yb : d 5 y = 1) : False := by
    have yh : G.secondSmallestDegree ≤ G.degree y := by
      apply high
      rintro rfl
      have : d 3 (x 2) = 1 := hd 3 2
      omega
    have point (t : V) : N (d 0 t) + N (d 3 t) + N (G.dist y t) ≤
        E (d 1 t) + E (d 2 t) + E (d 5 t) := by
      apply three_counts _ _ _ _ _ _ (ab t) (lip 0 1 t) (lip 1 2 t) (lip 2 3 t) (lip 3 5 t) (mid t)
      intro near
      have l := h.dist_triangle (u := x 3) (v := y) (w := t)
      have r := h.dist_triangle (u := x 3) (v := t) (w := y)
      have b := h.dist_triangle (u := x 5) (v := y) (w := t)
      rw [dist_comm (u := t) (v := y)] at r
      dsimp only [d] at *
      omega
    have total := Finset.sum_lt_sum (s := Finset.univ) (fun t _ => point t)
      (show ∃ t ∈ Finset.univ, _ from ⟨x 1, Finset.mem_univ _, by
        have dy : 1 < G.dist y (x 1) := by
          have ineq := h.dist_triangle (u := x 5) (v := y) (w := x 1)
          have dst : G.dist (x 5) (x 1) = 4 := hd 5 1
          change G.dist (x 5) y = 1 at yb
          omega
        simp [d, hd, N, E, Nat.not_le.mpr dy, Nat.dist]⟩)
    simp only [d, Finset.sum_add_distrib, n_sum h, e_sum] at total
    have := highx 0 (by decide)
    have := highx 3 (by decide)
    have := bound (x 1)
    have := bound (x 2)
    have := bound (x 5)
    omega
  have point (t : V) : N (d 0 t) + N (d 5 t) ≤ E (d 2 t) + E (d 3 t) := by
    apply two_counts _ _ _ _ (ab t) _ _ (diameter_le_five h hs _ _) (diameter_le_five h hs _ _)
      (lip 2 3 t) (lip 3 5 t) (mid t) (fun ⟨r,b⟩ => noBad t r b)
    · intro e
      have prof := low_profile_of_five h hs hz e
      simpa [az, d] using prof
    · intro e
      have prof := low_profile_of_five h hs hz e
      simpa [bz, d] using prof
  have total := Finset.sum_lt_sum (s := Finset.univ) (fun t _ => point t)
    (show ∃ t ∈ Finset.univ, _ from ⟨x 2, Finset.mem_univ _, by simp [d, hd, N, E, Nat.dist]⟩)
  simp only [d, Finset.sum_add_distrib, n_sum h, e_sum] at total
  have := highx 0 (by decide)
  have := highx 5 (by decide)
  have := bound (x 2)
  have := bound (x 3)
  omega

end Wow189FiveInterval


namespace Wow189FiveInterval
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M022.Wow189Five (shortest_coords)

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Neither interior position on a distance-five geodesic can carry
the unique degree below sigma. -/
theorem no_low_interior_five_strong (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.length = G.dist a b) (h5 : p.length = 5)
    (i : ℕ) (hi : i = 2 ∨ i = 3) (hlow : G.degree (p.getVert i) < G.secondSmallestDegree)
    (hhigh : ∀ y, y ≠ p.getVert i → G.secondSmallestDegree ≤ G.degree y) : False := by
  rcases hi with rfl | rfl
  · let x (j : Fin 6) := p.getVert j.val
    exact exclude_low_at_two h hs x (fun j k => shortest_coords h p hp
      (by have := j.isLt; omega) (by have := k.isLt; omega)) hlow hhigh
  · let x (j : Fin 6) := p.getVert (5 - j.val)
    apply exclude_low_at_two h hs x _ hlow hhigh
    intro j k
    have eq := shortest_coords h p hp (i := 5-j.val) (j := 5-k.val) (by omega) (by omega)
    have jl := j.isLt
    have kl := k.isLt
    simp only [x, eq, Nat.dist]
    omega

theorem no_low_interior_five (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (_hn : 2 * G.secondSmallestDegree + 2 < Fintype.card α)
    (_hnb : ¬ G.Colorable 2) (_hsig : G.secondSmallestDegree ≠ 1)
    (_hc : ∀ v, Nat.card (G.induce {w : α | w ≠ v}).ConnectedComponent ≤ 1)
    {a b : α} (p : G.Walk a b) (hp : p.length = G.dist a b) (h5 : p.length = 5)
    (i : ℕ) (hi : i = 2 ∨ i = 3) (hlow : G.degree (p.getVert i) < G.secondSmallestDegree)
    (hhigh : ∀ y, y ≠ p.getVert i → G.secondSmallestDegree ≤ G.degree y) : False :=
  no_low_interior_five_strong G h hσ p hp h5 i hi hlow hhigh

end Wow189FiveInterval
