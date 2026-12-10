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

@[expose] public section

namespace Wow189Traceability.Geodesic.M022

/-! Parity counts for the middle of a five-edge geodesic. -/
namespace Wow189Five
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def ball (G : SimpleGraph V) [DecidableRel G.Adj] (a : V) := insert a (G.neighborFinset a)
def nearMark (G : SimpleGraph V) [DecidableRel G.Adj] (a t : V) : ℕ :=
  if t ∈ ball G a then 1 else 0
noncomputable def evenMark (G : SimpleGraph V) (a t : V) : ℕ :=
  if Even (G.dist a t) then 1 else 0

theorem sum_near (a : V) : ∑ t, nearMark G a t = G.degree a + 1 := by
  have eq : ∑ t, nearMark G a t = (ball G a).card := by simp [nearMark]
  simp [eq,ball,Finset.card_insert_of_notMem]
omit [DecidableEq V] [DecidableRel G.Adj] in
theorem sum_even (a : V) : ∑ t, evenMark G a t = G.distEven a := by
  simp [evenMark,distEven,Finset.sum_boole]

theorem near_bounds (h : G.Connected) {s u t : V} (ht : t ∈ ball G u) :
    G.dist s t ≤ G.dist s u + 1 ∧ G.dist s u ≤ G.dist s t + 1 := by
  have near : G.dist u t ≤ 1 := by
    rcases Finset.mem_insert.mp ht with rfl | edge
    · simp
    · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp edge)).le
  have p := h.dist_triangle (u := s) (v := t) (w := u)
  rw [dist_comm (u := t)] at p
  have q := h.dist_triangle (u := s) (v := u) (w := t)
  omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem lipschitz (h : G.Connected) {a b : V} (ab : G.dist a b = 1) (t : V) :
    G.dist a t ≤ G.dist b t + 1 ∧ G.dist b t ≤ G.dist a t + 1 := by
  have ba : G.dist b a = 1 := (dist_comm).trans ab
  have p := h.dist_triangle (u := a) (v := b) (w := t)
  have q := h.dist_triangle (u := b) (v := a) (w := t)
  omega

set_option maxHeartbeats 1500000 in
/-- Three high-degree centers with profiles (1,3), (3,1), (5,3) relative to
the ends of a two-edge geodesic exhaust three parity budgets with strict excess. -/
theorem forbidden_profiles (h : G.Connected) (hs : ∀ t, G.distEven t ≤ 1 + G.secondSmallestDegree)
    (a b c u r f : V) (ab : G.dist a b = 1) (bc : G.dist b c = 1)
    (au : G.dist a u = 1) (cu : G.dist c u = 3)
    (ar : G.dist a r = 3) (cr : G.dist c r = 1)
    (af : G.dist a f = 5) (cf : G.dist c f = 3)
    (highU : G.secondSmallestDegree ≤ G.degree u)
    (highR : G.secondSmallestDegree ≤ G.degree r)
    (highF : G.secondSmallestDegree ≤ G.degree f) : False := by
  classical
  let bonus (t : V) : ℕ := if t = b then 1 else 0
  have point (t : V) :
      nearMark G u t + nearMark G r t + nearMark G f t + bonus t ≤
        evenMark G a t + evenMark G b t + evenMark G c t := by
    have hu := fun (ht : t ∈ ball G u) => And.intro
      (near_bounds (s := a) h ht) (near_bounds (s := c) h ht)
    have hr := fun (ht : t ∈ ball G r) => And.intro
      (near_bounds (s := a) h ht) (near_bounds (s := c) h ht)
    have hf := fun (ht : t ∈ ball G f) => And.intro
      (near_bounds (s := a) h ht) (near_bounds (s := c) h ht)
    rw [au,cu] at hu
    rw [ar,cr] at hr
    rw [af,cf] at hf
    have inc := lipschitz h ab t
    have inc' := lipschitz h bc t
    by_cases tb : t = b
    · subst t
      have cb : G.dist c b = 1 := dist_comm.trans bc
      have nu : b ∉ ball G u := fun hb => by have := (hu hb).2; omega
      have nr : b ∉ ball G r := fun hb => by have := (hr hb).1; omega
      have nf : b ∉ ball G f := fun hb => by have := (hf hb).1; omega
      simp [nearMark,bonus,evenMark,nu,nr,nf,ab,cb]
    · simp only [bonus,if_neg tb,Nat.add_zero,nearMark,evenMark,Nat.even_iff]
      by_cases uin : t ∈ ball G u <;> by_cases rin : t ∈ ball G r <;> by_cases fin : t ∈ ball G f <;>
        (try have hU := hu uin) <;> (try have hR := hr rin) <;> (try have hF := hf fin) <;>
        simp only [uin,rin,fin,if_true,if_false] <;> split_ifs <;> omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun t _ => point t)
  have plus : ∑ t, bonus t = 1 := by simp [bonus]
  simp only [Finset.sum_add_distrib,sum_near,sum_even,plus] at total
  have := hs a
  have := hs b
  have := hs c
  omega

end Wow189Five

namespace Wow189Five
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No five-edge geodesic can have both endpoints and both middle vertices
at or above the second-smallest degree. -/
theorem five_geodesic (h : G.Connected) (hs : ∀ t, G.distEven t ≤ 1 + G.secondSmallestDegree)
    (x : Fin 6 → V) (hd : ∀ i j, G.dist (x i) (x j) = Nat.dist i.val j.val)
    (h0 : G.secondSmallestDegree ≤ G.degree (x 0))
    (h2 : G.secondSmallestDegree ≤ G.degree (x 2))
    (h3 : G.secondSmallestDegree ≤ G.degree (x 3))
    (h5 : G.secondSmallestDegree ≤ G.degree (x 5)) : False := by
  classical
  obtain ⟨z,_,min⟩ := Finset.exists_min_image Finset.univ (fun t : V => G.degree t) Finset.univ_nonempty
  have high (t : V) (tz : t ≠ z) : G.secondSmallestDegree ≤ G.degree t :=
    (_root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree G tz).trans_eq
      (max_eq_left (min t (Finset.mem_univ _)))
  have side (a b c r f t : V) (ab : G.dist a b = 1) (bc : G.dist b c = 1)
      (ca : G.dist c a = 2) (ar : G.dist a r = 3) (cr : G.dist c r = 1)
      (af : G.dist a f = 5) (cf : G.dist c f = 3)
      (hr : G.secondSmallestDegree ≤ G.degree r) (hf : G.secondSmallestDegree ≤ G.degree f)
      (tz : t ≠ z) (ht : t ∈ ball G a) : G.dist c t ≤ 2 := by
    by_contra! far
    have le := (near_bounds (s := c) h ht).1
    have three : G.dist c t = 3 := by omega
    rcases Finset.mem_insert.mp ht with rfl | edge
    · omega
    · exact forbidden_profiles h hs a b c t r f ab bc
        (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp edge)) three ar cr af cf (high t tz) hr hf
  let mark (u t : V) : ℕ := if t = u then 1 else 0
  have d23 : G.dist (x 2) (x 3) = 1 := hd 2 3
  have d20 : G.dist (x 2) (x 0) = 2 := hd 2 0
  have d30 : G.dist (x 3) (x 0) = 3 := hd 3 0
  have d25 : G.dist (x 2) (x 5) = 3 := hd 2 5
  have d35 : G.dist (x 3) (x 5) = 2 := hd 3 5
  have point (t : V) : nearMark G (x 0) t + nearMark G (x 5) t +
      mark (x 2) t + mark (x 3) t ≤ evenMark G (x 2) t + evenMark G (x 3) t + mark z t := by
    have separate (h0 : t ∈ ball G (x 0)) (h5 : t ∈ ball G (x 5)) : False := by
      have e := near_bounds (s := x 0) h h0
      have f := near_bounds (s := x 0) h h5
      have df : G.dist (x 0) (x 5) = 5 := hd 0 5
      simp only [dist_self] at e
      omega
    have off {i j : Fin 6} (lt : 1 < G.dist (x i) (x j)) : x i ∉ ball G (x j) := by
      intro hj
      have := (near_bounds (s := x i) h hj).2
      simp at this
      omega
    have neq : x 2 ≠ x 3 := by rintro eq; rw [eq,dist_self] at d23; omega
    by_cases c : t = x 2
    · subst t
      simp [nearMark,mark,evenMark,neq,off (i := 2) (j := 0) (by omega),off (i := 2) (j := 5) (by omega)] <;> omega
    by_cases d : t = x 3
    · subst t
      simp [nearMark,mark,evenMark,c,off (i := 3) (j := 0) (by omega),off (i := 3) (j := 5) (by omega)] <;> omega
    simp only [mark,if_neg c,if_neg d,Nat.add_zero,nearMark,evenMark,Nat.even_iff]
    have inc := lipschitz h d23 t
    by_cases u : t ∈ ball G (x 0)
    · have f := separate u
      simp only [if_pos u,if_neg f,Nat.add_zero]
      by_cases tz : t = z
      · simp [tz]
      · have near := side (x 0) (x 1) (x 2) (x 3) (x 5) t (hd 0 1) (hd 1 2) d20
            (hd 0 3) d23 (hd 0 5) d25 h3 h5 tz u
        have ge := (near_bounds (s := x 3) h u).2
        split_ifs <;> omega
    · by_cases f : t ∈ ball G (x 5)
      · simp only [if_neg u,if_pos f,Nat.zero_add]
        by_cases tz : t = z
        · simp [tz]
        · have near := side (x 5) (x 4) (x 3) (x 2) (x 0) t (hd 5 4) (hd 4 3) d35
              (hd 5 2) (hd 3 2) (hd 5 0) d30 h2 h0 tz f
          have ge := (near_bounds (s := x 2) h f).2
          split_ifs <;> omega
      · simp [u,f]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun t _ => point t)
  have one (u : V) : ∑ t, mark u t = 1 := by simp [mark]
  simp only [Finset.sum_add_distrib,sum_near,sum_even,one] at total
  have := hs (x 2)
  have := hs (x 3)
  omega

end Wow189Five

namespace Wow189Five
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Along a shortest walk, distance equals the difference of the indices. -/
theorem shortest_coords (h : G.Connected) {a b : V} (p : G.Walk a b)
    (hp : p.length = G.dist a b) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = Nat.dist i j := by
  have forward (i j : ℕ) (ij : i ≤ j) (hj : j ≤ p.length) :
      G.dist (p.getVert i) (p.getVert j) = j - i := by
    have p1 := G.dist_le (p.take i)
    have p2 := G.dist_le (p.drop j)
    have p3 := G.dist_le ((p.drop i).take (j-i))
    simp only [Walk.take_length,Walk.drop_length,Walk.drop_getVert,Nat.add_sub_of_le ij] at p1 p2 p3
    have p4 := h.dist_triangle (u := a) (v := p.getVert i) (w := b)
    have p5 := h.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := b)
    omega
  by_cases ij : i ≤ j
  · rw [forward i j ij hj]
    simp [Nat.dist]; omega
  · rw [dist_comm,forward j i (by omega) hi]
    simp [Nat.dist]; omega

/-- A graph satisfying the parity bound has diameter at most four whenever
its minimum degree is attained at least twice (equivalently, every degree is at least σ). -/
theorem diameter_four_of_no_exception (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (deg : ∀ t, G.secondSmallestDegree ≤ G.degree t) (a b : V) : G.dist a b ≤ 4 := by
  by_contra! far
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist a b
  let x (i : Fin 6) := p.getVert i.val
  apply five_geodesic h (_root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs)
    x _ (deg _) (deg _) (deg _) (deg _)
  intro i j
  exact shortest_coords h p hp (by have := i.isLt; omega) (by have := j.isLt; omega)

/-- On every six-edge geodesic the midpoint is the unique possible sub-σ vertex
and has degree strictly below σ. -/
theorem six_geodesic_midpoint_low (h : G.Connected)
    (hs : ∀ t, G.distEven t ≤ 1 + G.secondSmallestDegree)
    (x : Fin 7 → V) (hd : ∀ i j, G.dist (x i) (x j) = Nat.dist i.val j.val) :
    G.degree (x 3) < G.secondSmallestDegree := by
  by_contra! mid
  let A : Finset (Fin 7) := {0,2,5}
  let B : Finset (Fin 7) := {1,4,6}
  have l : ∃ i ∈ A, G.degree (x i) < G.secondSmallestDegree := by
    by_contra! good
    exact five_geodesic h hs (fun i => x i.castSucc) (fun i j => hd _ _)
      (good 0 (by decide)) (good 2 (by decide)) mid (good 5 (by decide))
  have r : ∃ i ∈ B, G.degree (x i) < G.secondSmallestDegree := by
    by_contra! good
    exact five_geodesic h hs (fun i => x i.succ) (fun i j => by simpa [Nat.dist] using hd i.succ j.succ)
      (good 1 (by decide)) mid (good 4 (by decide)) (good 6 (by decide))
  obtain ⟨i,hi,li⟩ := l
  obtain ⟨j,hj,lj⟩ := r
  have dis : Disjoint A B := by decide
  have ne : x i ≠ x j := by
    intro eq
    have d := hd i j
    rw [eq,dist_self] at d
    have same : i = j := Fin.ext (by simp [Nat.dist] at d; omega)
    exact Finset.disjoint_left.mp dis hi (same ▸ hj)
  have := _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree G ne
  omega

#print axioms diameter_four_of_no_exception
end Wow189Five
