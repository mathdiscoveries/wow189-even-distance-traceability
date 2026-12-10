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

@[expose] public section

namespace Wow189Traceability.Geodesic.M012

/-! Ambient distances on a dense cut side and the induced minimum degree. -/

namespace Wow189CutEquality
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M006.Wow189Cut (Attached branch_entry high_branch_size)
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {A B : Finset V}

/-- A side of order at most twice its minimum ambient degree has ambient diameter at most two. -/
theorem high_side_close (h : G.Connected) (hb : Attached (G := G) v B)
    (order : B.card ≤ 2 * G.secondSmallestDegree)
    (high : ∀ x ∈ B, G.secondSmallestDegree ≤ G.degree x) {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) : G.dist x y ≤ 2 := by
  classical
  by_contra! far
  have ne : x ≠ y := by rintro rfl; simp at far
  have nonadj : ¬ G.Adj x y := fun e => by rw [dist_eq_one_iff_adj.mpr e] at far; omega
  let N := G.neighborFinset x ∪ G.neighborFinset y
  have dis : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
    apply Finset.disjoint_left.mpr
    intro t tx ty
    have d := h.dist_triangle (u := x) (v := t) (w := y)
    rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp tx),
        dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp ty).symm] at d
    omega
  have bound {w t : V} (win : w ∈ B) (e : t ∈ G.neighborFinset w) : t ∈ insert v B := by
    rcases hb.2.2 w win t ((G.mem_neighborFinset _ _).mp e) with ht|rfl
    · exact Finset.mem_insert_of_mem ht
    · exact Finset.mem_insert_self _ _
  have sub : insert x (insert y N) ⊆ insert v B := by
    apply Finset.insert_subset (Finset.mem_insert_of_mem hx)
    apply Finset.insert_subset (Finset.mem_insert_of_mem hy)
    intro t ht
    exact (Finset.mem_union.mp ht).elim (bound hx) (bound hy)
  have xn : x ∉ N := by simp [N,G.adj_comm y x,nonadj]
  have yn : y ∉ N := by simp [N,nonadj]
  have sz : N.card = G.degree x + G.degree y := by simp [N,Finset.card_union_of_disjoint dis]
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simp [ne,xn]), Finset.card_insert_of_notMem yn,
    sz,Finset.card_insert_of_notMem hb.1] at count
  have := high x hx
  have := high y hy
  omega

/-- If the opposite side has a vertex below the second-smallest degree, the
maximal side satisfies the internal Dirac bound even when that opposite side is a leaf. -/
theorem tight_side_degree_of_low_opposite (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (ha : Attached (G := G) v A) (hb : Attached (G := G) v B) (dis : Disjoint A B)
    (low : ∃ a ∈ A, G.degree a < G.secondSmallestDegree)
    (size : B.card = 2 * G.secondSmallestDegree) (z : (B : Set V)) :
    G.secondSmallestDegree ≤ (G.induce (B : Set V)).degree z := by
  classical
  obtain ⟨a,alow,low⟩ := low
  have high (w : V) (win : w ∈ B) : G.secondSmallestDegree ≤ G.degree w := by
    have ne : a ≠ w := fun eq => Finset.disjoint_left.mp dis (eq ▸ alow) win
    have := _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree G ne
    omega
  have inside := congrArg Finset.card (G.map_neighborFinset_induce (s := (B : Set V)) z)
  have eq : (G.neighborFinset z.val ∩ B).card = (G.induce (B : Set V)).degree z := by
    convert (show _ from inside.symm) using 1 <;> simp <;> congr 1 <;> exact Subsingleton.elim _ _
  by_cases vz : G.Adj v z.val
  · obtain ⟨u,hu,vu⟩ := branch_entry h ha
    let E := Finset.univ.filter (fun y => Even (G.dist z.val y))
    have ub : E.card ≤ 1 + G.secondSmallestDegree :=
      _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs z.val
    have no : ¬ G.Adj z.val u := by
      intro e
      rcases hb.2.2 _ z.property u e with h | rfl
      · exact Finset.disjoint_left.mp dis hu h
      · exact ha.1 hu
    have sub : insert u (B \ G.neighborFinset z.val) ⊆ E := by
      intro w hw
      have facts : G.dist z.val w ≤ 2 ∧ ¬ G.Adj z.val w := by
        rcases Finset.mem_insert.mp hw with e|hw
        · subst w
          have d := h.dist_triangle (u := z.val) (v := v) (w := u)
          exact ⟨by simpa [dist_eq_one_iff_adj.mpr vz.symm,dist_eq_one_iff_adj.mpr vu] using d,no⟩
        · obtain ⟨win,miss⟩ := Finset.mem_sdiff.mp hw
          exact ⟨high_side_close h hb size.le high z.property win,
            fun e => miss ((G.mem_neighborFinset _ _).mpr e)⟩
      have n1 : G.dist z.val w ≠ 1 := fun eq => facts.2 (dist_eq_one_iff_adj.mp eq)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rw [Nat.even_iff]
      omega
    have sz := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (fun hm => Finset.disjoint_left.mp dis hu (Finset.mem_sdiff.mp hm).1)] at sz
    have count := Finset.card_sdiff_add_card_inter B (G.neighborFinset z.val)
    rw [Finset.inter_comm,eq,size] at count
    omega
  · have sub : G.neighborFinset z.val ⊆ B := by
      intro y hy
      have e := (G.mem_neighborFinset _ _).mp hy
      exact (hb.2.2 _ z.property y e).resolve_right (fun eq => vz (eq ▸ e.symm))
    rw [Finset.inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree] at eq
    exact eq ▸ high z.val z.property
end Wow189CutEquality
