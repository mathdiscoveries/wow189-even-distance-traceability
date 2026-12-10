/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case08

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189.PendantCase
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M015.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M022.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Every connected graph satisfying the even-distance bound
and having a vertex of degree one has a Hamiltonian path. -/
private theorem conjecture189_of_leaf (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (z : α) (hz : G.degree z = 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have hbnd := distEven_le_of_max_le G hσ
  have hn := card_le_closed_degree_mul_even_bound G h z hbnd
  rw [hz] at hn
  have high {v : α} (hv : v ≠ z) : G.secondSmallestDegree ≤ G.degree v := by
    have he := secondSmallestDegree_le_max_degree G hv
    have hpos := h.preconnected.degree_pos_of_nontrivial v
    omega
  obtain ⟨a,b,p,hp,hm⟩ := exists_longest_path G
  refine ⟨a,b,p,?_⟩
  by_contra hnHam
  rcases _root_.Wow189Traceability.Core.M023.WrittenOnTheWallII.GraphConjecture189.longest_path_omission_alternatives G h hbnd p hp hm hnHam with ⟨v,hv,hs,_,_⟩ | ⟨hl,hmany⟩
  · have low := degree_lt_second_of_unique_omission G h hbnd p hp hm hv hs
    have he : v = z := by by_contra hne; exact (Nat.not_lt_of_ge (high hne)) low
    subst v
    have := two_le_degree_of_missed_vertex G h hbnd p hp hm hv
    omega
  · let D : Set α := {z}ᶜ
    let H := G.induce D
    have hD : Fintype.card D = Fintype.card α - 1 := by
      dsimp only [D]
      rw [Fintype.card_compl_set]
      simp
    let : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hH : H.Connected := h.induce_compl_singleton_of_degree_eq_one hz
    obtain ⟨x,y,q,hq,hqm⟩ := exists_longest_path H
    let emb := SimpleGraph.Embedding.induce (G := G) D
    have hlen := hm _ _ (q.map emb.toHom) (hq.map emb.injective)
    rw [Walk.length_map] at hlen
    by_cases hHam : q.IsHamiltonian
    · have := hHam.length_eq
      omega
    have hs := (longest_path_degree_sum_le H hH hq hqm hHam).1
    have hxy : x ≠ y := by
      intro e
      subst y
      have := longest_path_length_pos H hH hqm
      rw [(Walk.isPath_iff_nil.mp hq).eq_nil] at this
      simp at this
    obtain ⟨s,hsz,honly⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hz
    have hdeg (u : D) : G.degree u.val ≤ H.degree u + (if u.val = s then 1 else 0) := by
      have hmap := congrArg Finset.card (G.map_neighborFinset_induce (s := D) u)
      rw [Finset.card_map, H.card_neighborFinset_eq_degree] at hmap
      have hset : G.neighborFinset u.val ∩ D.toFinset = (G.neighborFinset u.val).erase z := by
        ext v
        simp [D,and_comm]
      rw [hset] at hmap
      by_cases hu : u.val = s
      · have := Finset.pred_card_le_card_erase (s := G.neighborFinset u.val) (a := z)
        rw [G.card_neighborFinset_eq_degree] at this
        simp only [hu,if_true]
        omega
      · have hnot : z ∉ G.neighborFinset u.val :=
          fun he => hu (honly _ ((G.mem_neighborFinset _ _).mp he).symm)
        simpa [hu,Finset.erase_eq_of_notMem hnot,G.card_neighborFinset_eq_degree] using hmap.ge
    have hx := high (v := x.val) x.property
    have hy := high (v := y.val) y.property
    have hdx := hdeg x
    have hdy := hdeg y
    have hne : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
    split_ifs at hdx hdy <;> grind

end WrittenOnTheWallII.GraphConjecture189.PendantCase


namespace WrittenOnTheWallII.GraphConjecture189.EdgeParityCase
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M023.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M027.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M029.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M031.WrittenOnTheWallII.GraphConjecture189

/-- A connected graph satisfying the even-distance bound has a Hamiltonian
path if an edge has at most one more odd-distance tie than even-distance tie.
A tie is a vertex equidistant from the endpoints. -/
private theorem conjecture189_of_edge_tie_bound {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {u v : α} (edge : G.Adj u v)
    (ties : (univ.filter fun w => G.dist u w = G.dist v w).card ≤
      2 * (univ.filter fun w => G.dist u w = G.dist v w ∧ Even (G.dist u w)).card + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have he := distEven_le_of_max_le G hσ
  have bound := card_add_twice_even_eq_le_of_adj G h he edge
  have size : Fintype.card α ≤ 2 * G.secondSmallestDegree + 3 := by omega
  by_cases leaf : ∃ z, G.degree z = 1
  · obtain ⟨z,hz⟩ := leaf
    exact PendantCase.conjecture189_of_leaf G h hσ z hz
  have deg (x : α) : 2 ≤ G.degree x := by
    have := h.preconnected.degree_pos_of_nontrivial x
    have hx : G.degree x ≠ 1 := fun e => leaf ⟨x,e⟩
    omega
  obtain ⟨a,b,p,hp,hm⟩ := exists_longest_path G
  refine ⟨a,b,p,?_⟩
  by_contra hn
  rcases longest_path_omission_alternatives G h he p hp hm hn with
    ⟨z,hz,hall,_,_⟩ | ⟨_,many⟩
  · have gap := unique_omission_degree_gap G h he p hp hm hz hall
    have hz' : z ∉ p.support.toFinset := by simpa using hz
    have card := card_le_univ (insert z p.support.toFinset)
    rw [card_insert_of_notMem hz',List.toFinset_card_of_nodup hp.support_nodup,
      Walk.length_support] at card
    have := deg z
    omega
  · have := twice_second_le_length_of_nonleaf_ends G h p hp hm hn (deg a) (deg b)
    omega

end WrittenOnTheWallII.GraphConjecture189.EdgeParityCase


namespace WrittenOnTheWallII.GraphConjecture189.OddEdgeCase

open SimpleGraph Finset

variable {α : Type*} {G : SimpleGraph α}

private theorem inward_neighbor (h : G.Connected) {u t : α} {k : ℕ}
    (dist : G.dist u t = k + 1) : ∃ x, G.Adj u x ∧ G.dist x t = k := by
  obtain ⟨q,hq⟩ := (h u t).exists_walk_length_eq_dist
  cases q with
  | nil => simp at dist
  | @cons _ x _ ux q =>
    have lo := h.dist_triangle (u := u) (v := x) (w := t)
    rw [dist,G.dist_eq_one_iff_adj.mpr ux] at lo
    have hi := G.dist_le q
    rw [Walk.length_cons,dist] at hq
    exact ⟨x,ux,by omega⟩

private theorem even_path_in_ball (h : G.Connected) (t : α) (k : ℕ)
    {u v : α} (du : G.dist u t = k) (dv : G.dist v t = k) :
    ∃ q : G.Walk u v, q.IsPath ∧ Even q.length ∧ q.length ≤ 2*k ∧
      ∀ w ∈ q.support, G.dist w t ≤ k := by
  induction k generalizing u v with
  | zero =>
    have eq := (h.dist_eq_zero_iff.mp du).trans (h.dist_eq_zero_iff.mp dv).symm
    subst v
    exact ⟨.nil,by simp,by simp,by simp,by simpa using du.le⟩
  | succ k ih =>
    by_cases eq : u = v
    · subst v
      exact ⟨.nil,by simp,by simp,by simp,by simpa using du.le⟩
    obtain ⟨x,ux,dx⟩ := inward_neighbor h du
    obtain ⟨y,vy,dy⟩ := inward_neighbor h dv
    obtain ⟨q,path,⟨j,hj⟩,len,ball⟩ := ih dx dy
    have far {w} (dw : G.dist w t = k+1) : w ∉ q.support :=
      fun hw => by have := ball w hw; omega
    let r := Walk.cons ux (q.concat vy.symm)
    have rpath : r.IsPath := by
      apply Walk.IsPath.cons (path.concat (far dv) vy.symm)
      simp [Walk.support_concat,far du,eq]
    refine ⟨r,rpath,⟨j+1,?_⟩,?_,?_⟩
    · simp [r,Walk.length_cons,Walk.length_concat,hj]
      omega
    · simp only [r,Walk.length_cons,Walk.length_concat]
      omega
    · intro w hw
      simp only [r,Walk.support_cons,Walk.support_concat,List.mem_cons,List.mem_append,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | hw | rfl
      · omega
      · exact (ball w hw).trans (Nat.le_succ k)
      · omega

/-- If an edge of a connected graph belongs to no odd cycle, the
even-distance bound implies the existence of a Hamiltonian path. -/
theorem conjecture189_of_edge_on_no_odd_cycle
    [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {u v : α} (edge : G.Adj u v)
    (cycles : ∀ c : G.Walk u u, c.IsCycle → c.getVert 1 = v → Even c.length) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  apply EdgeParityCase.conjecture189_of_edge_tie_bound G h hσ edge
  have never (t : α) (tie : G.dist u t = G.dist v t) : False := by
    obtain ⟨q,path,⟨k,hk⟩,_,_⟩ := even_path_in_ball h t (G.dist u t) tie.symm rfl
    have noedge : s(u,v) ∉ q.edges := by
      intro he
      have := path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
      omega
    have cyc := Path.cons_isCycle ⟨q,path⟩ edge noedge
    obtain ⟨m,hm⟩ := cycles (Walk.cons edge q) cyc (by simp)
    rw [Walk.length_cons,hk] at hm
    omega
  have empty : (univ.filter fun t => G.dist u t = G.dist v t) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun t ht => never t (mem_filter.mp ht).2
  simp [empty]

end WrittenOnTheWallII.GraphConjecture189.OddEdgeCase

end Wow189Traceability.Case08
