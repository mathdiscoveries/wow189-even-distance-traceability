/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case07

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


namespace WrittenOnTheWallII.GraphConjecture189.DetourOrderCase
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M029.WrittenOnTheWallII.GraphConjecture189

/-- A connected graph satisfying the even-distance bound has a
Hamiltonian path if its order is at most 2σ + 1 + min(δ, ⌈σ/2⌉), where δ and σ
are the smallest and second-smallest degrees. -/
theorem conjecture189_of_order_and_second_degree
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (order : Fintype.card α ≤ 2 * G.secondSmallestDegree + 1 +
      min G.minDegree ((G.secondSmallestDegree + 1) / 2)) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_cases leaf : ∃ v, G.degree v = 1
  · obtain ⟨v,hv⟩ := leaf
    exact PendantCase.conjecture189_of_leaf G h hσ v hv
  have high (v : α) : 2 ≤ G.degree v := by
    have positive := h.preconnected.degree_pos_of_nontrivial v
    have ne : G.degree v ≠ 1 := fun e => leaf ⟨v,e⟩
    omega
  obtain ⟨_,_,_,v,_,dv⟩ := exists_min_vertex_and_secondSmallestDegree G
  have hs : 2 ≤ G.secondSmallestDegree := dv ▸ high v
  obtain ⟨a,b,p,hp,hm⟩ := exists_longest_path G
  refine ⟨a,b,p,?_⟩
  by_contra hn
  have len := twice_second_le_length_of_nonleaf_ends G h p hp hm hn (high a) (high b)
  rcases _root_.Wow189Traceability.Core.M056.DetourDeficit.longest_path_deficit
    G h (distEven_le_of_max_le G hσ) hs p hp hm hn with ⟨z,_,_,_,gap⟩ | gap
  · have low := G.minDegree_le_degree z
    omega
  · omega

end WrittenOnTheWallII.GraphConjecture189.DetourOrderCase

end Wow189Traceability.Case07
