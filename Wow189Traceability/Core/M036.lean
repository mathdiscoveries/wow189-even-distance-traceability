/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.M001
public import Wow189Traceability.Core.M002
public import Wow189Traceability.Core.M003
public import Wow189Traceability.Core.M004
public import Wow189Traceability.Core.M005
public import Wow189Traceability.Core.M006
public import Wow189Traceability.Core.M007
public import Wow189Traceability.Core.M008
public import Wow189Traceability.Core.M009
public import Wow189Traceability.Core.M010
public import Wow189Traceability.Core.M011
public import Wow189Traceability.Core.M012
public import Wow189Traceability.Core.M013
public import Wow189Traceability.Core.M014
public import Wow189Traceability.Core.M015
public import Wow189Traceability.Core.M016
public import Wow189Traceability.Core.M017
public import Wow189Traceability.Core.M018
public import Wow189Traceability.Core.M019
public import Wow189Traceability.Core.M020
public import Wow189Traceability.Core.M021
public import Wow189Traceability.Core.M022
public import Wow189Traceability.Core.M023
public import Wow189Traceability.Core.M024
public import Wow189Traceability.Core.M025
public import Wow189Traceability.Core.M026
public import Wow189Traceability.Core.M027
public import Wow189Traceability.Core.M028
public import Wow189Traceability.Core.M029
public import Wow189Traceability.Core.M030
public import Wow189Traceability.Core.M031
public import Wow189Traceability.Core.M032
public import Wow189Traceability.Core.M033
public import Wow189Traceability.Core.M034
public import Wow189Traceability.Core.M035

@[expose] public section

namespace Wow189Traceability.Core.M036

/-! Triangles incident with the neighborhood of a uniquely missed vertex. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M022.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M027.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Some neighbor of a uniquely missed vertex belongs to a triangle.
If all contact edges were triangle-free, all contacts would share a second
high-degree neighbor. Its neighborhood would occupy all but one slot in
each of their even-distance sets, contradicting the endpoint degree bound. -/
theorem triangle_at_contact_of_unique_omission (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support) :
    ∃ x u v, G.Adj z x ∧ G.Adj x u ∧ G.Adj u v ∧ G.Adj x v := by
  classical
  by_contra! no
  let N := G.neighborFinset z
  let E := fun t => univ.filter fun w => Even (G.dist t w)
  have ecard (v : α) : (E v).card = G.distEven v := rfl
  have ncard : N.card = G.degree z := G.card_neighborFinset_eq_degree _
  have low := degree_lt_second_of_unique_omission G h hσ p hp hm hz hall
  have high {v : α} (hv : v ≠ z) : G.secondSmallestDegree ≤ G.degree v := by
    have := secondSmallestDegree_le_max_degree G hv
    omega
  have first (x : α) (hx : x ∈ N) : G.neighborFinset x ⊆ E z := by
    intro v hv
    have hzx := (G.mem_neighborFinset _ _).mp hx
    have hxv := (G.mem_neighborFinset _ _).mp hv
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases e : z = v
    · simp [e]
    exact even_of_two_step_nonedge G hzx hxv e (fun H => no x z v hzx hzx.symm H hxv)
  have lone (x : α) (hx : x ∈ N) : ((E z) \ G.neighborFinset x).card ≤ 1 := by
    have := card_sdiff_add_card_eq_card (first x hx)
    have hd := high ((G.mem_neighborFinset _ _).mp hx).ne.symm
    rw [G.card_neighborFinset_eq_degree,ecard] at this
    have := hσ z
    omega
  let bad := N.biUnion fun x => E z \ G.neighborFinset x
  have bsize : bad.card ≤ N.card := calc
    bad.card ≤ ∑ x ∈ N, ((E z) \ G.neighborFinset x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ N, 1 := sum_le_sum lone
    _ = N.card := by simp
  have dz := two_le_degree_of_missed_vertex G h hσ p hp hm hz
  have hhalf := twice_degree_le_second_of_unique_omission G h hσ p hp hm hz hall
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < N.card by omega)
  have dx := high ((G.mem_neighborFinset _ _).mp hx).ne.symm
  have ege := card_le_card (first x hx)
  rw [G.card_neighborFinset_eq_degree] at ege
  have existsCommon : ∃ c ∈ E z, c ≠ z ∧ c ∉ bad := by
    by_contra! he
    have sub : E z ⊆ insert z bad := by
      intro c hc
      by_cases e : c = z
      · simp [e]
      · exact mem_insert_of_mem (he c hc e)
    have hc := (card_le_card sub).trans (card_insert_le _ _)
    omega
  obtain ⟨c,hc,hcz,hgood⟩ := existsCommon
  have common (x : α) (hx : x ∈ N) : G.Adj x c := by
    by_contra hn
    exact hgood (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr ⟨hc,fun e => hn ((G.mem_neighborFinset _ _).mp e)⟩⟩)
  obtain ⟨S,hSc,hsize⟩ := Finset.exists_subset_card_eq
    (show G.secondSmallestDegree ≤ (G.neighborFinset c).card by simpa using high hcz)
  have inc (x : α) (hx : x ∈ N) : S ⊆ E x := by
    intro t hS
    have hxt := common x hx
    have hct := (G.mem_neighborFinset _ _).mp (hSc hS)
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases eq : x = t
    · simp [eq]
    exact even_of_two_step_nonedge G hxt hct eq (no x c t ((G.mem_neighborFinset _ _).mp hx) hxt hct)
  have rem (x : α) (hx : x ∈ N) : ((E x) \ S).card ≤ 1 := by
    have eq := card_sdiff_add_card_eq_card (inc x hx)
    rw [hsize,ecard] at eq
    have := hσ x
    omega
  let U := N.biUnion fun x => E x \ S
  have us : U.card ≤ N.card := calc
    U.card ≤ ∑ x ∈ N, ((E x) \ S).card := card_biUnion_le
    _ ≤ ∑ _x ∈ N, 1 := sum_le_sum rem
    _ = N.card := by simp
  have cover : (univ : Finset α) ⊆ E z ∪ S ∪ U := by
    intro t _
    by_cases ht : Even (G.dist z t)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ht⟩))
    by_cases hs : t ∈ S
    · exact mem_union_left _ (mem_union_right _ hs)
    obtain ⟨q,hq⟩ := (h z t).exists_walk_length_eq_dist
    cases q with
    | nil => simp at ht
    | @cons z x t hzx q =>
      have hl : q.length = G.dist x t := by
        have lo := G.dist_le q
        have hi := hzx.reachable.dist_triangle_left t
        rw [G.dist_eq_one_iff_adj.mpr hzx] at hi
        rw [Walk.length_cons] at hq
        omega
      rw [← hq,Walk.length_cons,hl,Nat.even_add_one] at ht
      exact mem_union_right _ (mem_biUnion.mpr ⟨x,(G.mem_neighborFinset _ _).mpr hzx,
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,Classical.not_not.mp ht⟩,hs⟩⟩)
  have hs := (card_le_card cover).trans (card_union_le _ _)
  have es := card_union_le (E z) S
  rw [ecard,hsize] at es
  rw [card_univ] at hs
  have hsupp := card_le_univ (insert z p.support.toFinset)
  rw [card_insert_of_notMem (by simpa using hz),List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support] at hsupp
  have hgap := unique_omission_degree_gap G h hσ p hp hm hz hall
  have := hσ z
  omega

end WrittenOnTheWallII.GraphConjecture189
