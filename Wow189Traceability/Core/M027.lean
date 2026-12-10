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

@[expose] public section

namespace Wow189Traceability.Core.M027

/-! Counting contact indices left unused by endpoint rotations. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M022.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Nontrivial α] in
/-- When the right endpoint has no common neighbor with a missed vertex z,
each on-path neighbor of z occupies an unused slot in the endpoint degree sum. -/
theorem endpoint_degree_sum_add_contacts (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hiso : ∀ t, G.Adj z t → t ∈ p.support)
    (hfar : ∀ t, G.Adj z t → ¬G.Adj b t) (hplen : 2 ≤ p.length) :
    G.degree a + G.degree b + G.degree z ≤ p.length := by
  classical
  let L : Finset (Fin p.length) := Finset.univ.filter fun i => G.Adj a (p.getVert (i.val+1))
  let R : Finset (Fin p.length) := Finset.univ.filter fun i => G.Adj b (p.getVert i.val)
  let Z : Finset (Fin p.length) := Finset.univ.filter fun i => G.Adj z (p.getVert i.val)
  have hl : G.degree a ≤ L.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_surjOn (fun i : Fin p.length => p.getVert (i.val+1)) ?_
    intro t ht
    have hat := (G.mem_neighborFinset _ _).mp ht
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (adj_mem_support_of_longest_left G hp hm hat)
    have hn : i ≠ 0 := by rintro rfl; simp at hat
    have he : i-1+1 = i := by omega
    exact ⟨⟨i-1,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [he] using hat⟩,by simp [he]⟩
  have bound (u : α) (S : Finset (Fin p.length))
      (hS : ∀ i : Fin p.length, G.Adj u (p.getVert i.val) → i ∈ S)
      (hall : ∀ t, G.Adj u t → t ∈ p.support) (hub : ¬G.Adj u b) :
      G.degree u ≤ S.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_surjOn (fun i : Fin p.length => p.getVert i.val) ?_
    intro t ht
    have hut := (G.mem_neighborFinset _ _).mp ht
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hall t hut)
    have hn : i ≠ p.length := by intro e; rw [e,Walk.getVert_length] at hut; exact hub hut
    exact ⟨⟨i,by omega⟩,hS _ hut,rfl⟩
  have hr := bound b R (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    (fun _ hb => adj_mem_support_of_longest_right G hp hm hb) (by simp)
  have hzc := bound z Z (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩) hiso
    (fun e => hz (adj_mem_support_of_longest_right G hp hm e.symm))
  have dlr : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro i hi hj
    obtain ⟨q,hq,hlq,hsq⟩ := split_path_cross_cycle G hp i.isLt hplen
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    exact no_cycle_spanning_longest_path G h hm hz q hq hlq hsq
  have d : Disjoint (L ∪ R) Z := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have hzi := (Finset.mem_filter.mp hj).2
    rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨q,hq,hql,hqs⟩ := path_rotate_left G hp i.isLt (Finset.mem_filter.mp hi).2
      have hzo : z ∉ q.support := fun hzq => hz ((hqs z).mp hzq)
      have he := hm _ _ (Walk.cons hzi q) (Walk.IsPath.cons hq hzo)
      simp only [Walk.length_cons,hql] at he
      omega
    · exact hfar _ hzi (Finset.mem_filter.mp hi).2
  have hc := Finset.card_le_univ ((L ∪ R) ∪ Z)
  rw [Finset.card_union_of_disjoint d, Finset.card_union_of_disjoint dlr,Fintype.card_fin] at hc
  omega

/-- The neighbors of the unique omitted vertex cost an additional degree term
beyond the two endpoint degree bounds. -/
theorem unique_omission_degree_gap (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support) :
    2 * G.secondSmallestDegree + G.degree z ≤ p.length := by
  classical
  by_contra! hlen
  have ⟨hs4,hslen⟩ := unique_omission_size_bounds G h hσ p hp hm hz hall
  have hlow := _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189.degree_lt_second_of_unique_omission G h hσ p hp hm hz hall
  have hdeg {v : α} (hv : v ∈ p.support) : G.secondSmallestDegree ≤ G.degree v := by
    have := secondSmallestDegree_le_max_degree G (show z ≠ v from fun e => hz (e.symm ▸ hv))
    omega
  let E := Finset.univ.filter fun v : α => Even (G.dist z v)
  have hend {x y : α} (q : G.Walk x y) (hq : q.IsPath) (he : q.length = p.length)
      (hsp : ∀ v : α, v ∈ q.support ↔ v ∈ p.support) : y ∈ E := by
    have hmq : ∀ (u v : α) (r : G.Walk u v), r.IsPath → r.length ≤ q.length :=
      fun u v r hr => he ▸ hm u v r hr
    have hzq : z ∉ q.support := fun hqz => hz ((hsp z).mp hqz)
    have hxy : ∃ t, G.Adj z t ∧ G.Adj y t := by
      by_contra! hnone
      have hbound := endpoint_degree_sum_add_contacts G h q hq hmq hzq
        (fun t ht => (hsp t).mpr (hall t ht.ne.symm)) hnone (by omega)
      have hx := hdeg ((hsp x).mp q.start_mem_support)
      have hy := hdeg ((hsp y).mp q.end_mem_support)
      omega
    obtain ⟨t,hzt,hyt⟩ := hxy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,even_of_two_step_nonedge G hzt hyt.symm
      (fun e => hzq (e.symm ▸ q.end_mem_support))
      (fun e => hzq (adj_mem_support_of_longest_right G hq hmq e.symm))⟩
  have haE : a ∈ E := hend p.reverse hp.reverse (by simp) (fun _ => by simp)
  let B : Finset (Fin p.length) := Finset.univ.filter fun i => G.Adj b (p.getVert i.val)
  let R := B.image (fun i : Fin p.length => p.getVert (i.val+1))
  have hB : G.degree b ≤ B.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_surjOn (fun i : Fin p.length => p.getVert i.val) ?_
    intro t ht
    have hbt := (G.mem_neighborFinset _ _).mp ht
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (adj_mem_support_of_longest_right G hp hm hbt)
    have hn : i ≠ p.length := by intro e; rw [e,Walk.getVert_length] at hbt; exact hbt.ne rfl
    exact ⟨⟨i,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbt⟩,rfl⟩
  have hR : R.card = B.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    have hi' := i.isLt
    have hj' := j.isLt
    have e := path_getVert_inj G hp (by omega : i.val+1 ≤ p.length)
      (by omega : j.val+1 ≤ p.length) he
    exact Fin.ext (by omega)
  have haR : a ∉ R := by
    intro ha
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp ha
    have hh : p.getVert (i.val+1) = p.getVert 0 := by simpa using he
    have := path_getVert_inj G hp (Nat.succ_le_of_lt i.isLt) (Nat.zero_le _) hh
    omega
  have hzR : z ∉ insert a R := by
    intro hzr
    rcases Finset.mem_insert.mp hzr with rfl | hzr
    · exact hz p.start_mem_support
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hzr
    exact hz (p.getVert_mem_support _)
  have hsub : insert z (insert a R) ⊆ E := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp [E]
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact haE
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨q,hq,he,hsp⟩ := path_rotate_right G hp i.isLt (Finset.mem_filter.mp hi).2
    exact hend q hq he hsp
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hzR,Finset.card_insert_of_notMem haR,hR] at hc
  have he : E.card = G.distEven z := rfl
  have := hσ z
  have := hdeg p.end_mem_support
  omega

end WrittenOnTheWallII.GraphConjecture189
