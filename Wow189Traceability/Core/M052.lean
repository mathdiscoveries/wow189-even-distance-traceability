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
public import Wow189Traceability.Core.M036
public import Wow189Traceability.Core.M037
public import Wow189Traceability.Core.M038
public import Wow189Traceability.Core.M039
public import Wow189Traceability.Core.M040
public import Wow189Traceability.Core.M041
public import Wow189Traceability.Core.M042
public import Wow189Traceability.Core.M043
public import Wow189Traceability.Core.M044
public import Wow189Traceability.Core.M045
public import Wow189Traceability.Core.M046
public import Wow189Traceability.Core.M047
public import Wow189Traceability.Core.M048
public import Wow189Traceability.Core.M049
public import Wow189Traceability.Core.M050
public import Wow189Traceability.Core.M051

@[expose] public section

namespace Wow189Traceability.Core.M052

/-! Rooted detours and the endpoint margins of a dense exterior core. -/

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189

namespace ExteriorDepth

variable {α : Type*}

/-- Join two disjoint simple paths by an edge between their endpoints. -/
private theorem join_length {G : SimpleGraph α} {a b c d : α}
    (q : G.Walk a b) (r : G.Walk c d) (hq : q.IsPath) (hr : r.IsPath)
    (edge : G.Adj b c) (dis : ∀ v ∈ q.support, v ∉ r.support) :
    ∃ x y, ∃ w : G.Walk x y, w.IsPath ∧ w.length = q.length + r.length + 1 := by
  let l := q.support ++ r.support
  have chain : l.IsChain G.Adj := by
    apply List.IsChain.append q.isChain_adj_support r.isChain_adj_support
    intro u hu v hv
    change q.support.getLast? = some u at hu
    change r.support.head? = some v at hv
    rw [List.getLast?_eq_some_getLast q.support_ne_nil,q.getLast_support,Option.some.injEq] at hu
    rw [List.head?_eq_some_head r.support_ne_nil,r.head_support,Option.some.injEq] at hv
    exact hu ▸ hv ▸ edge
  have ne : l ≠ [] := by simp [l]
  let w := Walk.ofSupport l ne chain
  refine ⟨_,_,w,?_,?_⟩
  · simp only [w,Walk.isPath_def,Walk.support_ofSupport,l,List.nodup_append]
    exact ⟨hq.support_nodup,hr.support_nodup,fun u hu v hv e => dis u hu (e ▸ hv)⟩
  · simp [w,l,Walk.length_ofSupport,Walk.length_support]; omega

/-- Every exterior path rooted at a contact fits between that contact and either end. -/
theorem rooted_exterior_path_margins (G : SimpleGraph α) {a b x y : α}
    (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (w : G.Walk u v), w.IsPath → w.length ≤ p.length)
    (q : G.Walk x y) (hq : q.IsPath) (out : ∀ v ∈ q.support, v ∉ p.support)
    {i : ℕ} (hi : i ≤ p.length) (edge : G.Adj x (p.getVert i)) :
    q.length + 1 ≤ i ∧ i + q.length + 1 ≤ p.length := by
  obtain ⟨u,v,w,hw,hlen⟩ := join_length q.reverse (p.drop i) hq.reverse (hp.drop i) edge (by
    intro t ht ht'
    exact out t (by simpa using ht) (by
      have eq : (p.drop i).support = p.support.drop i := by simp [Nat.min_eq_left hi]
      rw [eq] at ht'
      exact List.mem_of_mem_drop ht'))
  have right := hm u v w hw
  rw [hlen,Walk.length_reverse,Walk.drop_length] at right
  obtain ⟨u',v',w',hw',hlen'⟩ := join_length (p.take i) q (hp.take i) hq edge.symm (by
    intro t ht ht'
    rw [Walk.support_take] at ht
    exact out t ht' (List.mem_of_mem_take ht))
  have left := hm u' v' w' hw'
  rw [hlen',Walk.take_length,Nat.min_eq_left hi] at left
  omega

variable [Fintype α] [DecidableEq α]

/-- Extend the given path inside a permitted set until no fresh terminal
neighbor remains. The starting vertex and the initial path length are preserved. -/
private theorem extend_in_set {G : SimpleGraph α} (S : Finset α) {x y : α}
    (q : G.Walk x y) (hq : q.IsPath) (stay : ∀ v ∈ q.support, v ∈ S) :
    ∃ z, ∃ r : G.Walk x z, r.IsPath ∧ (∀ v ∈ r.support, v ∈ S) ∧
      q.length ≤ r.length ∧ ∀ t ∈ S, G.Adj z t → t ∈ r.support := by
  classical
  by_cases stop : ∀ t ∈ S, G.Adj y t → t ∈ q.support
  · exact ⟨y,q,hq,stay,le_rfl,stop⟩
  push Not at stop
  obtain ⟨t,ht,edge,fresh⟩ := stop
  have path := hq.concat fresh edge
  have inside : ∀ v ∈ (q.concat edge).support, v ∈ S := by
    intro v hv
    rw [Walk.support_concat,List.mem_append,List.mem_singleton] at hv
    exact hv.elim (stay v) (fun e => e ▸ ht)
  obtain ⟨z,r,hr,hrS,len,term⟩ := extend_in_set S (q.concat edge) path inside
  exact ⟨z,r,hr,hrS,by simp only [Walk.length_concat] at len; omega,term⟩
termination_by Fintype.card α - q.length
decreasing_by
  classical
  have bound := _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189.isPath_length_lt_card G path
  simp only [Walk.length_concat] at bound ⊢
  omega

variable [Nontrivial α]

private theorem avoiding_path (G : SimpleGraph α) [DecidableRel G.Adj]
    (D : Finset α) (low : α) (high : ∀ v, v ≠ low → G.secondSmallestDegree ≤ G.degree v)
    (cap : ∀ v ∈ D, 2 * ((G.neighborFinset v).filter (· ∉ D)).card ≤ G.secondSmallestDegree)
    {x : α} (hx : x ∈ D) (hne : x ≠ low) :
    ∃ y, ∃ q : G.Walk x y, q.IsPath ∧ (∀ v ∈ q.support, v ∈ D.erase low) ∧
      (G.secondSmallestDegree ≤ 2 * q.length ∨
        (G.Adj y low ∧ low ∈ D ∧ G.secondSmallestDegree ≤ 2 * (q.length + 1))) := by
  classical
  obtain ⟨y,q,hq,stay,_,term⟩ :=
    extend_in_set (G := G) (D.erase low) (Walk.nil : G.Walk x x) Walk.IsPath.nil
      (by simpa using mem_erase.mpr ⟨hne,hx⟩)
  refine ⟨y,q,hq,stay,?_⟩
  have hy := mem_erase.mp (stay _ q.end_mem_support)
  let A := (G.neighborFinset y).filter (· ∈ D)
  have incl : insert y (A.erase low) ⊆ q.support.toFinset := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact List.mem_toFinset.mpr q.end_mem_support
    obtain ⟨ne,hv⟩ := mem_erase.mp hv
    obtain ⟨adj,hvD⟩ := mem_filter.mp hv
    exact List.mem_toFinset.mpr
      (term _ (mem_erase.mpr ⟨ne,hvD⟩) ((G.mem_neighborFinset _ _).mp adj))
  have count := card_le_card incl
  have self : y ∉ A.erase low := by simp [A]
  rw [card_insert_of_notMem self,List.toFinset_card_of_nodup hq.support_nodup,Walk.length_support] at count
  have part := Finset.card_filter_add_card_filter_not (s := G.neighborFinset y) (fun v => v ∈ D)
  change A.card + _ = _ at part
  rw [G.card_neighborFinset_eq_degree] at part
  have := high y hy.1
  have := cap y hy.2
  by_cases member : low ∈ A
  · obtain ⟨adj,inD⟩ := mem_filter.mp member
    rw [card_erase_of_mem member] at count
    exact Or.inr ⟨(G.mem_neighborFinset _ _).mp adj,inD,by omega⟩
  · rw [erase_eq_of_notMem member] at count
    exact Or.inl (by omega)

/-- Every nonisolated vertex of a core with at most half the second degree
in external neighbors starts an internal path of at least half that degree. -/
theorem core_root_depth (G : SimpleGraph α) [DecidableRel G.Adj] (D : Finset α)
    (cap : ∀ v ∈ D, 2 * ((G.neighborFinset v).filter (· ∉ D)).card ≤ G.secondSmallestDegree)
    {x : α} (hx : x ∈ D) (nonisolated : ∃ v ∈ D, G.Adj x v) :
    ∃ y, ∃ q : G.Walk x y, q.IsPath ∧ (∀ v ∈ q.support, v ∈ D) ∧
      G.secondSmallestDegree ≤ 2 * q.length := by
  classical
  obtain ⟨low,_,high,_⟩ := exists_min_vertex_and_secondSmallestDegree G
  by_cases e : x = low
  · subst low
    obtain ⟨v,hv,edge⟩ := nonisolated
    obtain ⟨y,q,path,stay,size⟩ := avoiding_path G D x high cap hv edge.ne.symm
    have fresh : x ∉ q.support := fun h => (mem_erase.mp (stay x h)).1 rfl
    refine ⟨y,Walk.cons edge q,path.cons fresh,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hx
      · exact (mem_erase.mp (stay t ht)).2
    · rw [Walk.length_cons]
      rcases size with h | ⟨_,_,h⟩ <;> omega
  obtain ⟨y,q,path,stay,size⟩ := avoiding_path G D low high cap hx e
  have inside : ∀ t ∈ q.support, t ∈ D := fun t h => (mem_erase.mp (stay t h)).2
  rcases size with h | ⟨edge,hlow,h⟩
  · exact ⟨y,q,path,inside,h⟩
  have fresh : low ∉ q.support := fun h => (mem_erase.mp (stay low h)).1 rfl
  refine ⟨low,q.concat edge,path.concat fresh edge,?_,by simpa using h⟩
  intro t ht
  rw [Walk.support_concat,List.mem_append,List.mem_singleton] at ht
  exact ht.elim (inside t) (fun e => e ▸ hlow)

/-- A contact with a nonisolated vertex of the exterior core lies strictly
more than half the second-smallest degree from both ends of the longest path. -/
theorem core_contact_margin (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (w : G.Walk u v), w.IsPath → w.length ≤ p.length)
    (D : Finset α) (outside : ∀ v ∈ D, v ∉ p.support)
    (cap : ∀ v ∈ D, 2 * ((G.neighborFinset v).filter (· ∉ D)).card ≤ G.secondSmallestDegree)
    {x : α} (hx : x ∈ D) (nonisolated : ∃ v ∈ D, G.Adj x v)
    {i : ℕ} (hi : i ≤ p.length) (edge : G.Adj x (p.getVert i)) :
    G.secondSmallestDegree + 2 ≤ 2*i ∧ G.secondSmallestDegree + 2 ≤ 2*(p.length-i) := by
  obtain ⟨y,q,path,stay,size⟩ := core_root_depth G D cap hx nonisolated
  obtain ⟨left,right⟩ := rooted_exterior_path_margins G p hp hm q path
    (fun v hv => outside v (stay v hv)) hi edge
  omega

end ExteriorDepth
