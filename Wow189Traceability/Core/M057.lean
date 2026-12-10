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
public import Wow189Traceability.Core.M052
public import Wow189Traceability.Core.M053
public import Wow189Traceability.Core.M054
public import Wow189Traceability.Core.M055
public import Wow189Traceability.Core.M056

@[expose] public section

namespace Wow189Traceability.Core.M057

/-! Global order control from a root adjacent to all exits of an exterior component. -/

namespace BoundaryEvenCover
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M043.ExteriorCore
open _root_.Wow189Traceability.Core.M052.ExteriorDepth
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- When the root sees every exit, each exterior destination has a shortest path
from the root whose first step is already outside the component. -/
theorem shortest_exit (G : SimpleGraph α) (h : G.Connected) (C : Finset α)
    {r t : α} (hr : r ∈ C) (ht : t ∉ C)
    (exit : ∀ v ∈ C, ∀ s ∉ C, G.Adj v s → G.Adj r s) :
    ∃ s ∉ C, G.Adj r s ∧ G.dist r t = G.dist s t + 1 := by
  have cross {v : α} (q : G.Walk v t) (hv : v ∈ C) :
      ∃ s ∉ C, G.Adj r s ∧ G.dist s t + 1 ≤ q.length := by
    induction q with
    | nil => exact (ht hv).elim
    | @cons v w t e q ih =>
      by_cases hw : w ∈ C
      · obtain ⟨s,hs,rs,small⟩ := ih ht hw
        exact ⟨s,hs,rs,by simp only [Walk.length_cons]; omega⟩
      · exact ⟨w,hw,exit v hv w hw e,by simpa using Nat.add_le_add_right (G.dist_le q) 1⟩
  obtain ⟨q,short⟩ := (h r t).exists_walk_length_eq_dist
  obtain ⟨s,hs,rs,small⟩ := cross q hr
  have tri := rs.reachable.dist_triangle_left t
  rw [G.dist_eq_one_iff_adj.mpr rs] at tri
  exact ⟨s,hs,rs,by omega⟩

/-- Bound the ambient order using only the root, the size of its component and
the number of distinct exits. Other vertices of the component incur no parity budget. -/
theorem order_le_of_universal_boundary (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {K : ℕ} (budget : ∀ v, G.distEven v ≤ K+1)
    (C : Finset α) {r : α} (hr : r ∈ C)
    (exit : ∀ v ∈ C, ∀ s ∉ C, G.Adj v s → G.Adj r s) :
    Fintype.card α ≤ C.card + K + ((G.neighborFinset r).filter (· ∉ C)).card * (K+1) := by
  classical
  let E (v : α) := univ.filter fun t => Even (G.dist v t)
  let S := (G.neighborFinset r).filter (· ∉ C)
  have root : r ∈ E r := by simp [E]
  have cover : univ ⊆ (C ∪ (E r).erase r) ∪ S.biUnion E := by
    intro t _
    by_cases hC : t ∈ C
    · exact mem_union_left _ (mem_union_left _ hC)
    by_cases even : Even (G.dist r t)
    · exact mem_union_left _ (mem_union_right _
        (mem_erase.mpr ⟨fun e => hC (e ▸ hr),mem_filter.mpr ⟨mem_univ _,even⟩⟩))
    obtain ⟨s,hs,rs,ds⟩ := shortest_exit G h C hr hC exit
    rw [ds,Nat.even_add_one] at even
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨s,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr rs,hs⟩,
        mem_filter.mpr ⟨mem_univ _,Classical.not_not.mp even⟩⟩)
  have total := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at total
  have ac := card_union_le C ((E r).erase r)
  rw [card_erase_of_mem root] at ac
  have small (v : α) : (E v).card ≤ K+1 := budget v
  have first := small r
  have rest : (S.biUnion E).card ≤ S.card * (K+1) := calc
    _ ≤ ∑ s ∈ S, (E s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ S, (K+1) := sum_le_sum fun s _ => small s
    _ = _ := by simp
  change _ ≤ C.card + K + S.card * (K+1)
  omega

variable [Nontrivial α]

/-- In the critical-order large-component regime, the graph has a quadratic
upper bound in the second degree. In particular a critical exterior triangle
at second degree four has at most seventeen ambient vertices. -/
theorem order_le_of_critical_component (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (budget : ∀ v, G.distEven v ≤ 1+G.secondSmallestDegree)
    (hs : 2 ≤ G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (C : Finset α) {z w : α} (hz : z ∈ C) (hw : w ∈ C) (edge : G.Adj z w)
    (out : ∀ v ∈ C, v ∉ p.support)
    (closed : ∀ v ∈ C, ∀ s, G.Adj v s → s ∉ p.support → s ∈ C)
    (size : 2*C.card ≤ G.secondSmallestDegree + 2)
    {r : α} (hr : r ∈ C)
    (boundary : ∀ v ∈ C, ∀ s ∈ p.support, G.Adj v s → G.Adj r s) :
    Fintype.card α ≤ C.card + G.secondSmallestDegree +
      (G.secondSmallestDegree/2) * (G.secondSmallestDegree+1) := by
  classical
  obtain ⟨_,_,_,_,_,D,sub,_,⟨x,hx,y,hy,_,_,xy,_,_⟩,cap⟩ :=
    exists_spaced_exterior_component G h budget hs p hp hm C hz hw edge out closed
  obtain ⟨_,q,path,stay,depth⟩ := core_root_depth G D
    (fun v hv => (cap v hv).2) hx ⟨y,hy,xy⟩
  have inc : q.support.toFinset ⊆ D := fun v hv => stay v (List.mem_toFinset.mp hv)
  have count := card_le_card inc
  rw [List.toFinset_card_of_nodup path.support_nodup,Walk.length_support] at count
  have eq : D = C := eq_of_subset_of_card_le sub (by omega)
  subst D
  have bound := order_le_of_universal_boundary G h (K := G.secondSmallestDegree)
    (fun v => by simpa [Nat.add_comm] using budget v) C hr (by
      intro v hv s hs adj
      apply boundary v hv s _ adj
      by_contra off
      exact hs (closed v hv s adj off))
  have capacity := (cap r hr).2
  have exit_count : ((G.neighborFinset r).filter (· ∉ C)).card ≤ G.secondSmallestDegree/2 := by omega
  exact bound.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ exit_count) _)

end BoundaryEvenCover
