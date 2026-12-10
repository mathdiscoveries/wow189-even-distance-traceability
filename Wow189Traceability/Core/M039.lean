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

@[expose] public section

namespace Wow189Traceability.Core.M039

/-! An internal triangle is forced at a high exterior attachment. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M009.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M014.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M017.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M032.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Every edge from a high exterior attachment to another high exterior vertex
has a common neighbor outside the path. -/
theorem exterior_triangle_on_each_high_attachment_edge
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    {r w : α} (hr : r ∉ p.support) (hw : w ∉ p.support) (hrw : G.Adj r w)
    (dr : G.secondSmallestDegree ≤ G.degree r) (dw : G.secondSmallestDegree ≤ G.degree w)
    (ar : ∃ t ∈ p.support, G.Adj r t) :
    ∃ k ∉ p.support, G.Adj r k ∧ G.Adj w k := by
  classical
  by_contra bad
  let N := fun u => (G.neighborFinset u).filter (· ∉ p.support)
  let A := fun u => (G.neighborFinset u).filter (· ∈ p.support)
  let E := fun u => univ.filter fun t => t ∉ p.support ∧ Even (G.dist u t)
  let Att := fun u => ∃ t ∈ p.support, G.Adj u t
  have splitN (u : α) : (A u).card + (N u).card = G.degree u := by
    simpa only [A,N,G.card_neighborFinset_eq_degree] using
      card_filter_add_card_filter_not (s := G.neighborFinset u) (p := fun v => v ∈ p.support)
  have nAdj {u t} (ht : t ∈ N u) := (G.mem_neighborFinset _ _).mp (mem_filter.mp ht).1
  have near {u v k} (edge : G.Adj u v) (hk : k ∈ N v) : k ∈ N u ∨ k ∈ E u := by
    by_cases he : G.Adj u k
    · exact Or.inl (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,(mem_filter.mp hk).2⟩)
    refine Or.inr (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2, ?_⟩)
    by_cases eq : u = k
    · simp [eq]
    exact even_of_two_step_nonedge G edge (nAdj hk) eq he
  have wr : w ∈ N r := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hrw,hw⟩
  have rw' : r ∈ N w := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hrw.symm,hr⟩
  have aPos {u} (au : Att u) : 0 < (A u).card := by
    obtain ⟨t,ht,he⟩ := au
    exact card_pos.mpr ⟨t,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,ht⟩⟩
  have iw : N w ⊆ E r := by
    intro k hk
    exact (near hrw hk).resolve_left (fun hkr =>
      bad ⟨k,(mem_filter.mp hk).2,nAdj hkr,nAdj hk⟩)
  have aw : Att w := by
    have hb := exterior_even_and_contacts_le G h p hp hm (hr) ar
    change (A r).card + 1 + (E r).card ≤ _ at hb
    have := card_le_card iw
    have := aPos ar
    have := hσ r
    have := splitN w
    obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (A w).card by omega)
    exact ⟨t,(mem_filter.mp ht).2,(G.mem_neighborFinset _ _).mp (mem_filter.mp ht).1⟩
  have ir : N r ⊆ E w := by
    intro k hk
    exact (near hrw.symm hk).resolve_left (fun hkw =>
      bad ⟨k,(mem_filter.mp hk).2,nAdj hk,nAdj hkw⟩)
  have br : (E r).card ≤ (N r).card :=
    exterior_even_le_exterior_neighbors G h hσ p hp hm (hr) ar dr
  have bw : (E w).card ≤ (N w).card :=
    exterior_even_le_exterior_neighbors G h hσ p hp hm (hw) aw dw
  have c1 := card_le_card iw
  have c2 := card_le_card ir
  have er : N w = E r := eq_of_subset_of_card_le iw (by omega)
  have ew : N r = E w := eq_of_subset_of_card_le ir (by omega)
  have rigid {u v s t : α} (hu : u ∉ p.support) (hv : v ∉ p.support) (edge : G.Adj u v)
      (du : G.secondSmallestDegree ≤ G.degree u) (full : (N u).card ≤ (E u).card)
      (hs : s ∈ p.support) (ht : t ∈ p.support) (hus : G.Adj u s) (hvt : G.Adj v t) :
      s = t := by
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hs
    obtain ⟨j,rfl,hj⟩ := Walk.mem_support_iff_exists_getVert.mp ht
    have no : ¬ ((A u).card + 2 + (E u).card ≤ G.distEven u) := by
      have := splitN u
      have := hσ u
      omega
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (no (contacts_and_exterior_even_le_of_ordered_edge G h p hp hm
        hu hv edge hij hj hus hvt)).elim
    · rfl
    · have hm' : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.reverse.length :=
        fun x y q hq => by simpa using hm x y q hq
      have hri : G.Adj u (p.reverse.getVert (p.length-i)) := by
        rwa [Walk.getVert_reverse, show p.length-(p.length-i)=i by omega]
      have hrj : G.Adj v (p.reverse.getVert (p.length-j)) := by
        rwa [Walk.getVert_reverse, show p.length-(p.length-j)=j by omega]
      have hb := contacts_and_exterior_even_le_of_ordered_edge G h p.reverse hp.reverse hm'
        (by simpa using hu) (by simpa using hv) edge
        (show p.length-i < p.length-j by omega) (by simp) hri hrj
      exact (no (by simpa [A,E] using hb)).elim
  obtain ⟨s,hs,hrs⟩ := ar
  obtain ⟨t,ht,hwt⟩ := aw
  have same := rigid hr hw hrw dr (by omega) hs ht hrs hwt
  subst t
  let D := N r ∪ N w
  have out {x} (hx : x ∈ D) : x ∉ p.support :=
    (mem_union.mp hx).elim (fun h => (mem_filter.mp h).2) (fun h => (mem_filter.mp h).2)
  apply no_single_attachment_off_path_component G h hσ p hp hm D ⟨w,mem_union_left _ wr⟩
    (fun _ => out) _ s hs
  · intro x hx y hy e
    rcases mem_union.mp hx with hx | hx
    · exact (rigid hr (mem_filter.mp hx).2 (nAdj hx) dr (by omega) hs hy hrs e).symm
    · exact (rigid hw (mem_filter.mp hx).2 (nAdj hx) dw (by omega) (by assumption) hy hwt e).symm
  · intro x hx y e ho
    have hy : y ∈ N x := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e,ho⟩
    rcases mem_union.mp hx with hx | hx
    · exact (near (nAdj hx) hy).elim (mem_union_left _) (fun hy => mem_union_right _ (er.symm ▸ hy))
    · exact (near (nAdj hx) hy).elim (mem_union_right _) (fun hy => mem_union_left _ (ew.symm ▸ hy))

/-- In every exterior component of order at least three, some high-degree
vertex touching the longest path lies on a triangle entirely in the component. -/
theorem exists_triangle_at_high_exterior_attachment (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hs : 2 ≤ G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (C : Finset α) (hc : 3 ≤ C.card)
    {z v : α} (hz : z ∈ C) (hv : v ∈ C) (hzv : G.Adj z v)
    (hout : ∀ x ∈ C, x ∉ p.support)
    (hcl : ∀ x ∈ C, ∀ y, G.Adj x y → y ∉ p.support → y ∈ C)
    (hconn : ∀ x ∈ C, ∃ q : G.Walk z x, ∀ y ∈ q.support, y ∈ C) :
    ∃ r ∈ C, G.secondSmallestDegree ≤ G.degree r ∧ (∃ t ∈ p.support, G.Adj r t) ∧
      ∃ x ∈ C, ∃ y ∈ C, G.Adj r x ∧ G.Adj x y ∧ G.Adj r y := by
  classical
  obtain ⟨r,hr,dr,ar,cyc⟩ :=
    exists_short_cycle_at_high_attachment G h hσ hs p hp hm C hc hz hv hzv hout hcl hconn
  rcases cyc with tri | ⟨t,_,_,v,hv,w,hw,hrv,_,hrw,_,hvw⟩
  · exact ⟨r,hr,dr,ar,tri⟩
  obtain ⟨w,hw,hrw,dw⟩ : ∃ w ∈ C, G.Adj r w ∧ G.secondSmallestDegree ≤ G.degree w := by
    have := secondSmallestDegree_le_max_degree G hvw
    by_cases hV : G.secondSmallestDegree ≤ G.degree v
    · exact ⟨v,hv,hrv,hV⟩
    · exact ⟨w,hw,hrw,by omega⟩
  obtain ⟨k,hk,hrk,hwk⟩ := exterior_triangle_on_each_high_attachment_edge G h hσ p hp hm
    (hout r hr) (hout w hw) hrw dr dw ar
  exact ⟨r,hr,dr,ar,w,hw,k,hcl w hw k hwk hk,hrw,hwk,hrk⟩

end WrittenOnTheWallII.GraphConjecture189
