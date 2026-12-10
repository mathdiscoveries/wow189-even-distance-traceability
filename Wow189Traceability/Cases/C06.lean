/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case06

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189.ExteriorIndependenceCase

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M017.WrittenOnTheWallII.GraphConjecture189

/-- A connected finite graph with independence number at
most three satisfying the even-distance bound has a Hamiltonian path. -/
theorem conjecture189_of_independence_at_most_three
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (bound : (univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (small : G.indepNum ≤ 3) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨a,b,p,hp,hm⟩ := exists_longest_path G
  refine ⟨a,b,p,hp.isHamiltonian_of_mem ?_⟩
  intro z
  by_contra hz
  let C := univ.filter (fun x => ∃ q : G.Walk z x, ∀ v ∈ q.support, v ∉ p.support)
  have member (x) : x ∈ C ↔ ∃ q : G.Walk z x, ∀ v ∈ q.support, v ∉ p.support := by simp [C]
  have root : z ∈ C := (member z).mpr ⟨.nil, by simpa using hz⟩
  have out (x) (hx : x ∈ C) : x ∉ p.support := by
    obtain ⟨q,hq⟩ := (member x).mp hx
    exact hq x q.end_mem_support
  have conn (x) (hx : x ∈ C) : ∃ q : G.Walk z x, ∀ v ∈ q.support, v ∈ C := by
    obtain ⟨q,hq⟩ := (member x).mp hx
    exact ⟨q, fun v hv => (member v).mpr ⟨q.takeUntil v hv,
      fun t ht => hq t (q.support_takeUntil_subset_support hv ht)⟩⟩
  have closed (x) (hx : x ∈ C) (y) (xy : G.Adj x y) (off : y ∉ p.support) : y ∈ C := by
    obtain ⟨q,hq⟩ := (member x).mp hx
    apply (member y).mpr
    refine ⟨q.concat xy,?_⟩
    intro v hv
    simp only [Walk.support_concat,List.mem_append,List.mem_singleton] at hv
    exact hv.elim (hq v) (fun e => e ▸ off)
  have other (s) (hs : s ∈ p.support) :
      ∃ x ∈ C, ∃ t ∈ p.support, G.Adj x t ∧ t ≠ s := by
    by_contra! single
    exact no_single_attachment_off_path_component G h (distEven_le_of_max_le G bound)
      p hp hm C ⟨z,root⟩ out closed s hs single
  obtain ⟨x,hx,s,hs,xs,_⟩ := other a p.start_mem_support
  obtain ⟨y,hy,t,ht,yt,ne⟩ := other s hs
  obtain ⟨i,rfl,bi⟩ := Walk.mem_support_iff_exists_getVert.mp hs
  obtain ⟨j,rfl,bj⟩ := Walk.mem_support_iff_exists_getVert.mp ht
  have interior {v k} (hv : v ∈ C) (bk : k ≤ p.length) (vk : G.Adj v (p.getVert k)) :
      k < p.length := by
    by_contra! e
    have eq : k = p.length := by omega
    rw [eq,Walk.getVert_length] at vk
    exact out _ hv (adj_mem_support_of_longest_right G hp hm vk.symm)
  have diff : i ≠ j := by rintro rfl; exact ne rfl
  obtain ⟨S,_,ind,sz⟩ := _root_.Wow189Traceability.Core.M068.ExteriorIndependence.extend_across_contacts G p hp hm C out conn
    {i,j} (by
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact ⟨interior hx bi xs,x,hx,xs⟩
      · exact ⟨interior hy bj yt,y,hy,yt⟩)
    {z} (by simpa using root) (by
      intro u hu v hv ne
      simp only [coe_singleton,Set.mem_singleton_iff] at hu hv
      exact (ne (hu.trans hv.symm)).elim)
  rw [card_pair diff,card_singleton] at sz
  have := ind.card_le_indepNum
  omega

end WrittenOnTheWallII.GraphConjecture189.ExteriorIndependenceCase

end Wow189Traceability.Case06
