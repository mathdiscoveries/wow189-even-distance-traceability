/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case17

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189.ExteriorOrder
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M043.ExteriorCore

/-- Suppose a path misses an exterior component containing an edge.
The even-distance bound guarantees a longer path if the component has at most half
the second-smallest degree rounded up, or one more vertex and is not complete. -/
theorem longer_path_of_small_exterior_component
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (bound : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hs : 2 ≤ G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (path : p.IsPath)
    (C : Finset α) {z w : α} (hz : z ∈ C) (hw : w ∈ C) (edge : G.Adj z w)
    (out : ∀ v ∈ C, v ∉ p.support)
    (closed : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C)
    (size : C.card ≤ (G.secondSmallestDegree+1)/2 ∨
      (C.card ≤ (G.secondSmallestDegree+1)/2 + 1 ∧
        ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ¬G.Adj x y)) :
    ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ p.length < q.length := by
  classical
  by_contra! longest
  obtain ⟨_,_,_,_,_,D,sub,_,⟨u,hu,v,hv,_,_,uv,_,_⟩,capacity⟩ :=
    exists_spaced_exterior_component G h bound hs p path longest C hz hw edge out closed
  obtain ⟨low,_,high,_⟩ := exists_min_vertex_and_secondSmallestDegree G
  have neighborhood {x : α} (hx : x ∈ D) (hne : x ≠ low) :
      G.secondSmallestDegree ≤ 2 * ((G.neighborFinset x).filter (· ∈ D)).card ∧
      (G.neighborFinset x).filter (· ∈ D) ⊆ D.erase x := by
    have part := card_filter_add_card_filter_not (s := G.neighborFinset x) (fun y => y ∈ D)
    rw [G.card_neighborFinset_eq_degree] at part
    have cap := (capacity x hx).2
    have deg := high x hne
    refine ⟨by omega,?_⟩
    intro y hy
    obtain ⟨adj,mem⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp adj).ne.symm,mem⟩
  obtain ⟨x,hx,hne⟩ : ∃ x ∈ D, x ≠ low := by
    by_cases e : u = low
    · exact ⟨v,hv,e ▸ uv.ne.symm⟩
    · exact ⟨u,hu,e⟩
  obtain ⟨budget,inc⟩ := neighborhood hx hne
  have count := card_le_card inc
  rw [card_erase_of_mem hx] at count
  have DC := card_le_card sub
  rcases size with small | ⟨limit,r,sr,t,st,ne,nonedge⟩
  · have := card_pos.mpr (show D.Nonempty from ⟨x,hx⟩)
    omega
  have pos := card_pos.mpr (show D.Nonempty from ⟨x,hx⟩)
  have eq : D = C := eq_of_subset_of_card_le sub (by omega)
  subst C
  have universal {x y : α} (hx : x ∈ D) (hy : y ∈ D) (xy : y ≠ x)
      (ne : x ≠ low) : G.Adj x y := by
    obtain ⟨lower,inc⟩ := neighborhood hx ne
    have card := card_le_card inc
    rw [card_erase_of_mem hx] at card
    have full : (G.neighborFinset x).filter (· ∈ D) = D.erase x := by
      apply eq_of_subset_of_card_le inc
      rw [card_erase_of_mem hx]
      omega
    have hyN : y ∈ (G.neighborFinset x).filter (· ∈ D) := full.symm ▸ mem_erase.mpr ⟨xy,hy⟩
    exact (G.mem_neighborFinset _ _).mp (mem_filter.mp hyN).1
  by_cases e : r = low
  · exact nonedge (universal st sr ne (fun et => ne (e.trans et.symm))).symm
  · exact nonedge (universal sr st ne.symm e)

end WrittenOnTheWallII.GraphConjecture189.ExteriorOrder

end Wow189Traceability.Case17
