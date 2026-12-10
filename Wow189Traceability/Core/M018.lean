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

@[expose] public section

namespace Wow189Traceability.Core.M018

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For two nonadjacent neighbors of z, their union of neighborhoods lies in
the even sphere union the neighbors of z, with the two contacts deleted. -/
theorem common_neighbors_of_nonadjacent_contacts (G : SimpleGraph α) [DecidableRel G.Adj]
    {z x y : α} (hx : G.Adj z x) (hy : G.Adj z y) (hne : x ≠ y)
    (hn : ¬ G.Adj x y) :
    G.degree x + G.degree y + 2 ≤ G.distEven z + G.degree z +
      (G.neighborFinset x ∩ G.neighborFinset y).card := by
  classical
  let E := Finset.univ.filter (fun v : α => Even (G.dist z v))
  let U := G.neighborFinset x ∪ G.neighborFinset y
  have hsub : insert x (insert y U) ⊆ E ∪ G.neighborFinset z := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_union_right _ ((G.mem_neighborFinset _ _).mpr hx)
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact Finset.mem_union_right _ ((G.mem_neighborFinset _ _).mpr hy)
    by_cases hzv : G.Adj z v
    · exact Finset.mem_union_right _ ((G.mem_neighborFinset _ _).mpr hzv)
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    by_cases e : z = v
    · subst v
      simp
    rcases Finset.mem_union.mp hv with h | h
    · exact even_of_two_step_nonedge G hx ((G.mem_neighborFinset _ _).mp h) e hzv
    · exact even_of_two_step_nonedge G hy ((G.mem_neighborFinset _ _).mp h) e hzv
  have hny : y ∉ U := by simp [U, hn]
  have hnx : x ∉ insert y U := by simp [U, hne, mt Adj.symm hn]
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_insert_of_notMem hnx, Finset.card_insert_of_notMem hny] at hc
  have hi := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  change U.card + _ = _ at hi
  have he : E.card = G.distEven z := rfl
  simp only [G.card_neighborFinset_eq_degree] at hc hi
  omega

end WrittenOnTheWallII.GraphConjecture189
