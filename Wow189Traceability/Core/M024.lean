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

@[expose] public section

namespace Wow189Traceability.Core.M024

/-! Even-distance coverage by the endpoints of an edge. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- If every edge meets or has a cross edge to zs, every vertex is at even
distance from z or s, except possibly their common neighbors. -/
theorem even_cover_of_no_separated_edge (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {z s : α} (hzs : G.Adj z s)
    (hcross : ∀ y t, G.Adj y t → G.Adj z y ∨ G.Adj z t ∨ G.Adj s y ∨ G.Adj s t) :
    Fintype.card α ≤ G.distEven z + G.distEven s + (G.neighborFinset z ∩ G.neighborFinset s).card := by
  classical
  let E := fun v : α => Finset.univ.filter (fun t : α => Even (G.dist v t))
  have sub : Finset.univ ⊆ (E z ∪ E s) ∪ (G.neighborFinset z ∩ G.neighborFinset s) := by
    intro y _
    by_cases ez : Even (G.dist z y)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ez⟩))
    by_cases es : Even (G.dist s y)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,es⟩))
    have hzy : z ≠ y := by rintro rfl; simp at ez
    have hsy : s ≠ y := by rintro rfl; simp at es
    have same : G.Adj z y ↔ G.Adj s y := by
      constructor
      · intro e
        by_contra! hn
        exact es (even_of_two_step_nonedge G hzs.symm e hsy hn)
      · intro e
        by_contra! hn
        exact ez (even_of_two_step_nonedge G hzs e hzy hn)
    have hzy' : G.Adj z y := by
      by_contra hn
      have hns := mt same.mpr hn
      obtain ⟨t,hyt⟩ := h.preconnected.exists_adj_of_nontrivial y
      rcases hcross y t hyt with he | he | he | he
      · exact hn he
      · exact ez (even_of_two_step_nonedge G he hyt.symm hzy hn)
      · exact hns he
      · exact es (even_of_two_step_nonedge G he hyt.symm hsy hns)
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hzy',
      (G.mem_neighborFinset _ _).mpr (same.mp hzy')⟩)
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have hu := Finset.card_union_le (E z) (E s)
  have he (v : α) : (E v).card = G.distEven v := rfl
  rw [Finset.card_univ] at hc
  rw [he,he] at hu
  omega

end WrittenOnTheWallII.GraphConjecture189
