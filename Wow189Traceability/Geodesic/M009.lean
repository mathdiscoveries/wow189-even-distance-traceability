/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Geodesic.M001
public import Wow189Traceability.Geodesic.M002
public import Wow189Traceability.Geodesic.M003
public import Wow189Traceability.Geodesic.M004
public import Wow189Traceability.Geodesic.M005
public import Wow189Traceability.Geodesic.M006
public import Wow189Traceability.Geodesic.M007
public import Wow189Traceability.Geodesic.M008

@[expose] public section

namespace Wow189Traceability.Geodesic.M009

/-! Hamiltonian paths rooted at an entry to a side of a cut. -/
namespace Wow189RootedSide
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M006.Wow189Cut

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


/-- An Ore side admits a spanning path starting at any prescribed vertex. -/
theorem rooted_side_of_ore (B : Finset V) {u : V} (hu : u ∈ B)
    (hd : ∀ a b : (B : Set V), a ≠ b → ¬ G.Adj a.val b.val →
      B.card ≤ (G.induce (B : Set V)).degree a + (G.induce (B : Set V)).degree b) :
    ∃ l : List V, (u :: l).Nodup ∧ (u :: l).IsChain G.Adj ∧
      ∀ w, w ∈ u :: l ↔ w ∈ B := by
  classical
  by_cases ht : 1 < B.card
  · obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp ht
    letI : Nontrivial (B : Set V) := ⟨⟨⟨a,ha⟩,⟨b,hb⟩,fun eq => hab (congrArg Subtype.val eq)⟩⟩
    let z : (B : Set V) := ⟨u,hu⟩
    obtain ⟨l,hp,hc⟩ := _root_.Wow189Traceability.Geodesic.M002.Wow189Ore.rooted_zero (G.induce (B : Set V)) z (by simpa using hd)
    have ch := _root_.Wow189Traceability.Geodesic.M002.Wow189Ore.chain_of_zero (G.induce (B : Set V)) z z l hc
    refine ⟨l.map Subtype.val, ?_, ?_, ?_⟩
    · exact (hp.nodup_iff.mpr Finset.univ.nodup_toList).map Subtype.val_injective
    · change ((z :: l).map Subtype.val).IsChain G.Adj
      rw [List.isChain_map]
      exact ch
    · intro w
      change w ∈ (z :: l).map Subtype.val ↔ _
      constructor
      · rintro hw
        obtain ⟨w,_,rfl⟩ := List.mem_map.mp hw
        exact w.property
      · intro hw
        exact List.mem_map.mpr ⟨⟨w,hw⟩,hp.mem_iff.mpr (by simp),rfl⟩
  · have one : B = {u} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hu)
      simpa using Nat.le_of_not_gt ht
    exact ⟨[],by simp,by simp,by simp [one]⟩

/-- Restriction to a side of a cut loses only the possible edge to the cut vertex. -/
theorem side_degree (B : Finset V) {v : V} (hB : Attached (G := G) v B)
    (x : (B : Set V)) :
    G.degree x.val ≤ (G.induce (B : Set V)).degree x + 1 := by
  classical
  have sub : G.neighborFinset x.val ⊆ insert v (G.neighborFinset x.val ∩ B) := by
    intro y hy
    rcases hB.2.2 _ x.property y ((G.mem_neighborFinset _ _).mp hy) with h | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hy,h⟩)
    · exact Finset.mem_insert_self _ _
  have inside := congrArg Finset.card (G.map_neighborFinset_induce (s := (B : Set V)) x)
  have eq : (G.neighborFinset x.val ∩ B).card = (G.induce (B : Set V)).degree x := by
    convert (show _ from inside.symm) using 1 <;> simp <;> congr 1 <;> exact Subsingleton.elim _ _
  have le := Finset.card_le_card sub
  have sz := Finset.card_insert_le v (G.neighborFinset x.val ∩ B)
  rw [G.card_neighborFinset_eq_degree] at le
  omega

end Wow189RootedSide

namespace Wow189RootedSide
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M006.Wow189Cut (Attached branch_entry)
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Join a clique side to a rooted spanning path on the other side of a cut. -/
theorem traceable_clique_ore_cut (h : G.Connected) {v : V} {A B : Finset V}
    (ha : v ∉ A) (hb : Attached (G := G) v B) (dis : Disjoint A B)
    (cover : ∀ w : V, w = v ∨ w ∈ A ∨ w ∈ B)
    (cl : (∀ x ∈ A, G.Adj v x) ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y))
    (ore : ∀ x y : (B : Set V), x ≠ y → ¬ G.Adj x.val y.val →
      B.card ≤ (G.induce (B : Set V)).degree x + (G.induce (B : Set V)).degree y) :
    ∃ x y : V, ∃ p : G.Walk x y, p.IsHamiltonian := by
  classical
  obtain ⟨u,hu,vu⟩ := branch_entry h hb
  obtain ⟨l,nd,ch,mem⟩ := rooted_side_of_ore B hu ore
  let route := A.toList ++ v :: u :: l
  have nda : A.toList.Nodup := A.nodup_toList
  have pathA : A.toList.Pairwise G.Adj := by
    apply nda.imp_of_mem
    intro x y hx hy ne
    exact cl.2 x (by simpa using hx) y (by simpa using hy) ne
  have chain : route.IsChain G.Adj := by
    apply List.isChain_append.mpr
    refine ⟨pathA.isChain,List.isChain_cons_cons.mpr ⟨vu,ch⟩,?_⟩
    intro x hx y hy
    have eq : v = y := by simpa using hy
    subst y
    exact (cl.1 x (by simpa using List.mem_of_mem_getLast? hx)).symm
  have nodup : route.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨nda,List.nodup_cons.mpr ⟨fun hv => hb.1 ((mem v).mp hv),nd⟩,?_⟩
    intro x hx y hy eq
    subst y
    rcases List.mem_cons.mp hy with rfl | hx'
    · exact ha (by simpa using hx)
    · exact Finset.disjoint_left.mp dis (by simpa using hx) ((mem x).mp hx')
  have ne : route ≠ [] := by simp [route]
  refine ⟨_,_,Walk.ofSupport route ne chain,?_⟩
  intro w
  rw [Walk.support_ofSupport]
  apply le_antisymm (List.nodup_iff_count_le_one.mp nodup w)
  apply List.count_pos_iff.mpr
  obtain e|e|e := cover w
  · simp [route,e]
  · exact List.mem_append_left _ (by simpa using e)
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ ((mem w).mpr e))
end Wow189RootedSide
