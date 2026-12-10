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

@[expose] public section

namespace Wow189Traceability.Core.M016

/-! Leaves of off-path components with at least three vertices. -/
namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M009.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- A leaf in an exterior component of order at least three has degree below σ
in the full graph whenever σ is at least two. -/
theorem exterior_component_leaf_degree_lt_second
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, distEven G v ≤ 1 + secondSmallestDegree G) (hs : 2 ≤ secondSmallestDegree G)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (C : Finset α) (hc : 3 ≤ C.card) (hout : ∀ v ∈ C, v ∉ p.support)
    (hcl : ∀ v ∈ C, ∀ y, G.Adj v y → y ∉ p.support → y ∈ C)
    (hcon : (G.induce (C : Set α)).Connected) (z : C)
    (hdeg : (G.induce (C : Set α)).degree z = 1) : G.degree z.val < secondSmallestDegree G := by
  classical
  let H := G.induce (C : Set α)
  obtain ⟨u,hzu,hu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hGzu : G.Adj z.val u.val := hzu
  have hOnly : ∀ y, G.Adj z.val y → y ∉ p.support → y = u.val := by
    intro y hzy hy
    let t : C := ⟨y,hcl _ z.property _ hzy hy⟩
    exact congrArg Subtype.val (hu t hzy)
  have hsmall : ((G.neighborFinset z.val).filter (· ∉ p.support)).card ≤ 1 := by
    have hsub : (G.neighborFinset z.val).filter (· ∉ p.support) ⊆ {u.val} := by
      intro y hy
      exact Finset.mem_singleton.mpr (hOnly y ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hy).1)
        (Finset.mem_filter.mp hy).2)
    simpa using Finset.card_le_card hsub
  by_contra! hhigh
  have hatt : ∃ y ∈ p.support, G.Adj z.val y := by
    by_contra! hn
    have he : (G.neighborFinset z.val).filter (· ∉ p.support) = G.neighborFinset z.val := by
      ext y; simp only [Finset.mem_filter,SimpleGraph.mem_neighborFinset]
      exact ⟨And.left,fun H => ⟨H,fun hy => hn y hy H⟩⟩
    rw [he,G.card_neighborFinset_eq_degree] at hsmall
    omega
  have hx : ∃ t : C, t ∉ [z,u] := by
    by_contra! hall
    have hsub : (Finset.univ : Finset C) ⊆ {z,u} := by
      intro v _; simpa using hall v
    have hcnt := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_coe] at hcnt
    have := Finset.card_insert_le z ({u} : Finset C)
    simp only [Finset.card_singleton] at this
    omega
  obtain ⟨t,ht⟩ := hx
  obtain ⟨s,v,hs',hv,hsv⟩ := exists_adj_mem_notMem_of_connected H hcon [z,u] (by simp : z ∈ [z,u]) ht
  have hvz : v ≠ z := fun e => hv (by simp [e])
  have hvu : v ≠ u := fun e => hv (by simp [e])
  have huv : H.Adj u v := by
    simp at hs'
    rcases hs' with rfl | rfl
    · exact (hvu (hu v hsv)).elim
    · exact hsv
  have hne : z.val ≠ v.val := fun e => hvz (Subtype.ext e.symm)
  have hev : Even (G.dist z.val v.val) := even_of_two_step_nonedge G hGzu huv hne
    (fun e => hvu (Subtype.ext (hOnly _ e (hout _ v.property))))
  let E := Finset.univ.filter (fun y => y ∉ p.support ∧ Even (G.dist z.val y))
  have htwo : 1 < E.card := Finset.one_lt_card.mpr
    ⟨z.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hout _ z.property,by simp⟩,
     v.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hout _ v.property,hev⟩,hne⟩
  have hbound := exterior_even_le_exterior_neighbors G h hσ p hp hm (hout _ z.property) hatt hhigh
  exact (Nat.not_lt_of_ge (hbound.trans hsmall)) htwo

/-- In particular an exterior component of order at least three cannot be a tree. -/
theorem no_tree_exterior_component_of_second_ge_two
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, distEven G v ≤ 1 + secondSmallestDegree G) (hs : 2 ≤ secondSmallestDegree G)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (C : Finset α) (hc : 3 ≤ C.card) (hout : ∀ v ∈ C, v ∉ p.support)
    (hcl : ∀ v ∈ C, ∀ y, G.Adj v y → y ∉ p.support → y ∈ C) :
    ¬ (G.induce (C : Set α)).IsTree := by
  classical
  intro htree
  have : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  obtain ⟨u,v,hne,hu,hv⟩ := htree.exists_ne_and_degree_eq_one
  have h₁ := exterior_component_leaf_degree_lt_second G h hσ hs p hp hm C hc hout hcl htree.connected u hu
  have h₂ := exterior_component_leaf_degree_lt_second G h hσ hs p hp hm C hc hout hcl htree.connected v hv
  have := secondSmallestDegree_le_max_degree G (show u.val ≠ v.val from fun eq => hne (Subtype.ext eq))
  omega

end WrittenOnTheWallII.GraphConjecture189
