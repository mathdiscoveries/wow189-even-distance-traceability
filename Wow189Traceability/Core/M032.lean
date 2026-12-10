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

@[expose] public section

namespace Wow189Traceability.Core.M032

/-! Short cycles at attachments of missed components. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M016.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M026.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M028.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M030.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- A missed component of order at least three has a path attachment of
degree at least the second-smallest degree on an internal triangle or square. -/
theorem exists_short_cycle_at_high_attachment (G : SimpleGraph α) [DecidableRel G.Adj]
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
      ((∃ x ∈ C, ∃ t ∈ C, G.Adj r x ∧ G.Adj x t ∧ G.Adj r t) ∨
       ∃ t ∈ C, t ≠ r ∧ ∃ x ∈ C, ∃ y ∈ C,
         G.Adj r x ∧ G.Adj x t ∧ G.Adj r y ∧ G.Adj y t ∧ x ≠ y) := by
  classical
  let H := G.induce (C : Set α)
  have hreach {x y : α} (q : G.Walk x y) (stay : ∀ k ∈ q.support, k ∈ C) :
      H.Reachable ⟨x,stay _ q.start_mem_support⟩ ⟨y,stay _ q.end_mem_support⟩ := by
    induction q with
    | nil => exact Reachable.rfl
    | @cons u v y hadj q ih =>
      have edge : H.Adj ⟨u,stay _ (by simp)⟩ ⟨v,stay _ (List.mem_cons_of_mem _ q.start_mem_support)⟩ := hadj
      exact edge.reachable.trans
        (ih (fun k hk => stay _ (List.mem_cons_of_mem _ hk)))
  have root (x : C) : H.Reachable ⟨z,hz⟩ x := by
    obtain ⟨q,hq⟩ := hconn x x.property
    exact hreach q hq
  let _ : Nonempty (C : Set α) := ⟨⟨z,hz⟩⟩
  have hH : H.Connected := ⟨fun x y => (root x).symm.trans (root y)⟩
  have low {w r : α} (hw : w ∈ C) (hr : r ∈ C) (hwr : G.Adj w r)
      (leaf : ∀ x ∈ C, G.Adj w x → x = r) : G.degree w < G.secondSmallestDegree := by
    apply exterior_component_leaf_degree_lt_second G h hσ hs p hp hm C hc hout hcl hH ⟨w,hw⟩
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    exact ⟨⟨r,hr⟩, hwr, fun x hx => Subtype.ext (leaf x x.property hx)⟩
  by_contra hn
  have hasLeaf (r : α) (hr : r ∈ C) (high : G.secondSmallestDegree ≤ G.degree r)
      (hatt : ∃ t ∈ p.support, G.Adj r t) :
      ∃ w ∈ C, G.Adj r w ∧ ∀ x ∈ C, G.Adj w x → x = r := by
    apply leaf_next_to_high_contact_of_no_short_cycle G h hσ p hp hm C hout hcl hr high hatt
    · intro x hx t ht hrx hxt hrt
      exact hn ⟨r,hr,high,hatt,Or.inl ⟨x,hx,t,ht,hrx,hxt,hrt⟩⟩
    · intro t ht htr x hx y hy hrx hxt hry hyt
      by_contra hxy
      exact hn ⟨r,hr,high,hatt,Or.inr ⟨t,ht,htr,x,hx,y,hy,hrx,hxt,hry,hyt,hxy⟩⟩
  obtain ⟨r,hr,high,hatt⟩ := exists_high_attachment_in_exterior_component
    G h hσ p hp hm C hz hv hzv hout hcl hconn
  obtain ⟨w,hw,hrw,leaf⟩ := hasLeaf r hr high hatt
  have hlow := low hw hr hrw.symm leaf
  have otherHigh {u : α} (hne : u ≠ w) : G.secondSmallestDegree ≤ G.degree u := by
    have := secondSmallestDegree_le_max_degree G hne
    omega
  have another : ∃ u ∈ C, G.Adj r u ∧ u ≠ w := by
    by_contra! hall
    exact high.not_gt (low hr hw hrw hall)
  obtain ⟨u,hu,hru,huw⟩ := another
  apply no_boundary_confined_to_leaf_edge G h hσ p hp hm C hr hw hu hru huw hlow hout hcl leaf
  intro x hx t ht hxt
  by_cases hxw : x = w
  · exact Or.inr hxw
  obtain ⟨s,hsc,hxs,hsleaf⟩ := hasLeaf x hx (otherHigh hxw) ⟨t,ht,hxt⟩
  have hsw : s = w := by
    by_contra hne
    exact (otherHigh hne).not_gt (low hsc hx hxs.symm hsleaf)
  subst s
  exact Or.inl (leaf x hx hxs.symm)

end WrittenOnTheWallII.GraphConjecture189
