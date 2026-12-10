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

@[expose] public section

namespace Wow189Traceability.Core.M021

/-! A missed component with an edge needs two nonconsecutive interior attachment points. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M017.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M020.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Any longest path of length at most five dominates under the even-distance bound. -/
theorem dominates_of_longest_length_le_five (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hl : p.length ≤ 5) {z w : α} (hz : z ∉ p.support) (hzw : G.Adj z w) :
    w ∈ p.support := by
  classical
  by_contra hw
  let D : Set α := {v | v ∉ p.support}
  let H := G.induce D
  let zz : D := ⟨z,hz⟩
  let C := Finset.univ.filter fun v : α => ∃ hv : v ∈ D, H.Reachable zz ⟨v,hv⟩
  have hmem {v : α} : v ∈ C ↔ ∃ hv : v ∈ D, H.Reachable zz ⟨v,hv⟩ := by simp [C]
  have hzc : z ∈ C := hmem.mpr ⟨hz,SimpleGraph.Reachable.refl _⟩
  have hout : ∀ v ∈ C, v ∉ p.support := fun _ hv => (hmem.mp hv).choose
  have hcl : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C := by
    intro v hv t hvt ht
    obtain ⟨hv',hr⟩ := hmem.mp hv
    exact hmem.mpr ⟨ht,hr.trans (show H.Adj ⟨v,hv'⟩ ⟨t,ht⟩ from hvt).reachable⟩
  have hside : ∀ v ∈ C, ∃ t, G.Adj v t ∧ t ∉ p.support := by
    intro v hv
    by_cases e : v = z
    · exact e ▸ ⟨w,hzw,hw⟩
    obtain ⟨hv',hr⟩ := hmem.mp hv
    obtain ⟨q⟩ := hr.symm
    have hstep : ∀ (u t : D), H.Walk u t → u ≠ t → ∃ c : D, H.Adj u c := by
      intro u t walk diff
      cases walk with
      | nil => exact (diff rfl).elim
      | cons hadj _ => exact ⟨_,hadj⟩
    obtain ⟨t,ht⟩ := hstep _ _ q (fun he => e (congrArg Subtype.val he))
    exact ⟨t.val,ht,t.property⟩
  have hpos {v : α} (hv : v ∈ C) {i : ℕ} (hi : i ≤ p.length)
      (hvx : G.Adj v (p.getVert i)) : 2 ≤ i ∧ i+2 ≤ p.length := by
    obtain ⟨t,hvt,ht⟩ := hside v hv
    exact two_vertices_to_each_end_of_missed_edge G p hp hm (hout v hv) ht hvt hi hvx
  by_cases htwo : ∃ v ∈ C, G.Adj v (p.getVert 2)
  · obtain ⟨v,hv,hv2⟩ := htwo
    apply no_single_attachment_off_path_component G h hσ p hp hm C ⟨z,hzc⟩ hout hcl
      (p.getVert 2) (p.getVert_mem_support 2)
    intro t ht s hs hts
    obtain ⟨i,he,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hs
    subst s
    have hbounds := hpos ht hi hts
    by_cases e : i = 2
    · rw [e]
    have hi3 : i = 3 := by omega
    subst i
    obtain ⟨hv',hvr⟩ := hmem.mp hv
    obtain ⟨ht',htr⟩ := hmem.mp ht
    obtain ⟨q,hq⟩ := (hvr.symm.trans htr).exists_isPath
    let emb := SimpleGraph.Embedding.induce (G := G) D
    let r := q.map emb.toHom
    have hr : r.IsPath := hq.map emb.injective
    have hro : ∀ u ∈ r.support, u ∉ p.support := by
      intro u hu
      rw [Walk.support_map] at hu
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hu
      exact c.property
    have hgap := exterior_path_length_le_contact_gap G p hp hm r hr hro
      (by decide : 2 < 3) hi hv2.symm hts
    omega
  · apply no_single_attachment_off_path_component G h hσ p hp hm C ⟨z,hzc⟩ hout hcl
      (p.getVert 3) (p.getVert_mem_support 3)
    intro v hv s hs hvs
    obtain ⟨i,he,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hs
    subst s
    have hi' := hpos hv hi hvs
    have hne : i ≠ 2 := fun e => htwo ⟨v,hv,e ▸ hvs⟩
    rw [show i = 3 by omega]

end WrittenOnTheWallII.GraphConjecture189
