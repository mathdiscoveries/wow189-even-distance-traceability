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

@[expose] public section

namespace Wow189Traceability.Core.M025

/-! An exterior component of a longest path cannot consist of a single edge. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M014.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M017.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M022.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Both ends of an isolated exterior edge must have on-path neighbors.
Distinct attachment points are impossible, while a common unique attachment
would separate the entire edge from the path. -/
theorem no_isolated_exterior_edge (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    (hzout : ∀ t, G.Adj z t → t ∉ p.support → t = w)
    (hwout : ∀ t, G.Adj w t → t ∉ p.support → t = z) : False := by
  classical
  have contact {u v : α} (hu : u ∉ p.support)
      (huo : ∀ t, G.Adj u t → t ∉ p.support → t = v) : ∃ s ∈ p.support, G.Adj u s := by
    by_contra! hnone
    have sub : G.neighborFinset u ⊆ {v} := by
      intro t ht
      have hut := (G.mem_neighborFinset _ _).mp ht
      exact Finset.mem_singleton.mpr (huo t hut (fun ht => hnone t ht hut))
    have hlo := two_le_degree_of_missed_vertex G h hσ p hp hm hu
    have hc := Finset.card_le_card sub
    rw [G.card_neighborFinset_eq_degree,Finset.card_singleton] at hc
    omega
  obtain ⟨s,hs,hzs⟩ := contact hz hzout
  obtain ⟨t,ht,hwt⟩ := contact hw hwout
  have equal {u v : α} (hu : u ∈ p.support) (hv : v ∈ p.support)
      (hzu : G.Adj z u) (hwv : G.Adj w v) : u = v := by
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    obtain ⟨j,rfl,hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    rcases lt_trichotomy i j with hij | e | hji
    · exact (no_two_attachments_of_isolated_edge G h hσ p hp hm hz hw hzw hij hj hzu hwv hzout hwout).elim
    · rw [e]
    · exact (no_two_attachments_of_isolated_edge G h hσ p hp hm hw hz hzw.symm hji hi hwv hzu hwout hzout).elim
  have hts := equal hs ht hzs hwt
  apply no_single_attachment_off_path_component G h hσ p hp hm {z,w} ⟨z,by simp⟩
    (by simpa using And.intro hz hw) _ s hs
  · intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact (equal hv ht huv hwt).trans hts.symm
    · obtain rfl := Finset.mem_singleton.mp hu
      exact (equal hs hv hzs huv).symm
  · intro u hu v huv hv
    rcases Finset.mem_insert.mp hu with rfl | hu
    · simp [hzout _ huv hv]
    · obtain rfl := Finset.mem_singleton.mp hu
      simp [hwout _ huv hv]

end WrittenOnTheWallII.GraphConjecture189
