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
public import Wow189Traceability.Core.M039
public import Wow189Traceability.Core.M040
public import Wow189Traceability.Core.M041
public import Wow189Traceability.Core.M042
public import Wow189Traceability.Core.M043
public import Wow189Traceability.Core.M044
public import Wow189Traceability.Core.M045
public import Wow189Traceability.Core.M046
public import Wow189Traceability.Core.M047
public import Wow189Traceability.Core.M048
public import Wow189Traceability.Core.M049
public import Wow189Traceability.Core.M050
public import Wow189Traceability.Core.M051
public import Wow189Traceability.Core.M052
public import Wow189Traceability.Core.M053
public import Wow189Traceability.Core.M054
public import Wow189Traceability.Core.M055

@[expose] public section

namespace Wow189Traceability.Core.M056

/-! A missing-edge versus unique-omission order bound for a longest path. -/

namespace DetourDeficit
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M027.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M029.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M050.UniqueOmissionNoBalance
open _root_.Wow189Traceability.Core.M054.CriticalExterior

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- A nonspanning longest path either misses a single low-degree vertex
or misses at least one more than half the second-smallest degree rounded up. -/
theorem longest_path_deficit (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (bound : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hs : 2 ≤ G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hn : ¬p.IsHamiltonian) :
    (∃ z, z ∉ p.support ∧ (∀ v, v ≠ z → v ∈ p.support) ∧
      2 * G.degree z ≤ G.secondSmallestDegree ∧
      2 * G.secondSmallestDegree + G.degree z + 2 ≤ Fintype.card α) ∨
    p.length + 2 + (G.secondSmallestDegree + 1) / 2 ≤ Fintype.card α := by
  classical
  let C := univ \ p.support.toFinset
  have mem (v : α) : v ∈ C ↔ v ∉ p.support := by simp [C]
  by_cases edge : ∃ z ∈ C, ∃ w ∈ C, G.Adj z w
  · obtain ⟨z,hz,w,hw,zw⟩ := edge
    have size := missed_component_order G h bound hs p hp hm C hz hw zw
      (fun v hv => (mem v).mp hv) (fun _ _ t _ ht => (mem t).mpr ht)
    have count := card_sdiff_add_card_eq_card (subset_univ p.support.toFinset)
    change C.card + p.support.toFinset.card = (univ : Finset α).card at count
    rw [card_univ,List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support] at count
    exact Or.inr (by omega)
  obtain ⟨z,hz⟩ : ∃ z, z ∉ p.support := by
    by_contra! all
    exact hn (hp.isHamiltonian_of_mem all)
  have low {v : α} (hv : v ∉ p.support) : G.degree v < G.secondSmallestDegree := by
    have iso (w) (vw : G.Adj v w) : w ∈ p.support := by
      by_contra hw
      exact edge ⟨v,(mem v).mpr hv,w,(mem w).mpr hw,vw⟩
    have := distEven_ge_degree_add_two_of_isolated_outside_longest_path G h p hp hm v hv iso
    have := bound v
    omega
  have only (v : α) (ne : v ≠ z) : v ∈ p.support := by
    by_contra hv
    have := secondSmallestDegree_le_max_degree G ne
    have := low hv
    have := low hz
    omega
  have lower := unique_omission_degree_gap G h bound p hp hm hz only
  have card := card_eq_length_add_two_of_single_omission G p hp hz only
  exact Or.inl ⟨z,hz,only,twice_degree_le_second_of_unique_omission G h bound p hp hm hz only,by omega⟩

end DetourDeficit
