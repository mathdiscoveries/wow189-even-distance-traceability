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

@[expose] public section

namespace Wow189Traceability.Core.M047

/-! A chord crossing a contact in the path with a unique omission. -/

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189

namespace ContactChords

/-- There is a chord whose ends avoid the omitted vertex and which crosses one of its
contacts along the longest path. -/
theorem exists_chord_across_unique_omission_contact
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support) :
    ∃ i k j : ℕ, i < k ∧ k < j ∧ j ≤ p.length ∧ G.Adj z (p.getVert k) ∧
      ¬ G.Adj z (p.getVert i) ∧ ¬ G.Adj z (p.getVert j) ∧ G.Adj (p.getVert i) (p.getVert j) := by
  classical
  by_contra no
  let L := p.length
  let V := p.getVert
  let I := (range (L+1)).filter fun i => G.Adj z (V i)
  let J := insert 0 (I.image Nat.succ)
  have index {i} : i ∈ I ↔ i ≤ L ∧ G.Adj z (V i) := by simp [I]
  have cover : I.image V = G.neighborFinset z := by
    ext w
    constructor
    · rintro hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      exact (G.mem_neighborFinset _ _).mpr (index.mp hi).2
    · intro hw
      have zw := (G.mem_neighborFinset _ _).mp hw
      obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp (hall w zw.ne.symm)
      exact mem_image.mpr ⟨i,index.mpr ⟨hi,zw⟩,rfl⟩
  have icard : I.card = G.degree z := by
    rw [← G.card_neighborFinset_eq_degree,← cover,card_image_of_injOn]
    exact fun i hi j hj eq => path_getVert_inj G hp (index.mp hi).1 (index.mp hj).1 eq
  have jcard : J.card = G.degree z + 1 := by
    simp [J,card_image_of_injective _ Nat.succ_injective,icard]
  have last {i} (hi : i ∈ I) : i < L := by
    obtain ⟨il,zi⟩ := index.mp hi
    by_contra! hle
    have eq : i = L := by omega
    rw [eq] at zi
    have edge : G.Adj z b := by simpa [L,V] using zi
    exact hz (adj_mem_support_of_longest_right G hp hm edge.symm)
  have start {k} (hk : k ∈ J) : k ≤ L ∧ ¬ G.Adj z (V k) := by
    rcases mem_insert.mp hk with rfl | hk
    · exact ⟨Nat.zero_le _,fun e => hz (adj_mem_support_of_longest_left G hp hm
        (show G.Adj a z by simpa [V] using e.symm))⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact ⟨last hi,fun e => no_consecutive_contacts G p hp hm hz (last hi) ⟨(index.mp hi).2,e⟩⟩
  let D (k : ℕ) := ((range (L+1)).filter fun i =>
    k ≤ i ∧ ∀ t, k ≤ t → t ≤ i → ¬ G.Adj z (V t)).image V
  have memD {k v} : v ∈ D k ↔ ∃ i, i ≤ L ∧ k ≤ i ∧
      (∀ t, k ≤ t → t ≤ i → ¬ G.Adj z (V t)) ∧ V i = v := by
    simp [D, and_assoc]
  have own {k} (hk : k ∈ J) : V k ∈ D k :=
    memD.mpr ⟨k,(start hk).1,le_rfl,fun t h1 h2 => (le_antisymm h1 h2) ▸ (start hk).2,rfl⟩
  have barrier {i k} (lt : i < k) (hk : k ∈ J) :
      ∃ t, i ≤ t ∧ t < k ∧ G.Adj z (V t) := by
    rcases mem_insert.mp hk with eq | hk
    · omega
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
      exact ⟨t,by omega,by omega,(index.mp ht).2⟩
  have ordered {k l} (kl : k < l) (hl : l ∈ J) : Disjoint (D k) (D l) := by
    apply Finset.disjoint_left.mpr
    intro v hav hbv
    obtain ⟨i,hi,ki,avoid,rfl⟩ := memD.mp hav
    obtain ⟨j,hj,lj,_,eq⟩ := memD.mp hbv
    have ji := path_getVert_inj G hp hj hi eq
    obtain ⟨t,kt,tl,zt⟩ := barrier kl hl
    exact avoid t kt (by omega) zt
  have sep {k l} (hk : k ∈ J) (hl : l ∈ J) (ne : k ≠ l) : Disjoint (D k) (D l) :=
    (lt_or_gt_of_ne ne).elim (fun h => ordered h hl) (fun h => (ordered h hk).symm)
  let B := J.image D
  have bc : B.card = J.card := by
    apply card_image_of_injOn
    intro k hk l hl eq
    by_contra ne
    exact disjoint_left.mp (sep hk hl ne) (own hk) (eq ▸ own hk)
  have limit := _root_.Wow189Traceability.Core.M046.OmissionBlocks.closed_blocks_le_degree_of_unique_omission G h hσ p hp hm hz hall B
  have cnt : B.card ≤ G.degree z := by
    apply limit
    · intro C hc
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
      exact ⟨V k,own hk⟩
    · intro C hc F hf ne
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hf
      exact sep hk hl (fun eq => ne (congrArg D eq))
    · intro C hc v hv
      obtain ⟨k,_,rfl⟩ := mem_image.mp hc
      obtain ⟨i,hi,ki,avoid,rfl⟩ := memD.mp hv
      exact ⟨fun eq => hz (eq ▸ p.getVert_mem_support i),avoid i ki le_rfl⟩
    · intro C hc v hv w vw
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
      obtain ⟨i,hi,ki,avoid,rfl⟩ := memD.mp hv
      by_cases zw : G.Adj z w
      · exact Or.inr zw
      left
      have wz : w ≠ z := fun eq => avoid i ki le_rfl (eq ▸ vw.symm)
      obtain ⟨j,rfl,hj⟩ := Walk.mem_support_iff_exists_getVert.mp (hall w wz)
      have kj : k ≤ j := by
        by_contra! jk
        obtain ⟨t,jt,tk,zt⟩ := barrier jk hk
        have jnt : j ≠ t := fun eq => zw (eq ▸ zt)
        exact no ⟨j,t,i,by omega,by omega,hi,zt,zw,avoid i ki le_rfl,vw.symm⟩
      apply memD.mpr
      refine ⟨j,hj,kj,?_,rfl⟩
      intro t kt tj zt
      have it : i < t := by by_contra! ti; exact avoid t kt ti zt
      have ntj : t ≠ j := fun eq => zw (eq ▸ zt)
      exact no ⟨i,t,j,it,by omega,hj,zt,avoid i ki le_rfl,zw,vw⟩
  omega

end ContactChords
