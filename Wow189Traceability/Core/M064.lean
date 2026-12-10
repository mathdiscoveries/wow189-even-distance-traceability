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
public import Wow189Traceability.Core.M056
public import Wow189Traceability.Core.M057
public import Wow189Traceability.Core.M058
public import Wow189Traceability.Core.M059
public import Wow189Traceability.Core.M060
public import Wow189Traceability.Core.M061
public import Wow189Traceability.Core.M062
public import Wow189Traceability.Core.M063

@[expose] public section

namespace Wow189Traceability.Core.M064

/-! Endpoint degree loss caused by two gates into an exterior three-vertex path. -/

namespace ExteriorEndpointLoss

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M052.ExteriorDepth
open _root_.Wow189Traceability.Core.M020.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*}

/-- An edge from the left endpoint across an exterior attachment must skip
at least the full exterior path. Otherwise traverse the exterior path, the
reversed prefix, the chord, and the suffix. -/
theorem endpoint_chord_gap (G : SimpleGraph α) {a b r y : α} (p : G.Walk a b)
    (hp : p.IsPath) (hm : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (q : G.Walk y r) (hq : q.IsPath) (outside : ∀ v ∈ q.support, v ∉ p.support)
    {i j : ℕ} (ij : i < j) (jl : j ≤ p.length) (gate : G.Adj r (p.getVert i))
    (chord : G.Adj a (p.getVert j)) : i + q.length + 2 ≤ j := by
  let w := (p.take i).reverse.append (.cons chord (p.drop j))
  have support : w.support = (p.take i).reverse.support ++ (p.drop j).support := by
    simp [w,Walk.support_append]
  have dis {z} (hz : z ∈ (p.take i).reverse.support) : z ∉ (p.drop j).support := by
    intro hd
    have ht : z ∈ (p.take i).support := by simpa using hz
    obtain ⟨k,e,_⟩ := Walk.mem_support_iff_exists_getVert.mp ht
    obtain ⟨l,f,le⟩ := Walk.mem_support_iff_exists_getVert.mp hd
    rw [Walk.take_getVert] at e
    rw [Walk.drop_getVert] at f
    rw [Walk.drop_length] at le
    have := path_getVert_inj G hp (by omega : min i k ≤ p.length)
      (by omega : j+l ≤ p.length) (e.trans f.symm)
    omega
  have path : w.IsPath := by
    rw [Walk.isPath_def,support,List.nodup_append]
    exact ⟨(hp.take i).reverse.support_nodup,(hp.drop j).support_nodup,
      fun x hx y hy e => dis hx (e ▸ hy)⟩
  have inside : w.support ⊆ p.support := by
    intro z hz
    rw [support] at hz
    rcases List.mem_append.mp hz with H | H
    · have ht : z ∈ (p.take i).support := by simpa using H
      rw [Walk.support_take] at ht
      exact List.mem_of_mem_take ht
    · rw [Walk.drop_support_eq_support_drop_min] at H
      exact List.mem_of_mem_drop H
  let l := q.append (.cons gate w)
  have lp : l.IsPath := by
    simp only [l,Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons,
      List.nodup_append]
    exact ⟨hq.support_nodup,path.support_nodup,fun z hz v hv eq => outside z hz (eq ▸ inside hv)⟩
  have bound := hm _ _ l lp
  simp only [l,w,Walk.length_append,Walk.length_reverse,Walk.length_cons,
    Walk.take_length,Walk.drop_length] at bound
  omega

variable [Fintype α] [DecidableEq α]

/-- Each gate and the next c path vertices are unavailable to the left
endpoint whenever the gate leads into an exterior path of order c and the
gate itself misses that endpoint. -/
theorem endpoint_degree_packing (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b r y : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (q : G.Walk y r) (hq : q.IsPath) (outside : ∀ v ∈ q.support, v ∉ p.support)
    {c : ℕ} (size : q.length+1 = c) (I : Finset ℕ)
    (margin : ∀ i ∈ I, 1 ≤ i ∧ i+c ≤ p.length)
    (spacing : ∀ i ∈ I, ∀ j ∈ I, i < j → i+c < j)
    (contacts : ∀ i ∈ I, G.Adj r (p.getVert i))
    (noend : ∀ i ∈ I, ¬G.Adj a (p.getVert i)) :
    G.degree a + I.card*(c+1) ≤ p.length := by
  classical
  let U := I.biUnion (fun i => Icc i (i+c))
  let T := insert 0 U
  have data {k} (hk : k ∈ U) : ∃ i ∈ I, i ≤ k ∧ k ≤ i+c := by
    simpa [U] using hk
  have bound {k} (hk : k ∈ T) : k ≤ p.length := by
    rcases mem_insert.mp hk with rfl | hk
    · omega
    obtain ⟨i,hi,_,h⟩ := data hk
    exact h.trans (margin i hi).2
  have block {k} (hk : k ∈ T) : ¬ G.Adj a (p.getVert k) := by
    intro edge
    have le := bound hk
    rcases mem_insert.mp hk with rfl | hk
    · simp at edge
    obtain ⟨i,hi,left,right⟩ := data hk
    by_cases eq : k = i
    · exact noend i hi (eq ▸ edge)
    have := endpoint_chord_gap G p hp hm q hq outside (by omega : i < k)
      le (contacts i hi) edge
    omega
  have uc : U.card = I.card*(c+1) := by
    rw [show U = I.biUnion (fun i => Icc i (i+c)) from rfl, card_biUnion]
    · have cc (i : ℕ) : (Icc i (i+c)).card = c+1 := by rw [Nat.card_Icc]; omega
      simp [cc]
    · intro i hi j hj neq
      apply Finset.disjoint_left.mpr
      intro k ki kj
      have := mem_Icc.mp ki
      have := mem_Icc.mp kj
      rcases lt_or_gt_of_ne neq with lt | gt
      · have := spacing i hi j hj lt; omega
      · have := spacing j hj i hi gt; omega
  have fresh : 0 ∉ U := by
    intro h
    obtain ⟨i,hi,le,_⟩ := data h
    have := (margin i hi).1
    omega
  have ds : Disjoint (G.neighborFinset a) (T.image p.getVert) := disjoint_left.mpr (by
    intro v adj hv
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
    exact block hk ((G.mem_neighborFinset _ _).mp adj))
  have sub : G.neighborFinset a ∪ T.image p.getVert ⊆ p.support.toFinset := by
    intro v hv
    apply List.mem_toFinset.mpr
    rcases mem_union.mp hv with h | h
    · exact adj_mem_support_of_longest_left G hp hm ((G.mem_neighborFinset _ _).mp h)
    · obtain ⟨k,_,rfl⟩ := mem_image.mp h
      exact p.getVert_mem_support k
  have inj : Set.InjOn p.getVert (T : Set ℕ) := fun _ hk _ hl eq =>
    path_getVert_inj G hp (bound hk) (bound hl) eq
  have cnt := card_le_card sub
  rw [card_union_of_disjoint ds,card_image_of_injOn inj,
    show T.card = U.card+1 from card_insert_of_notMem fresh,uc,G.card_neighborFinset_eq_degree,
    List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support] at cnt
  omega

end ExteriorEndpointLoss

#print axioms ExteriorEndpointLoss.endpoint_degree_packing
