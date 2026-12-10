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
public import Wow189Traceability.Core.M064
public import Wow189Traceability.Core.M065

@[expose] public section

namespace Wow189Traceability.Core.M066

/-! A universal exterior boundary and a long two-ended exterior detour
cannot coexist with a saturated even budget at a high path endpoint. -/

namespace ExteriorUniversalDetour

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M020.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M052.ExteriorDepth
open _root_.Wow189Traceability.Core.M057.BoundaryEvenCover
open _root_.Wow189Traceability.Core.M064.ExteriorEndpointLoss
open _root_.Wow189Traceability.Core.M065.ExteriorGateReservations

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If the boundary has k gates and the global even budget is 2k+1,
no longest path with a degree-2k-or-higher endpoint can miss a closed set
carrying a path of length at least k between two universal boundary vertices. -/
theorem no_saturated_universal_detour (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {a b r y : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (w : G.Walk u v), w.IsPath → w.length ≤ p.length)
    (C : Finset α) (out : ∀ v ∈ C, v ∉ p.support)
    (closed : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C)
    (q : G.Walk y r) (hq : q.IsPath) (inside : ∀ v ∈ q.support, v ∈ C)
    (exit : ∀ v ∈ C, ∀ s ∉ C, G.Adj v s → G.Adj r s)
    (both : ∀ s ∉ C, G.Adj r s → G.Adj y s)
    {k : ℕ} (two : 2 ≤ k) (many : ((G.neighborFinset r).filter (· ∉ C)).card = k)
    (length : k ≤ q.length) (cap : ∀ v, G.distEven v ≤ 2*k+1)
    (deg : 2*k ≤ G.degree a) : False := by
  classical
  have hr := inside r q.end_mem_support
  let I := (range (p.length+1)).filter fun i => G.Adj r (p.getVert i)
  have mem {i} : i ∈ I ↔ i ≤ p.length ∧ G.Adj r (p.getVert i) := by simp [I]
  have sc : I.image p.getVert = (G.neighborFinset r).filter (· ∉ C) := by
    ext s
    constructor
    · rintro hs
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem.mp hi).2,
        fun hc => out _ hc (p.getVert_mem_support i)⟩
    · intro hs
      obtain ⟨adj,nc⟩ := mem_filter.mp hs
      have rs := (G.mem_neighborFinset _ _).mp adj
      have ps : s ∈ p.support := by_contra fun off => nc (closed r hr s rs off)
      obtain ⟨i,rfl,le⟩ := Walk.mem_support_iff_exists_getVert.mp ps
      exact mem_image.mpr ⟨i,mem.mpr ⟨le,rs⟩,rfl⟩
  have inj : Set.InjOn p.getVert I := fun _ hi _ hj =>
    path_getVert_inj G hp (mem.mp hi).1 (mem.mp hj).1
  have ic : I.card = k := by rw [← card_image_of_injOn inj,sc,many]
  have off (v) (hv : v ∈ q.reverse.support) : v ∉ p.support :=
    out v (inside _ (by simpa using hv))
  have margin {i} (hi : i ∈ I) : q.length+1 ≤ i ∧ i+q.length+1 ≤ p.length := by
    simpa using rooted_exterior_path_margins G p hp hm q.reverse hq.reverse off
      (mem.mp hi).1 (mem.mp hi).2
  have spacing {i j} (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) : i+q.length+2 ≤ j := by
    have yc := both _ (fun hc => out _ hc (p.getVert_mem_support j)) (mem.mp hj).2
    simpa using exterior_path_length_le_contact_gap G p hp hm q.reverse hq.reverse off lt
      (mem.mp hj).1 (mem.mp hi).2.symm yc
  have cover {v} (vp : v ∈ p.support) (odd : ¬Even (G.dist r v)) :
      ∃ j ∈ I, Even (G.dist (p.getVert j) v) := by
    obtain ⟨s,nc,rs,ds⟩ := shortest_exit G h C hr (fun vc => out _ vc vp) exit
    have si : s ∈ I.image p.getVert := sc.symm ▸ mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr rs,nc⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp si
    rw [ds,Nat.even_add_one] at odd
    exact ⟨j,hj,Classical.not_not.mp odd⟩
  obtain ⟨upper,miss⟩ := reserve_at_every_gate G p hp (out r hr) I
    (fun i hi => by have := margin hi; omega)
    (fun i hi j hj lt => by have := spacing hi hj lt; omega)
    (fun n le => ⟨fun e => mem.mpr ⟨le,e⟩,fun m => (mem.mp m).2⟩)
    (fun v => ic.symm ▸ cap v) (fun _ vp odd _ => cover vp odd)
  have lower := endpoint_degree_packing G p hp hm q hq (fun v hv => out v (inside v hv))
    rfl I (fun i hi => by have := margin hi; omega)
    (fun i hi j hj lt => by have := spacing hi hj lt; omega)
    (fun i hi => (mem.mp hi).2) miss
  rw [ic] at upper lower
  have prod := Nat.mul_le_mul_left k (show k+2 ≤ (q.length+1)+1 by omega)
  nlinarith only [upper,lower,deg,prod]

end ExteriorUniversalDetour

#print axioms ExteriorUniversalDetour.no_saturated_universal_detour
