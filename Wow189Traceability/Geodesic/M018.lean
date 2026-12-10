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
public import Wow189Traceability.Geodesic.M009
public import Wow189Traceability.Geodesic.M011
public import Wow189Traceability.Geodesic.M012
public import Wow189Traceability.Geodesic.M013
public import Wow189Traceability.Geodesic.M014
public import Wow189Traceability.Geodesic.M015
public import Wow189Traceability.Geodesic.M016
public import Wow189Traceability.Geodesic.M017

@[expose] public section

namespace Wow189Traceability.Geodesic.M018

/-! Rooted paths across a clique and two distinguished vertices. -/
namespace Wow189CliqueRoute
open SimpleGraph
variable {U : Type*} [Fintype U] [DecidableEq U]

theorem rooted_route (H : SimpleGraph U) (z x : U) (zx : z ≠ x) (K : Finset U)
    (mem : ∀ a, a ∈ K ↔ a ≠ z ∧ a ≠ x)
    (cl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b)
    (contacts :
      (H.Adj z x ∧ ∃ u ∈ K, H.Adj x u) ∨
      (∃ u ∈ K, ∃ w ∈ K, u ≠ w ∧ H.Adj z u ∧ H.Adj x w) ∨
      (∃ u, K = {u} ∧ H.Adj z u ∧ H.Adj x u)) :
    ∃ l : List U, (z :: l).Perm Finset.univ.toList ∧ (z :: l).IsChain H.Adj := by
  classical
  have chain (l : List U) (nd : l.Nodup) (sub : ∀ a ∈ l, a ∈ K) : l.IsChain H.Adj :=
    (nd.imp_of_mem fun ha hb ne => cl _ (sub _ ha) _ (sub _ hb) ne).isChain
  have perm (l : List U) (nd : l.Nodup) (all : ∀ a, a ∈ l) : l.Perm Finset.univ.toList :=
    (List.perm_ext_iff_of_nodup nd Finset.univ.nodup_toList).mpr (by simpa using all)
  have zn : z ∉ K := fun hz => ((mem _).mp hz).1 rfl
  have xn : x ∉ K := fun hx => ((mem _).mp hx).2 rfl
  rcases contacts with ⟨e,u,uk,xu⟩ | ⟨u,uk,w,wk,uw,zu,xw⟩ | ⟨u,ku,zu,xu⟩
  · let mid := (K.erase u).toList
    have hm (a : U) : a ∈ mid ↔ a ≠ u ∧ a ∈ K := by simp [mid]
    have und := (mem u).mp uk
    have nd : (z :: x :: u :: mid).Nodup := by simp [mid,zx,und.1.symm,und.2.symm,zn,xn,Finset.nodup_toList]
    refine ⟨_, perm _ nd (by intro a; simp only [List.mem_cons, hm, mem]; tauto),?_⟩
    exact List.isChain_cons_cons.mpr ⟨e,List.isChain_cons_cons.mpr ⟨xu,
      chain _ (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2 (by
        intro a ha; rcases List.mem_cons.mp ha with rfl | h; exact uk; exact ((hm _).mp h).2)⟩⟩
  · let mid := ((K.erase u).erase w).toList
    have hm (a : U) : a ∈ mid ↔ a ≠ w ∧ a ≠ u ∧ a ∈ K := by simp [mid]
    have hu := (mem u).mp uk
    have hw := (mem w).mp wk
    have ndm : mid.Nodup := Finset.nodup_toList _
    have ndK : (u :: (mid ++ [w])).Nodup := by
      simp [List.nodup_append, hm, uw, ndm]
      exact fun _ aw _ _ => aw
    have ch := chain _ ndK (by
      intro a ha; simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,hm] at ha
      rcases ha with rfl | hm | rfl; exact uk; exact hm.2.2; exact wk)
    have nt : (z :: u :: (mid ++ [w,x])).Nodup := by
      simp [List.nodup_append, hm, zx, hu.1.symm, hu.2, hw.1.symm, hw.2, uw, ndm, zn]
      exact fun a aw _ ak => ⟨aw,((mem a).mp ak).2⟩
    refine ⟨_,perm _ nt (by intro a; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hm, mem]; tauto),?_⟩
    exact List.isChain_cons_cons.mpr ⟨zu,List.isChain_cons_append_cons_cons.mpr ⟨ch,xw.symm,by simp⟩⟩
  · have uk : u ∈ K := ku ▸ Finset.mem_singleton_self _
    have hu := (mem u).mp uk
    refine ⟨[u,x],perm _ (by simp [zx,hu.1.symm,hu.2]) ?_,by simp [zu,xu.symm]⟩
    intro a
    by_cases az : a = z <;> by_cases ax : a = x <;> simp [az,ax]
    simpa [ku] using (mem a).mpr ⟨az,ax⟩

end Wow189CliqueRoute
