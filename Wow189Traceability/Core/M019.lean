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

@[expose] public section

namespace Wow189Traceability.Core.M019

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- In a graph without a four-cycle, the distance-two branches through
distinct neighbors are disjoint. At most one edge per branch stays in
the root's neighborhood (it would otherwise give two common neighbors). -/
theorem four_cycle_free_branch_bound (G : SimpleGraph α) [DecidableRel G.Adj]
    (hfour : ∀ x y : α, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1)
    (r : α) (S : Finset α) (hs : S ⊆ G.neighborFinset r)
    (k : ℕ) (hk : ∀ x ∈ S, k + 2 ≤ G.degree x) :
    1 + S.card * k ≤ G.distEven r := by
  classical
  let E := Finset.univ.filter fun v : α => Even (G.dist r v)
  let B := fun x => (G.neighborFinset x \ G.neighborFinset r).erase r
  have size : ∀ x ∈ S, k ≤ (B x).card := by
    intro x hx
    have hrx := (G.mem_neighborFinset _ _).mp (hs hx)
    have hi := hfour x r hrx.ne.symm
    have he := Finset.card_sdiff_add_card_inter (G.neighborFinset x) (G.neighborFinset r)
    have hrmem : r ∈ G.neighborFinset x \ G.neighborFinset r := by simp [hrx.symm]
    rw [G.card_neighborFinset_eq_degree] at he
    have hl := hk x hx
    simp only [B,Finset.card_erase_of_mem hrmem]
    omega
  have dis : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (B x) (B y) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro v hvx hvy
    have hrx := (G.mem_neighborFinset _ _).mp (hs hx)
    have hry := (G.mem_neighborFinset _ _).mp (hs hy)
    have hin : ({v,r} : Finset α) ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp hvx).2).1,
          (Finset.mem_sdiff.mp (Finset.mem_erase.mp hvy).2).1⟩
      · obtain rfl := Finset.mem_singleton.mp hw
        simp [hrx.symm,hry.symm]
    have hc := (Finset.card_le_card hin).trans (hfour x y hxy)
    have hvr : v ≠ r := (Finset.mem_erase.mp hvx).1
    simp [hvr] at hc
  have sub : insert r (S.biUnion B) ⊆ E := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp [E]
    obtain ⟨x,hx,hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hvr,hv⟩ := Finset.mem_erase.mp hv
    obtain ⟨hxv,hn⟩ := Finset.mem_sdiff.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      even_of_two_step_nonedge G ((G.mem_neighborFinset _ _).mp (hs hx))
        ((G.mem_neighborFinset _ _).mp hxv) hvr.symm
        (fun h => hn ((G.mem_neighborFinset _ _).mpr h))⟩
  have hnr : r ∉ S.biUnion B := by simp [B]
  have hc := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hnr, Finset.card_biUnion] at hc
  · have hsum := Finset.sum_le_sum size
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    have he : E.card = G.distEven r := rfl
    omega
  · exact fun x hx y hy hxy => dis x hx y hy hxy

/-- The conjecture's even-distance hypothesis forces second-smallest degree
at most three in every four-cycle-free graph. -/
theorem second_le_three_of_four_cycle_free (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hfour : ∀ x y : α, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1) :
    G.secondSmallestDegree ≤ 3 := by
  classical
  by_contra! hbig
  obtain ⟨z,_,hmin,r,hr,hd⟩ := exists_min_vertex_and_secondSmallestDegree G
  let S := (G.neighborFinset r).erase z
  have hS : S ⊆ G.neighborFinset r := Finset.erase_subset _ _
  have hnum : 3 ≤ S.card := by
    by_cases hz : z ∈ G.neighborFinset r
    · simp [S,Finset.card_erase_of_mem hz,G.card_neighborFinset_eq_degree,hd]
      omega
    · simp [S,Finset.erase_eq_of_notMem hz,G.card_neighborFinset_eq_degree,hd]
      omega
  have hb := four_cycle_free_branch_bound G hfour r S hS (G.secondSmallestDegree - 2)
    (fun x hx => by have := hmin x (Finset.mem_erase.mp hx).1; omega)
  have hmul := Nat.mul_le_mul_right (G.secondSmallestDegree - 2) hnum
  have := hσ r
  omega

end WrittenOnTheWallII.GraphConjecture189
