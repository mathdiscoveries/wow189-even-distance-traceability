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

@[expose] public section

namespace Wow189Traceability.Core.M033

/-! Neighborhood packing in graphs without a four-cycle. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M019.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- In a four-cycle-free graph satisfying the parity bound the second
degree is at most two. At degree three, three disjoint punctured branches
would have to pair all three neighbors of their root into triangles. -/
theorem second_le_two_of_four_cycle_free (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hsq : ∀ x y : α, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1) :
    G.secondSmallestDegree ≤ 2 := by
  classical
  by_contra! hbig
  have hthree : G.secondSmallestDegree = 3 := by
    have := second_le_three_of_four_cycle_free G hσ hsq
    omega
  obtain ⟨z,hmin,high,v,hvz,hv⟩ := exists_min_vertex_and_secondSmallestDegree G
  have root : ∃ r, 3 ≤ G.degree r ∧ ∀ x, G.Adj r x → 3 ≤ G.degree x := by
    by_cases hz : 3 ≤ G.degree z
    · exact ⟨z,hz,fun x hx => by have := high x hx.ne.symm; omega⟩
    have outside : ∃ r, r ≠ z ∧ ¬ G.Adj z r := by
      by_contra! hall
      have sub : G.neighborFinset v ⊆ insert z ((G.neighborFinset z).erase v) := by
        intro x hx
        by_cases e : x = z
        · simp [e]
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨((G.mem_neighborFinset _ _).mp hx).ne.symm,(G.mem_neighborFinset _ _).mpr (hall x e)⟩)
      have hc := Finset.card_le_card sub
      have zv : v ∈ G.neighborFinset z := (G.mem_neighborFinset _ _).mpr (hall v hvz)
      rw [Finset.card_insert_of_notMem (by simp),Finset.card_erase_of_mem zv,
        G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hc
      omega
    obtain ⟨r,hr,hn⟩ := outside
    exact ⟨r,by have := high r hr; omega,fun x hx => by
      have hxz : x ≠ z := fun e => hn (e ▸ hx.symm)
      have := high x hxz
      omega⟩
  obtain ⟨r,hr,hh⟩ := root
  let N := G.neighborFinset r
  have hb := four_cycle_free_branch_bound G hsq r N (fun _ ht => ht) 1
    (fun x hx => hh x ((G.mem_neighborFinset _ _).mp hx))
  have hE := hσ r
  have hN : N.card = 3 := by
    have : N.card = G.degree r := G.card_neighborFinset_eq_degree r
    omega
  obtain ⟨a,b,c,hab,hac,hbc,hn⟩ := Finset.card_eq_three.mp hN
  have single {x y u v : α} (hxy : x ≠ y) (hxu : G.Adj x u) (hyu : G.Adj y u)
      (hxv : G.Adj x v) (hyv : G.Adj y v) : u = v := by
    by_contra huv
    have sub : ({u,v} : Finset α) ⊆ G.neighborFinset x ∩ G.neighborFinset y := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp_all
    have := (Finset.card_le_card sub).trans (hsq x y hxy)
    simp [huv] at this
  have ar : G.Adj a r := by
    have hm : a ∈ N := by simp [hn]
    exact ((G.mem_neighborFinset _ _).mp hm).symm
  have br : G.Adj b r := by
    have hm : b ∈ N := by simp [hn]
    exact ((G.mem_neighborFinset _ _).mp hm).symm
  have cr : G.Adj c r := by
    have hm : c ∈ N := by simp [hn]
    exact ((G.mem_neighborFinset _ _).mp hm).symm
  have lone : ∃ t ∈ N, ∀ x ∈ N, ¬ G.Adj x t := by
    by_cases ab : G.Adj a b
    · refine ⟨c,by simp [hn],?_⟩
      intro x hx he
      simp only [hn,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ar.ne (single hbc ab.symm he.symm br cr)
      · exact br.ne (single hac ab he.symm ar cr)
      · exact he.ne rfl
    · by_cases ac : G.Adj a c
      · refine ⟨b,by simp [hn],?_⟩
        intro x hx he
        simp only [hn,mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ab he
        · exact he.ne rfl
        · exact cr.ne (single hab ac he.symm ar br)
      · refine ⟨a,by simp [hn],?_⟩
        intro x hx he
        simp only [hn,mem_insert,mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact he.ne rfl
        · exact ab he.symm
        · exact ac he.symm
  obtain ⟨t,ht,isol⟩ := lone
  let B := fun x => (G.neighborFinset x).erase r
  let E := Finset.univ.filter fun y => Even (G.dist r y)
  have size : ∀ x ∈ N, 2 ≤ (B x).card := by
    intro x hx
    have rx := (G.mem_neighborFinset _ _).mp hx
    simp only [B,Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr rx.symm),
      G.card_neighborFinset_eq_degree]
    have := hh x rx
    omega
  have dis : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → Disjoint (B x) (B y) := by
    intro x hx y hy hxy
    rw [Finset.disjoint_left]
    intro w hwx hwy
    obtain ⟨hne,hxw⟩ := Finset.mem_erase.mp hwx
    exact hne (single hxy ((G.mem_neighborFinset _ _).mp hxw)
      ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hwy).2)
      ((G.mem_neighborFinset _ _).mp hx).symm ((G.mem_neighborFinset _ _).mp hy).symm)
  have sub : N.biUnion B ⊆ (E.erase r) ∪ (N.erase t) := by
    intro w hw
    obtain ⟨x,hx,hw⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨hwr,hxw⟩ := Finset.mem_erase.mp hw
    have hadj := (G.mem_neighborFinset _ _).mp hxw
    by_cases h : w ∈ N
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨fun eq => isol x hx (eq ▸ hadj),h⟩)
    · apply Finset.mem_union_left
      refine Finset.mem_erase.mpr ⟨hwr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      exact even_of_two_step_nonedge G ((G.mem_neighborFinset _ _).mp hx) hadj hwr.symm
        (fun e => h ((G.mem_neighborFinset _ _).mpr e))
  have count := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_biUnion dis,Finset.card_erase_of_mem (show r ∈ E by simp [E]),
    Finset.card_erase_of_mem ht] at count
  have bound := Finset.sum_le_sum size
  simp only [Finset.sum_const, smul_eq_mul,hN] at bound
  have he : E.card = G.distEven r := rfl
  omega

end WrittenOnTheWallII.GraphConjecture189
