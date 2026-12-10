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

@[expose] public section

namespace Wow189Traceability.Core.M046

/-! Edges between the parts left by deletion of the contacts of a unique omitted vertex. -/

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M015.WrittenOnTheWallII.GraphConjecture189

namespace OmissionBlocks

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Deleting the closed neighborhood of a unique omitted vertex leaves at most its degree
many components. In particular, its degree plus one path intervals cannot be separated. -/
theorem closed_blocks_le_degree_of_unique_omission
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support)
    (B : Finset (Finset α)) (nonempty : ∀ C ∈ B, C.Nonempty)
    (dis : ∀ C ∈ B, ∀ D ∈ B, C ≠ D → Disjoint C D)
    (out : ∀ C ∈ B, ∀ v ∈ C, v ≠ z ∧ ¬ G.Adj z v)
    (closed : ∀ C ∈ B, ∀ v ∈ C, ∀ w, G.Adj v w → w ∈ C ∨ G.Adj z w) :
    B.card ≤ G.degree z := by
  classical
  by_contra! many
  let N := G.neighborFinset z
  let E := univ.filter fun v => Even (G.dist z v)
  have ncard : N.card = G.degree z := G.card_neighborFinset_eq_degree _
  have low := degree_lt_second_of_unique_omission G h hσ p hp hm hz hall
  have twice := twice_degree_le_second_of_unique_omission G h hσ p hp hm hz hall
  have high {C v} (hc : C ∈ B) (hv : v ∈ C) : G.secondSmallestDegree ≤ G.degree v := by
    have := secondSmallestDegree_le_max_degree G (out C hc v hv).1
    omega
  have size {C} (hc : C ∈ B) : G.secondSmallestDegree + 1 ≤ C.card + G.degree z := by
    obtain ⟨v,hv⟩ := nonempty C hc
    have inc : G.neighborFinset v ⊆ C.erase v ∪ N := by
      intro w hw
      have vw := (G.mem_neighborFinset _ _).mp hw
      rcases closed C hc v hv w vw with hC | hN
      · exact mem_union_left _ (mem_erase.mpr ⟨vw.ne.symm,hC⟩)
      · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr hN)
    have count := (card_le_card inc).trans (card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree,card_erase_of_mem hv,ncard] at count
    have := high hc hv
    have := card_pos.mpr (nonempty C hc)
    omega
  have small {C} (hc : C ∈ B) (hs : C.card ≤ G.secondSmallestDegree) : C ⊆ E.erase z := by
    intro v hv
    obtain ⟨vz,avoid⟩ := out C hc v hv
    have exits : ∃ w, G.Adj v w ∧ w ∉ C := by
      by_contra! stuck
      have inc : G.neighborFinset v ⊆ C.erase v := fun w hw => by
        have vw := (G.mem_neighborFinset _ _).mp hw
        exact mem_erase.mpr ⟨vw.ne.symm,stuck w vw⟩
      have count := card_le_card inc
      rw [G.card_neighborFinset_eq_degree,card_erase_of_mem hv] at count
      have := high hc hv
      have := card_pos.mpr (nonempty C hc)
      omega
    obtain ⟨w,vw,hw⟩ := exits
    have zw := (closed C hc v hv w vw).resolve_left hw
    exact mem_erase.mpr ⟨vz,mem_filter.mpr ⟨mem_univ _,
      even_of_two_step_nonedge G zw vw.symm vz.symm avoid⟩⟩
  have unique {C D} (hc : C ∈ B) (hd : D ∈ B) (hne : C ≠ D)
      (sc : C.card ≤ G.secondSmallestDegree) : G.secondSmallestDegree < D.card := by
    by_contra! sd
    have inc := union_subset (small hc sc) (small hd sd)
    have count := card_le_card inc
    rw [card_union_of_disjoint (dis C hc D hd hne),
      card_erase_of_mem (show z ∈ E by simp [E])] at count
    have cap : E.card ≤ 1 + G.secondSmallestDegree := hσ z
    have := size hc
    have := size hd
    omega
  obtain ⟨C,hc,large⟩ : ∃ C ∈ B, ∀ D ∈ B.erase C, G.secondSmallestDegree < D.card := by
    by_cases ex : ∃ C ∈ B, C.card ≤ G.secondSmallestDegree
    · obtain ⟨C,hc,hs⟩ := ex
      exact ⟨C,hc,fun D hd => unique hc (mem_erase.mp hd).2 (mem_erase.mp hd).1.symm hs⟩
    · obtain ⟨C,hc⟩ := card_pos.mp (by omega : 0 < B.card)
      exact ⟨C,hc,fun D hd => Nat.lt_of_not_ge fun hD => ex ⟨D,(mem_erase.mp hd).2,hD⟩⟩
  let U := B.biUnion id
  have Ucard : U.card = ∑ D ∈ B, D.card := card_biUnion dis
  have disj : Disjoint (insert z N) U := by
    apply Finset.disjoint_left.mpr
    intro v hv hu
    obtain ⟨D,hd,hvD⟩ := mem_biUnion.mp hu
    obtain ⟨hne,hna⟩ := out D hd v hvD
    rcases mem_insert.mp hv with eq | adj
    · exact hne eq
    · exact hna ((G.mem_neighborFinset _ _).mp adj)
  have total := card_le_univ (insert z N ∪ U)
  rw [card_union_of_disjoint disj,card_insert_of_notMem (by simp [N]),ncard,Ucard] at total
  have sum := sum_le_sum (s := B.erase C) (f := fun _ => G.secondSmallestDegree + 1)
    (g := fun D : Finset α => D.card) (fun D hd => large D hd)
  simp only [sum_const, smul_eq_mul] at sum
  have mul := Nat.mul_le_mul_right (G.secondSmallestDegree+1)
    (show G.degree z ≤ (B.erase C).card by rw [card_erase_of_mem hc]; omega)
  have full := sum_erase_add B (fun D : Finset α => D.card) hc
  have bound := card_le_closed_degree_mul_even_bound G h z hσ
  rw [Nat.add_comm 1 G.secondSmallestDegree,Nat.add_mul,one_mul] at bound
  have hs := size hc
  omega

end OmissionBlocks
