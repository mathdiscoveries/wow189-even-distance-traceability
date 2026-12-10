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

@[expose] public section

namespace Wow189Traceability.Core.M038

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M034.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Every far even vertex consumes one common neighbor on each edge from the
uniquely omitted vertex, in addition to the contact's degree excess over σ. -/
theorem far_even_contact_budget_of_unique_omission
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support)
    {x : α} (hx : G.Adj z x) :
    (univ.filter fun v => 4 ≤ G.dist z v ∧ Even (G.dist z v)).card + G.degree x ≤
      G.secondSmallestDegree + (G.neighborFinset x ∩ G.neighborFinset z).card := by
  classical
  let A := G.neighborFinset x \ G.neighborFinset z
  let F := univ.filter fun v => 4 ≤ G.dist z v ∧ Even (G.dist z v)
  let E := univ.filter fun v => Even (G.dist z v)
  obtain ⟨y,w,hy,hyw,hwz,hnz,hnx⟩ :=
    exists_missed_second_neighbor_of_unique_omission G h hσ p hp hm hz hall hx
  have short {t v : α} (ht : G.Adj z t) (hv : G.Adj t v) : G.dist z v ≤ 2 := by
    simpa using G.dist_le (Walk.cons ht (Walk.cons hv Walk.nil))
  have close {v} (hv : v ∈ A) : G.Adj x v :=
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1
  have hdis : Disjoint A F := Finset.disjoint_left.mpr fun v hv hf => by
    have := short hx (close hv)
    have := (mem_filter.mp hf).2.1
    omega
  have hout : w ∉ A ∪ F := by
    intro hw
    rcases mem_union.mp hw with ha | hf
    · exact hnx (close ha)
    · have := short hy hyw
      have := (mem_filter.mp hf).2.1
      omega
  have sub : insert w (A ∪ F) ⊆ E := by
    intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp hv with rfl | hu
    · exact even_of_two_step_nonedge G hy hyw hwz.symm hnz
    rcases mem_union.mp hu with ha | hf
    · by_cases eq : z = v
      · simp [eq]
      exact even_of_two_step_nonedge G hx (close ha) eq
        (fun hzv => (mem_sdiff.mp ha).2 ((G.mem_neighborFinset _ _).mpr hzv))
    · exact (mem_filter.mp hf).2.2
  have size := card_le_card sub
  rw [card_insert_of_notMem hout, card_union_of_disjoint hdis] at size
  have splitN := card_sdiff_add_card_inter (G.neighborFinset x) (G.neighborFinset z)
  rw [G.card_neighborFinset_eq_degree] at splitN
  have cap : E.card ≤ 1 + G.secondSmallestDegree := hσ z
  change F.card + G.degree x ≤ _
  change A.card + _ = _ at splitN
  omega

end WrittenOnTheWallII.GraphConjecture189
