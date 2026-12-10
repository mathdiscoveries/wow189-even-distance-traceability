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

@[expose] public section

namespace Wow189Traceability.Core.M055

/-! Odd distance ties beyond the contact neighborhood in the unique-omission case. -/

namespace OmissionFarTies
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M050.UniqueOmissionNoBalance
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- At every contact there are strictly more far odd ties than even ties.
This also applies when the contact edge belongs to triangles or pentagons. -/
theorem far_odd_ties_at_every_contact
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (bound : ∀ v, G.distEven v ≤ 1+G.secondSmallestDegree)
    {a b z x : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (only : ∀ v, v ≠ z → v ∈ p.support) (zx : G.Adj z x) :
    let E := univ.filter fun t => G.dist z t = G.dist x t ∧ Even (G.dist z t)
    let F := univ.filter fun t => G.dist z t = G.dist x t ∧
      3 ≤ G.dist z t ∧ ¬Even (G.dist z t)
    E.card + 1 ≤ F.card ∧
      G.degree z + E.card ≤ F.card + (G.neighborFinset z ∩ G.neighborFinset x).card := by
  classical
  intro E F
  let Q := univ.filter fun t => G.dist z t = G.dist x t
  let N := G.neighborFinset z ∩ G.neighborFinset x
  have sub : Q ⊆ E ∪ N ∪ F := by
    intro t ht
    have tie := (mem_filter.mp ht).2
    by_cases even : Even (G.dist z t)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,tie,even⟩))
    by_cases near : G.dist z t = 1
    · apply mem_union_left
      apply mem_union_right
      exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (G.dist_eq_one_iff_adj.mp near),
        (G.mem_neighborFinset _ _).mpr (G.dist_eq_one_iff_adj.mp (tie ▸ near))⟩
    apply mem_union_right
    have zero : G.dist z t ≠ 0 := fun e => even (by simp [e])
    have two : G.dist z t ≠ 2 := fun e => even (by simp [e])
    exact mem_filter.mpr ⟨mem_univ _,tie,by omega,even⟩
  have size := (card_le_card sub).trans (card_union_le _ _)
  have parts := card_union_le E N
  have exc : N ⊆ (G.neighborFinset z).erase x := by
    intro t ht
    obtain ⟨zt,xt⟩ := mem_inter.mp ht
    exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp xt).ne.symm,zt⟩
  have co := card_le_card exc
  have hx := (G.mem_neighborFinset _ _).mpr zx
  rw [card_erase_of_mem hx,G.card_neighborFinset_eq_degree] at co
  have pos := card_pos.mpr (show (G.neighborFinset z).Nonempty from ⟨_,hx⟩)
  rw [G.card_neighborFinset_eq_degree] at pos
  have lower := no_balanced_edge_of_single_omission G h bound p hp hm hz only zx
  change G.degree z + 2*E.card ≤ Q.card at lower
  change _ ∧ _ ≤ F.card + N.card
  omega

/-- A contact cannot see the entire remainder within two steps, even when that
remainder is connected: some remaining path vertex is at odd distance at least
three from both the contact and the omitted vertex. -/
theorem contact_misses_radius_two_in_remainder
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (bound : ∀ v, G.distEven v ≤ 1+G.secondSmallestDegree)
    {a b z x : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (only : ∀ v, v ≠ z → v ∈ p.support) (zx : G.Adj z x) :
    ∃ t ∈ p.support, t ≠ z ∧ ¬G.Adj z t ∧ G.dist z t = G.dist x t ∧
      3 ≤ G.dist x t ∧ ¬Even (G.dist x t) := by
  classical
  let F := univ.filter fun t => G.dist z t = G.dist x t ∧
    3 ≤ G.dist z t ∧ ¬Even (G.dist z t)
  have count := (far_odd_ties_at_every_contact G h bound p hp hm hz only zx).1
  change _ + 1 ≤ F.card at count
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨eq,far,odd⟩ := (mem_filter.mp ht).2
  have ne : t ≠ z := by rintro rfl; simp at far
  exact ⟨t,only t ne,ne,fun adj => by have := G.dist_eq_one_iff_adj.mpr adj; omega,
    eq,eq ▸ far,eq ▸ odd⟩

end OmissionFarTies
