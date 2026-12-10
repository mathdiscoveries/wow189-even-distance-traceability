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

@[expose] public section

namespace Wow189Traceability.Geodesic.M007

/-! Hamiltonian paths in induced subgraphs from ambient parity counts. -/

namespace Wow189Induced
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- A vertex set of ambient diameter two inherits the path degree-sum
bound when its external even-distance counts cover its external degrees. -/
theorem traceable_induced_set (G : SimpleGraph V) [DecidableRel G.Adj]
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (S : Set V) [DecidablePred (· ∈ S)] [Nontrivial ↥S]
    (close : ∀ a ∈ S, ∀ b ∈ S, G.dist a b ≤ 2)
    (outside : ∀ a ∈ S, ∀ b ∈ S, (G.neighborFinset b \ S.toFinset).card ≤
      ((Finset.univ.filter (fun w => Even (G.dist a w))) \ S.toFinset).card) :
    ∃ a b : S, ∃ p : (G.induce S).Walk a b, p.IsHamiltonian := by
  classical
  let H := G.induce S
  let E (a : V) := Finset.univ.filter (fun w => Even (G.dist a w))
  have inside (b : S) : (G.neighborFinset b ∩ S.toFinset).card = H.degree b := by
    have eq := congrArg Finset.card (G.map_neighborFinset_induce (s := S) b)
    simpa [H] using eq.symm
  have bnd (a b : S) (high : G.secondSmallestDegree ≤ G.degree (b : V)) :
      Fintype.card S ≤ H.degree a + H.degree b + 1 := by
    have sub : S.toFinset \ G.neighborFinset a ⊆ E a ∩ S.toFinset := by
      intro w hw
      obtain ⟨hw,no⟩ := Finset.mem_sdiff.mp hw
      have hd := close a a.property w (Set.mem_toFinset.mp hw)
      have n1 : G.dist a w ≠ 1 := fun he => no ((G.mem_neighborFinset _ _).mpr
        (dist_eq_one_iff_adj.mp he))
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Nat.even_iff]; omega⟩, hw⟩
    have sa := Finset.card_sdiff_add_card_inter S.toFinset (G.neighborFinset a)
    rw [Finset.inter_comm,inside] at sa
    have sb := Finset.card_sdiff_add_card_inter (G.neighborFinset b) S.toFinset
    rw [inside,G.card_neighborFinset_eq_degree] at sb
    have se := Finset.card_sdiff_add_card_inter (E a) S.toFinset
    have maxE : (E a).card ≤ 1 + G.secondSmallestDegree :=
      (Finset.le_max' _ _ (Finset.mem_image_of_mem G.distEven (Finset.mem_univ (a : V)))).trans hs
    have he : (G.neighborFinset b \ S.toFinset).card ≤ (E a \ S.toFinset).card :=
      outside a a.property b b.property
    have := Finset.card_le_card sub
    rw [← Set.toFinset_card]
    omega
  apply _root_.Wow189Traceability.Geodesic.M002.Wow189Ore.ore_path H
  intro a b hab _
  have neq : (a : V) ≠ (b : V) := fun he => hab (Subtype.ext he)
  have m := _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree G neq
  by_cases hb : G.secondSmallestDegree ≤ G.degree (b : V)
  · exact bnd a b hb
  · have := bnd b a (by omega)
    omega

end Wow189Induced
