/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case13

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- If deleting a vertex of degree greater than half the second-smallest
degree leaves a Hamiltonian path, then the even-distance bound gives a Hamiltonian path in
the original graph. -/
theorem conjecture189_of_traceable_deletion
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (z : α) (hdeg : secondSmallestDegree G < 2 * G.degree z)
    (hdel : ∃ (a b : {v : α // v ≠ z}) (q : (G.induce {v : α | v ≠ z}).Walk a b),
      q.IsHamiltonian) : ∃ (a b : α) (p : G.Walk a b), p.IsHamiltonian := by
  classical
  obtain ⟨a,b,q,hq⟩ := hdel
  let e := SimpleGraph.Embedding.induce (G := G) {v : α | v ≠ z}
  let p := q.map e.toHom
  have hp : p.IsPath := hq.isPath.map e.injective
  have hall : ∀ v, v ≠ z → v ∈ p.support := by
    intro v hv
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨⟨v,hv⟩,hq.mem_support _,rfl⟩
  have hz : z ∉ p.support := by
    rw [Walk.support_map]
    rintro hm
    obtain ⟨v,_,he⟩ := List.mem_map.mp hm
    exact v.property he
  have huniv : insert z p.support.toFinset = Finset.univ := by
    ext v
    by_cases hv : v = z <;> simp_all
  have hz' : z ∉ p.support.toFinset := by simpa using hz
  have hsize := congrArg Finset.card huniv
  rw [Finset.card_insert_of_notMem hz', List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support, Finset.card_univ] at hsize
  by_contra hn
  have hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length := by
    intro x y r hr
    by_contra! hgt
    have hc := Finset.card_le_univ r.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup, Walk.length_support] at hc
    exact hn ⟨x,y,r,Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hr,by omega⟩⟩
  exact (Nat.not_lt_of_ge (twice_degree_le_second_of_unique_omission
    G h (distEven_le_of_max_le G hσ) p hp hm hz hall)) hdeg

end WrittenOnTheWallII.GraphConjecture189

end Wow189Traceability.Case13
