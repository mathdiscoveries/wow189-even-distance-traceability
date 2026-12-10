/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case14

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M013.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- A graph obeying the even-distance bound is traceable if it has a path
missing at most two vertices and every vertex has degree greater than half the second-smallest
degree. -/
theorem conjecture189_of_path_missing_at_most_two
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hdeg : ∀ z, secondSmallestDegree G < 2 * G.degree z)
    {c d : α} (q : G.Walk c d) (hq : q.IsPath) (hlen : Fintype.card α ≤ q.length + 3) :
    ∃ (a b : α) (p : G.Walk a b), p.IsHamiltonian := by
  classical
  obtain ⟨a,b,p,hp,hm⟩ := exists_longest_path G
  refine ⟨a,b,p,hp.isHamiltonian_of_mem ?_⟩
  intro z
  by_contra hz
  have hlong := hm c d q hq
  let O := p.support.toFinsetᶜ
  have ho : O.card ≤ 2 := by
    rw [Finset.card_compl,List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support]
    omega
  have hzO : z ∈ O := by simpa [O] using hz
  by_cases he : O = {z}
  · have hall : ∀ x, x ≠ z → x ∈ p.support := by
      intro x hne
      by_contra hmiss
      have hx : x ∈ O := by simpa [O] using hmiss
      simpa [he,hne] using hx
    exact (Nat.not_lt_of_ge (twice_degree_le_second_of_unique_omission G h
      (distEven_le_of_max_le G hσ) p hp hm hz hall)) (hdeg z)
  · have hx : ∃ w ∈ O, w ≠ z := by
      by_contra! hn
      apply he
      ext w
      exact ⟨fun hw => Finset.mem_singleton.mpr (hn w hw),
        fun hw => (Finset.mem_singleton.mp hw).symm ▸ hzO⟩
    obtain ⟨w,hw,hne⟩ := hx
    have heq : O = {z,w} := by
      symm
      apply Finset.eq_of_subset_of_card_le _ (by simpa [hne.symm] using ho)
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hzO
      · simpa [Finset.mem_singleton.mp hv] using hw
    apply not_exactly_two_omissions G h (distEven_le_of_max_le G hσ) p hp hm hz
      (by simpa [O] using hw) hne.symm
    intro v hvz hvw
    by_contra hmiss
    have hv : v ∈ O := by simpa [O] using hmiss
    simpa [heq,hvz,hvw] using hv

end WrittenOnTheWallII.GraphConjecture189

end Wow189Traceability.Case14
