/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case05

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189.InducedMatchingCase
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M005.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M027.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M024.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Every connected graph satisfying the even-distance
bound with no four vertices inducing two disjoint edges has a Hamiltonian path. -/
theorem conjecture189_of_no_induced_two_edges (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hcross : ∀ z s y t : α, G.Adj z s → G.Adj y t →
      G.Adj z y ∨ G.Adj z t ∨ G.Adj s y ∨ G.Adj s t) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have hpt := distEven_le_of_max_le G hσ
  obtain ⟨a,b,p,hp,hm⟩ := exists_longest_path G
  refine ⟨a,b,p,hp.isHamiltonian_of_mem ?_⟩
  intro z
  by_contra hz
  have hiso {v : α} (hv : v ∉ p.support) : ∀ w, G.Adj v w → w ∈ p.support := by
    intro w hvw
    by_contra hw
    obtain ⟨s,_,has,h₁,h₂,h₃,h₄⟩ := first_edge_separated_of_missed_edge G h p hp hm hvw hv hw
    rcases hcross a s v w has hvw with he | he | he | he <;> contradiction
  have low {v : α} (hv : v ∉ p.support) : G.degree v < G.secondSmallestDegree := by
    have := distEven_ge_degree_add_two_of_isolated_outside_longest_path G h p hp hm v hv (hiso hv)
    have := hpt v
    omega
  have hall : ∀ v, v ≠ z → v ∈ p.support := by
    intro v hv
    by_contra hvp
    have := secondSmallestDegree_le_max_degree G hv
    have := low hvp
    have := low hz
    omega
  have hgap := unique_omission_degree_gap G h hpt p hp hm hz hall
  obtain ⟨s,hs⟩ := h.preconnected.exists_adj_of_nontrivial z
  have hub := even_cover_of_no_separated_edge G h hs (fun y t => hcross z s y t hs)
  have sub : G.neighborFinset z ∩ G.neighborFinset s ⊆ (G.neighborFinset z).erase s := by
    intro t ht
    obtain ⟨htz,hts⟩ := Finset.mem_inter.mp ht
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp hts).ne.symm,htz⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hs),G.card_neighborFinset_eq_degree] at hc
  have hsdeg := hs.degree_pos_left
  have hv := Finset.card_le_univ (insert z p.support.toFinset)
  rw [Finset.card_insert_of_notMem (by simpa using hz),List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support] at hv
  have hzE := hpt z
  have hsE := hpt s
  omega

end WrittenOnTheWallII.GraphConjecture189.InducedMatchingCase

end Wow189Traceability.Case05
