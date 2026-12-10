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

@[expose] public section

namespace Wow189Traceability.Core.M022

/-! The even-distance hypothesis forces every longest path to contain all leaves. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M015.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M017.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- A missed leaf bounds the order by twice the second degree plus two.
The endpoint degree sum would then leave room for just the leaf, which
contradicts the single-attachment theorem. -/
theorem two_le_degree_of_missed_vertex (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) : 2 ≤ G.degree z := by
  classical
  by_contra! hsmall
  have hpos := h.preconnected.degree_pos_of_nontrivial z
  have hone : G.degree z = 1 := by omega
  have hcard := card_le_closed_degree_mul_even_bound G h z hσ
  rw [hone] at hcard
  have hdeg {v : α} (hv : v ∈ p.support) : G.secondSmallestDegree ≤ G.degree v := by
    have hne : z ≠ v := fun e => hz (e.symm ▸ hv)
    have hb := secondSmallestDegree_le_max_degree G hne
    have hposv := h.preconnected.degree_pos_of_nontrivial v
    omega
  have ha := hdeg p.start_mem_support
  have hb := hdeg p.end_mem_support
  have hn : ¬p.IsHamiltonian := fun hh => hz (hh.mem_support z)
  have hlen := (longest_path_degree_sum_le G h hp hm hn).1
  let O := p.support.toFinsetᶜ
  have hsize : O.card ≤ 1 := by
    simp only [O,Finset.card_compl,List.toFinset_card_of_nodup hp.support_nodup,
      Walk.length_support]
    omega
  have hzo : z ∈ O := by simpa [O] using hz
  have heq : O = {z} := by
    symm
    exact Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hzo) (by simpa using hsize)
  obtain ⟨s,hs,hsuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hone
  have hsp : s ∈ p.support := by
    by_contra hso
    have hsO : s ∈ O := by simpa [O] using hso
    rw [heq,Finset.mem_singleton] at hsO
    exact hs.ne hsO.symm
  refine no_single_attachment_off_path_component G h hσ p hp hm {z} ⟨z,by simp⟩
    (by simpa using hz) ?_ s hsp ?_
  · intro x hx y hxy hy
    have hyO : y ∈ O := by simpa [O] using hy
    rwa [heq] at hyO
  · intro x hx y _ hxy
    obtain rfl := Finset.mem_singleton.mp hx
    exact hsuniq _ hxy

/-- A uniquely omitted vertex forces second degree at least four and
a longest path of at least twice the second degree. -/
theorem unique_omission_size_bounds (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support) :
    4 ≤ G.secondSmallestDegree ∧ 2 * G.secondSmallestDegree ≤ p.length := by
  have hd := two_le_degree_of_missed_vertex G h hσ p hp hm hz
  have ht := twice_degree_le_second_of_unique_omission G h hσ p hp hm hz hall
  have hother {v : α} (hv : v ∈ p.support) : G.secondSmallestDegree ≤ G.degree v := by
    have hm := secondSmallestDegree_le_max_degree G (show z ≠ v from fun e => hz (e.symm ▸ hv))
    omega
  have ha := hother p.start_mem_support
  have hb := hother p.end_mem_support
  have hl := (longest_path_degree_sum_le G h hp hm (fun hh => hz (hh.mem_support z))).1
  omega

end WrittenOnTheWallII.GraphConjecture189
