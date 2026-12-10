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

@[expose] public section

namespace Wow189Traceability.Core.M023

/-! Numerical alternatives for a nonspanning longest path. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M013.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M021.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M022.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem longest_path_omission_alternatives (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hn : ¬p.IsHamiltonian) :
    (∃ z : α, z ∉ p.support ∧ (∀ v, v ≠ z → v ∈ p.support) ∧
      4 ≤ G.secondSmallestDegree ∧ 2 * G.secondSmallestDegree ≤ p.length) ∨
    (6 ≤ p.length ∧ p.length + 4 ≤ Fintype.card α) := by
  classical
  obtain ⟨z,hz⟩ : ∃ z, z ∉ p.support := by
    by_contra! hall
    exact hn (hp.isHamiltonian_of_mem hall)
  by_cases hall : ∀ v, v ≠ z → v ∈ p.support
  · exact Or.inl ⟨z,hz,hall,unique_omission_size_bounds G h hσ p hp hm hz hall⟩
  push Not at hall
  obtain ⟨w,hwz,hw⟩ := hall
  right
  constructor
  · by_contra! hshort
    have low {u : α} (hu : u ∉ p.support) : G.degree u < G.secondSmallestDegree := by
      have hl := distEven_ge_degree_add_two_of_isolated_outside_longest_path G h p hp hm u hu
        (fun v huv => dominates_of_longest_length_le_five G h hσ p hp hm (by omega) hu huv)
      have := hσ u
      omega
    have := secondSmallestDegree_le_max_degree G hwz
    have := low hz
    have := low hw
    omega
  · have hex : ∃ t, t ≠ z ∧ t ≠ w ∧ t ∉ p.support := by
      by_contra! hrest
      exact not_exactly_two_omissions G h hσ p hp hm hz hw hwz.symm hrest
    obtain ⟨t,htz,htw,ht⟩ := hex
    have hcard := Finset.card_le_univ (insert t (insert w (insert z p.support.toFinset)))
    have hx : t ∉ insert w (insert z p.support.toFinset) := by simp [htz,htw,ht]
    have hy : w ∉ insert z p.support.toFinset := by simp [hwz,hw]
    have hz' : z ∉ p.support.toFinset := by simpa using hz
    rw [Finset.card_insert_of_notMem hx,Finset.card_insert_of_notMem hy,
      Finset.card_insert_of_notMem hz',List.toFinset_card_of_nodup hp.support_nodup,
      Walk.length_support] at hcard
    omega

end WrittenOnTheWallII.GraphConjecture189
