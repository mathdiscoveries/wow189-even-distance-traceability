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

@[expose] public section

namespace Wow189Traceability.Core.M013

/-! Exclusion of a longest path missing exactly two vertices. -/
namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M002.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M011.WrittenOnTheWallII.GraphConjecture189

/-- Under the parity hypothesis a longest path cannot omit exactly two vertices. -/
theorem not_exactly_two_omissions
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hne : z ≠ w)
    (hall : ∀ v, v ≠ z → v ≠ w → v ∈ p.support) : False := by
  classical
  have hs := second_le_two_of_two_omissions G h hσ p hp hm hz hw hne hall
  by_cases hadj : G.Adj z w
  · obtain ⟨x,y,hx,hy,hxy⟩ := exists_adj_mem_notMem_of_connected G h p.support p.start_mem_support hz
    have kill : ∀ {u t : α}, u ∉ p.support → t ∉ p.support → G.Adj u t → G.Adj x u →
        (∀ v, v ≠ u → v ≠ t → v ∈ p.support) → False := by
      intro u t hu ht hut hxu ha
      have h₂ : 1 < G.degree u := by
        rw [← G.card_neighborFinset_eq_degree, Finset.one_lt_card]
        exact ⟨t,(G.mem_neighborFinset _ _).mpr hut,x,(G.mem_neighborFinset _ _).mpr hxu.symm,
          fun e => ht (e ▸ hx)⟩
      have hub := twice_degree_le_second_add_two_of_pair G h hσ p hp hm hu ht hut ha
      exact impossible_degree_two_missed_pair G h hσ (by omega) p hp hm hu ht hut ha (by omega)
    by_cases e : y = z
    · exact kill hz hw hadj (e ▸ hxy) hall
    · have f : y = w := Classical.byContradiction (fun hn => hy (hall y e hn))
      exact kill hw hz hadj.symm (f ▸ hxy) (fun v hvw hvz => hall v hvz hvw)
  · have low : ∀ {u t : α}, u ∉ p.support → ¬ G.Adj u t →
        (∀ v, v ≠ u → v ≠ t → v ∈ p.support) → G.degree u < secondSmallestDegree G := by
      intro u t hu hne' ha
      have := _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189.distEven_ge_degree_add_two_of_isolated_outside_longest_path G h p hp hm u hu
        (fun v hv => ha v hv.ne.symm (fun e => hne' (e ▸ hv)))
      have := hσ u
      omega
    have := low hz hadj hall
    have := low hw (fun e => hadj e.symm) (fun v hvw hvz => hall v hvz hvw)
    have := secondSmallestDegree_le_max_degree G hne
    omega

end WrittenOnTheWallII.GraphConjecture189
