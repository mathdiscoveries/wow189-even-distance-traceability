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

@[expose] public section

namespace Wow189Traceability.Core.M050

/-! In the unique-omission configuration no edge is balanced: every edge has at least
`deg u₀ + 2 |E_even(uv)|` equidistant vertices.  Hence a "balanced edge" statement under
these hypotheses is equivalent to the hypotheses being inconsistent. -/

open SimpleGraph Finset

namespace UniqueOmissionNoBalance
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem card_eq_length_add_two_of_single_omission (G : SimpleGraph α) {a b u₀ : α}
    (p : G.Walk a b) (hp : p.IsPath) (hu₀_out : u₀ ∉ p.support)
    (honly : ∀ v : α, v ≠ u₀ → v ∈ p.support) :
    p.length + 2 = Fintype.card α := by
  classical
  have hsupp : p.support.toFinset = Finset.univ.erase u₀ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hv e => hu₀_out (e ▸ hv), honly v⟩
  have hc : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
  rw [hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hc
  have : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨u₀⟩
  omega

/-- Every edge carries at least `deg u₀ + 2 |E_even|` equidistant vertices when a longest
path misses exactly one vertex `u₀`. -/
theorem no_balanced_edge_of_single_omission
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b u₀ : α} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hu₀_out : u₀ ∉ p.support) (honly : ∀ v : α, v ≠ u₀ → v ∈ p.support)
    {u v : α} (huv : G.Adj u v) :
    G.degree u₀ +
        2 * (univ.filter fun w => G.dist u w = G.dist v w ∧ Even (G.dist u w)).card ≤
      (univ.filter fun w => G.dist u w = G.dist v w).card := by
  have h31 :=
    _root_.Wow189Traceability.Core.M031.WrittenOnTheWallII.GraphConjecture189.card_add_twice_even_eq_le_of_adj
      G h hσ huv
  have h27 :=
    _root_.Wow189Traceability.Core.M027.WrittenOnTheWallII.GraphConjecture189.unique_omission_degree_gap
      G h hσ p hp hmax hu₀_out honly
  have hcard := card_eq_length_add_two_of_single_omission G p hp hu₀_out honly
  omega

end UniqueOmissionNoBalance
