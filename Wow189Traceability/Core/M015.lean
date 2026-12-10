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

@[expose] public section

namespace Wow189Traceability.Core.M015

/-! A closed neighborhood covers all vertices by its even-distance sets. -/
namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- From any root, a shortest path of odd length has an even tail at its first
neighbor. Thus the order is bounded by the size of the closed neighborhood
times the largest even-distance count. -/
theorem card_le_closed_degree_mul_even_bound (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (z : α) {K : ℕ}
    (hk : ∀ v, distEven G v ≤ K) : Fintype.card α ≤ (G.degree z + 1) * K := by
  classical
  let S := insert z (G.neighborFinset z)
  let E := fun v => Finset.univ.filter (fun t => Even (G.dist v t))
  have hall : Finset.univ ⊆ S.biUnion E := by
    intro t _
    apply Finset.mem_biUnion.mpr
    by_cases ev : Even (G.dist z t)
    · exact ⟨z,Finset.mem_insert_self _ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ev⟩⟩
    obtain ⟨q,hq⟩ := (h z t).exists_walk_length_eq_dist
    cases q with
    | nil => simp at ev
    | @cons z x t hzx q =>
      have hlen : q.length = G.dist x t := by
        have lo := G.dist_le q
        have hi := hzx.reachable.dist_triangle_left t
        rw [G.dist_eq_one_iff_adj.mpr hzx] at hi
        rw [Walk.length_cons] at hq
        omega
      refine ⟨x,Finset.mem_insert_of_mem ((G.mem_neighborFinset z x).mpr hzx),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      rw [← hq,Walk.length_cons,hlen,Nat.even_add_one] at ev
      exact Classical.not_not.mp ev
  have hc := Finset.card_le_card hall
  rw [Finset.card_univ] at hc
  calc
    Fintype.card α ≤ (S.biUnion E).card := hc
    _ ≤ ∑ i ∈ S, (E i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, K := Finset.sum_le_sum (fun i _ => hk i)
    _ = (G.degree z + 1) * K := by simp [S,G.card_neighborFinset_eq_degree]

/-- Every graph in the low-second-degree regime of the conjecture has order at most nine. -/
theorem card_le_nine_of_second_le_two [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, distEven G v ≤ 1 + secondSmallestDegree G)
    (hs : secondSmallestDegree G ≤ 2) : Fintype.card α ≤ 9 := by
  obtain ⟨z,hz,-⟩ := exists_min_vertex_and_secondSmallestDegree G
  have hc := card_le_closed_degree_mul_even_bound G h z hσ
  have ha : G.degree z + 1 ≤ 3 := by omega
  have hb : 1 + secondSmallestDegree G ≤ 3 := by omega
  exact hc.trans (Nat.mul_le_mul ha hb)

end WrittenOnTheWallII.GraphConjecture189
