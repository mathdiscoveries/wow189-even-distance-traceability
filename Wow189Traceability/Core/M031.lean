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

@[expose] public section

namespace Wow189Traceability.Core.M031

/-!
# Adjacent-pair parity budget

For an edge `uv` of a connected graph, distances from `u` and from `v` differ by at
most one.  Hence every vertex that is *not* equidistant from `u` and `v` is at even
distance from exactly one of them, while an equidistant vertex at even distance is
counted by both `distEven u` and `distEven v`.  Under the conjecture hypothesis this
gives `n + 2·#(even equidistant) ≤ 2 + 2σ + #(equidistant)` for every edge, which
provides the adjacent-pair parity counting bound; in particular, whenever
`n ≥ 2σ + deg u₀ + 2`, every edge has at least `deg u₀` more odd-equidistant
than even-equidistant vertices.
-/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- Distances from the two ends of an edge differ by at most one. -/
theorem dist_le_dist_add_one_of_adj (G : SimpleGraph α) (h : G.Connected)
    {u v : α} (huv : G.Adj u v) (w : α) : G.dist u w ≤ G.dist v w + 1 := by
  have h1 := h.dist_triangle (u := u) (v := v) (w := w)
  rw [dist_eq_one_iff_adj.mpr huv] at h1
  omega

omit [Nontrivial α] in
/-- **Adjacent-pair parity budget.** For an edge `uv` of a connected graph, the
non-equidistant vertices plus twice the even equidistant vertices are bounded by
`distEven u + distEven v`. -/
theorem card_ne_add_twice_even_eq_le_distEven_add (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) {u v : α} (huv : G.Adj u v) :
    (univ.filter fun w => G.dist u w ≠ G.dist v w).card +
        2 * (univ.filter fun w => G.dist u w = G.dist v w ∧ Even (G.dist u w)).card ≤
      G.distEven u + G.distEven v := by
  classical
  have key : ∀ w : α,
      (if G.dist u w ≠ G.dist v w then 1 else 0) +
          2 * (if G.dist u w = G.dist v w ∧ Even (G.dist u w) then 1 else 0) ≤
        (if Even (G.dist u w) then 1 else 0) + (if Even (G.dist v w) then 1 else 0) := by
    intro w
    have h1 := dist_le_dist_add_one_of_adj G h huv w
    have h2 := dist_le_dist_add_one_of_adj G h huv.symm w
    simp only [Nat.even_iff]
    split_ifs <;> omega
  calc (univ.filter fun w => G.dist u w ≠ G.dist v w).card +
        2 * (univ.filter fun w => G.dist u w = G.dist v w ∧ Even (G.dist u w)).card
      = ∑ w : α, ((if G.dist u w ≠ G.dist v w then 1 else 0) +
          2 * (if G.dist u w = G.dist v w ∧ Even (G.dist u w) then 1 else 0)) := by
        rw [Finset.card_filter, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ ∑ w : α, ((if Even (G.dist u w) then 1 else 0) +
          (if Even (G.dist v w) then 1 else 0)) := Finset.sum_le_sum fun w _ => key w
    _ = G.distEven u + G.distEven v := by
        rw [Finset.sum_add_distrib]
        simp only [distEven, Finset.card_filter]

/-- **Edge budget under the conjecture hypothesis.** For every edge `uv`,
`n + 2·#{w : d(u,w) = d(v,w) even} ≤ 2 + 2σ + #{w : d(u,w) = d(v,w)}`. -/
theorem card_add_twice_even_eq_le_of_adj (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {u v : α} (huv : G.Adj u v) :
    Fintype.card α +
        2 * (univ.filter fun w => G.dist u w = G.dist v w ∧ Even (G.dist u w)).card ≤
      2 + 2 * G.secondSmallestDegree +
        (univ.filter fun w => G.dist u w = G.dist v w).card := by
  classical
  have hb := card_ne_add_twice_even_eq_le_distEven_add G h huv
  have hsplit : (univ.filter fun w => G.dist u w ≠ G.dist v w).card +
      (univ.filter fun w => G.dist u w = G.dist v w).card = Fintype.card α := by
    rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
      ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun w _ => by split_ifs <;> omega
  have hu := hσ u
  have hv := hσ v
  omega

/-- **Bipartite-type corollary.** If no vertex is equidistant from the ends of some
edge (e.g. `G` bipartite), then `n ≤ 2σ + 2`. -/
theorem card_le_of_adj_no_equidistant (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {u v : α} (huv : G.Adj u v) (heq : ∀ w : α, G.dist u w ≠ G.dist v w) :
    Fintype.card α ≤ 2 + 2 * G.secondSmallestDegree := by
  classical
  have hb := card_add_twice_even_eq_le_of_adj G h hσ huv
  have h0 : (univ.filter fun w => G.dist u w = G.dist v w) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun w _ => heq w
  rw [h0, Finset.card_empty] at hb
  omega

end WrittenOnTheWallII.GraphConjecture189
