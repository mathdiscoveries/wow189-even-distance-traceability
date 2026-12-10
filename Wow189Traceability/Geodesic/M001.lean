/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs

@[expose] public section

namespace Wow189Traceability.Geodesic.M001

/-! The even-distance count at a vertex of eccentricity at most two. -/

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

lemma degree_bound_at_radius_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (v : α) (hd : ∀ w, G.dist v w ≤ 2) :
    Fintype.card α ≤ G.degree v + secondSmallestDegree G + 1 := by
  classical
  have hc : Finset.univ.filter (fun w => Even (G.dist v w)) = (G.neighborFinset v)ᶜ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      SimpleGraph.mem_neighborFinset, ← SimpleGraph.dist_eq_one_iff_adj, Nat.even_iff]
    specialize hd w
    omega
  have he : distEven G v ≤ 1 + secondSmallestDegree G := le_trans
    (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))) hσ
  unfold distEven at he
  rw [hc, Finset.card_compl, G.card_neighborFinset_eq_degree] at he
  omega

end WrittenOnTheWallII.GraphConjecture189
