/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case01

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Every connected finite simple graph of diameter at most 2 satisfying
`max_v distEven(v) ≤ 1 + σ(G)` has a Hamiltonian path (via Ore's theorem from `distEven(v) + deg(v) = n`). -/
theorem conjecture189_of_diam_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hdiam : ∀ u v : α, G.dist u v ≤ 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  apply _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189.exists_hamiltonian_path_of_ore G h
  intro u v huv _
  have hdu := _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189.distEven_add_degree_eq_card_of_dist_le_two G u (hdiam u)
  have hdv := _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189.distEven_add_degree_eq_card_of_dist_le_two G v (hdiam v)
  have heu := _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189.distEven_le_of_max_le G hσ u
  have hev := _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189.distEven_le_of_max_le G hσ v
  have hmax := _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189.secondSmallestDegree_le_max_degree G huv
  rcases le_total (G.degree u) (G.degree v) with hle | hle
  · rw [max_eq_right hle] at hmax
    omega
  · rw [max_eq_left hle] at hmax
    omega


end WrittenOnTheWallII.GraphConjecture189

end Wow189Traceability.Case01
