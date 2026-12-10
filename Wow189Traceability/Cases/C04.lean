/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case04

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189.FourCycleCase

open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M015.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M023.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M033.WrittenOnTheWallII.GraphConjecture189

/-- Every connected graph without a four-cycle that satisfies
the even-distance bound has a Hamiltonian path. -/
theorem conjecture189_of_four_cycle_free {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hsq : ∀ x y : α, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have he := distEven_le_of_max_le G hσ
  have hs := second_le_two_of_four_cycle_free G he hsq
  have hn := card_le_nine_of_second_le_two G h he hs
  obtain ⟨a,b,p,hp,hm⟩ := exists_longest_path G
  refine ⟨a,b,p,?_⟩
  by_contra hmiss
  obtain ⟨_,_,_,hd,_⟩ | ⟨hl,hc⟩ := longest_path_omission_alternatives G h he p hp hm hmiss <;> omega

end WrittenOnTheWallII.GraphConjecture189.FourCycleCase

end Wow189Traceability.Case04
