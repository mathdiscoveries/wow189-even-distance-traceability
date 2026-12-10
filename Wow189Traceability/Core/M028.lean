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

@[expose] public section

namespace Wow189Traceability.Core.M028

/-! Local restrictions on the graph induced by a missed component. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M009.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- In a triangle- and square-free missed component, every high-degree
attachment on the component side must neighbor a leaf of that component. -/
theorem leaf_next_to_high_contact_of_no_short_cycle (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (C : Finset α) (hout : ∀ x ∈ C, x ∉ p.support)
    (hcl : ∀ x ∈ C, ∀ y, G.Adj x y → y ∉ p.support → y ∈ C)
    {r : α} (hr : r ∈ C) (hdeg : G.secondSmallestDegree ≤ G.degree r)
    (hatt : ∃ t ∈ p.support, G.Adj r t)
    (htri : ∀ x ∈ C, ∀ t ∈ C, G.Adj r x → G.Adj x t → ¬G.Adj r t)
    (hsq : ∀ t ∈ C, t ≠ r → ∀ x ∈ C, ∀ y ∈ C, G.Adj r x → G.Adj x t →
      G.Adj r y → G.Adj y t → x = y) :
    ∃ x ∈ C, G.Adj r x ∧ ∀ t ∈ C, G.Adj x t → t = r := by
  classical
  by_contra! no
  let N := (G.neighborFinset r).filter (· ∉ p.support)
  let E := Finset.univ.filter fun t => t ∉ p.support ∧ Even (G.dist r t)
  have hdata (x : N) : G.Adj r x.val ∧ x.val ∈ C := by
    obtain ⟨hadj,ho⟩ := Finset.mem_filter.mp x.property
    have he := (G.mem_neighborFinset _ _).mp hadj
    exact ⟨he,hcl r hr _ he ho⟩
  have hex (x : N) : ∃ t ∈ C, G.Adj x.val t ∧ t ≠ r :=
    no x.val (hdata x).2 (hdata x).1
  choose f hf hfadj hfne using hex
  have fe (x : N) : f x ∈ E.erase r := by
    refine Finset.mem_erase.mpr ⟨hfne x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hout _ (hf x),?_⟩⟩
    exact even_of_two_step_nonedge G (hdata x).1 (hfadj x) (hfne x).symm
      (htri _ (hdata x).2 _ (hf x) (hdata x).1 (hfadj x))
  have hcard : N.card ≤ (E.erase r).card := by
    apply Finset.card_le_card_of_injective (f := fun x : N => (⟨f x,fe x⟩ : E.erase r))
    intro x y he
    have he' : f x = f y := congrArg Subtype.val he
    exact Subtype.ext (hsq _ (hf x) (hfne x) _ (hdata x).2 _ (hdata y).2 (hdata x).1
      (hfadj x) (hdata y).1 (he'.symm ▸ hfadj y))
  have hrE : r ∈ E := by simp [E,hout r hr]
  have hepos := Finset.card_pos.mpr ⟨r,hrE⟩
  rw [Finset.card_erase_of_mem hrE] at hcard
  have hub : E.card ≤ N.card := exterior_even_le_exterior_neighbors G h hσ p hp hm (hout r hr) hatt hdeg
  omega

end WrittenOnTheWallII.GraphConjecture189
