/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Geodesic.M001
public import Wow189Traceability.Geodesic.M002
public import Wow189Traceability.Geodesic.M003
public import Wow189Traceability.Geodesic.M004
public import Wow189Traceability.Geodesic.M005
public import Wow189Traceability.Geodesic.M006
public import Wow189Traceability.Geodesic.M007
public import Wow189Traceability.Geodesic.M008
public import Wow189Traceability.Geodesic.M009

@[expose] public section

namespace Wow189Traceability.Geodesic.M011

/-! Cut-vertex glue for `traceable_two_sides`: two components after deleting
`v` give two branches attached at `v`, each of order at most `2σ`. -/

namespace Wow189TwoSides
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M006.Wow189Cut (Attached branch_entry)

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Exactly two components after deleting `v` give two disjoint branches
attached at `v` that cover every other vertex. -/
theorem two_branches (v : V)
    (hc : Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent = 2) :
    ∃ A B : Finset V, Attached (G := G) v A ∧ Attached (G := G) v B ∧
      Disjoint A B ∧ ∀ w, w ≠ v → w ∈ A ∨ w ∈ B := by
  classical
  let H := G.induce {w : V | w ≠ v}
  have h2 : Fintype.card H.ConnectedComponent = 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact hc
  let e : Fin 2 ≃ H.ConnectedComponent := (Fintype.equivFinOfCardEq h2).symm
  let part (c : H.ConnectedComponent) := Finset.univ.filter
    (fun w : V => ∃ hw : w ≠ v, H.connectedComponentMk ⟨w,hw⟩ = c)
  have mem (c : H.ConnectedComponent) (w : V) :
      w ∈ part c ↔ ∃ hw : w ≠ v, H.connectedComponentMk ⟨w,hw⟩ = c := by
    simp [part]
  have att (c : H.ConnectedComponent) : Attached (G := G) v (part c) := by
    refine ⟨by simp [mem], ?_, ?_⟩
    · obtain ⟨x,hx⟩ := c.exists_rep
      exact ⟨x.val,(mem _ _).mpr ⟨x.property,hx⟩⟩
    · intro x hx y hxy
      by_cases hy : y = v
      · exact Or.inr hy
      obtain ⟨hx',hm⟩ := (mem _ _).mp hx
      have adj : H.Adj ⟨x,hx'⟩ ⟨y,hy⟩ := hxy
      exact Or.inl ((mem _ _).mpr
        ⟨hy,(ConnectedComponent.connectedComponentMk_eq_of_adj adj).symm.trans hm⟩)
  refine ⟨part (e 0), part (e 1), att _, att _, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,ha⟩ := (mem _ _).mp hx
    obtain ⟨_,hb⟩ := (mem _ _).mp hy
    exact absurd (e.injective (ha.symm.trans hb)) (by decide)
  · intro w hw
    have hk : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases hk (e.symm (H.connectedComponentMk ⟨w,hw⟩)) with hk | hk
    · left
      exact (mem _ _).mpr ⟨hw,by rw [← hk, Equiv.apply_symm_apply]⟩
    · right
      exact (mem _ _).mpr ⟨hw,by rw [← hk, Equiv.apply_symm_apply]⟩

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
/-- Adding the separator to a branch gives a set that meets its
complement only through `v`. -/
lemma closed_side {v : V} {A : Finset V} [DecidableEq V]
    (hA : Attached (G := G) v A) :
    ∀ x ∈ insert v A, ∀ y ∉ insert v A, G.Adj x y → x = v := by
  intro x hx y hy he
  rcases Finset.mem_insert.mp hx with rfl | hx
  · rfl
  · exfalso
    rcases hA.2.2 x hx y he with h | rfl
    · exact hy (Finset.mem_insert_of_mem h)
    · exact hy (Finset.mem_insert_self _ _)

/-- A branch facing a second disjoint branch at the same vertex has order
at most `2σ`. -/
theorem side_card_le [Nontrivial V] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {v : V} {A B : Finset V}
    (hA : Attached (G := G) v A) (hB : Attached (G := G) v B) (hAB : Disjoint A B) :
    A.card ≤ 2 * G.secondSmallestDegree := by
  obtain ⟨u,hu,he⟩ := branch_entry h hB
  have huv : u ≠ v := fun e => hB.1 (e ▸ hu)
  have huA : u ∉ A := fun hm => Finset.disjoint_left.mp hAB hm hu
  have bound := _root_.Wow189Traceability.Geodesic.M006.Wow189Cut.outside_bound h hs
    (insert v A) (Finset.mem_insert_self v A) (u := u)
    (by simp [huv,huA]) he (closed_side hA)
  rw [Finset.card_insert_of_notMem hA.1] at bound
  omega

/-- The two branches together with the separator account for every vertex. -/
theorem card_split {v : V} {A B : Finset V}
    (hA : Attached (G := G) v A) (hB : Attached (G := G) v B) (hAB : Disjoint A B)
    (cover : ∀ w, w ≠ v → w ∈ A ∨ w ∈ B) :
    A.card + B.card + 1 = Fintype.card V := by
  have eq : insert v (A ∪ B) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro w
    by_cases hw : w = v
    · exact hw ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (cover w hw))
  have hv : v ∉ A ∪ B := by simp [hA.1,hB.1]
  rw [← Finset.card_univ, ← eq, Finset.card_insert_of_notMem hv,
    Finset.card_union_of_disjoint hAB]

/-- Under the even-distance bound, a two-branch cut forces
`n ≤ 4σ + 1`, and each branch has at least `n - 1 - 2σ` vertices. -/
theorem two_side_bounds [Nontrivial V] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {v : V} {A B : Finset V}
    (hA : Attached (G := G) v A) (hB : Attached (G := G) v B) (hAB : Disjoint A B)
    (cover : ∀ w, w ≠ v → w ∈ A ∨ w ∈ B) :
    Fintype.card V ≤ 4 * G.secondSmallestDegree + 1 ∧
      Fintype.card V ≤ A.card + 2 * G.secondSmallestDegree + 1 ∧
      Fintype.card V ≤ B.card + 2 * G.secondSmallestDegree + 1 := by
  have a := side_card_le h hs hA hB hAB
  have b := side_card_le h hs hB hA hAB.symm
  have c := card_split hA hB hAB cover
  omega

end Wow189TwoSides
