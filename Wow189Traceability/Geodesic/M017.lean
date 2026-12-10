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
public import Wow189Traceability.Geodesic.M011
public import Wow189Traceability.Geodesic.M012
public import Wow189Traceability.Geodesic.M013
public import Wow189Traceability.Geodesic.M014
public import Wow189Traceability.Geodesic.M015
public import Wow189Traceability.Geodesic.M016

@[expose] public section

namespace Wow189Traceability.Geodesic.M017

/-! Contacts of the exceptional vertex and the prescribed endpoint on a cut side. -/
namespace Wow189Contacts
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M006.Wow189Cut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
variable {v x : V} {A B : Finset V}

theorem exceptional_contact (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (ha : Attached (G := G) v A) (hb : Attached (G := G) v B)
    (ab : Disjoint A B) (hx : x ∈ A) (nonempty : (A.erase x).Nonempty) :
    ∃ w ∈ A.erase x, G.Adj x w := by
  classical
  by_contra! miss
  have only {y : V} (e : G.Adj x y) : y = v := by
    apply (ha.2.2 x hx y e).resolve_left
    exact fun hy => miss y (Finset.mem_erase.mpr ⟨e.ne.symm,hy⟩) e
  have one : Attached (G := G) v {x} := by
    refine ⟨by simpa using (show v ≠ x from fun e => ha.1 (e ▸ hx)), by simp, ?_⟩
    intro a ha' b e
    obtain rfl : a = x := Finset.mem_singleton.mp ha'
    exact Or.inr (only e)
  have rest : Attached (G := G) v (A.erase x) := by
    refine ⟨fun hv => ha.1 (Finset.mem_of_mem_erase hv),nonempty,?_⟩
    intro a hm b e
    rcases ha.2.2 a (Finset.mem_of_mem_erase hm) b e with bin | eq
    · left
      apply Finset.mem_erase.mpr
      refine ⟨?_,bin⟩
      rintro rfl
      exact ha.1 (only e.symm ▸ Finset.mem_of_mem_erase hm)
    · exact Or.inr eq
  exact no_three_branches h hs one rest hb (by simp)
    (by simpa using Finset.disjoint_left.mp ab hx) (ab.mono_left (Finset.erase_subset _ _))

/-- With v and x nonadjacent, distinct contacts exist unless the middle set is a singleton. -/
theorem distinct_contacts (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (ha : Attached (G := G) v A) (hb : Attached (G := G) v B)
    (ab : Disjoint A B) (hx : x ∈ A) (nonempty : (A.erase x).Nonempty)
    (vx : ¬ G.Adj v x) :
    (∃ u ∈ A.erase x, ∃ w ∈ A.erase x, u ≠ w ∧ G.Adj v u ∧ G.Adj x w) ∨
    ∃ u, A.erase x = {u} ∧ G.Adj v u ∧ G.Adj x u := by
  classical
  obtain ⟨u,hu,vu⟩ := branch_entry h ha
  have ux : u ≠ x := fun e => vx (e ▸ vu)
  have ku := Finset.mem_erase.mpr ⟨ux,hu⟩
  obtain ⟨w,kw,xw⟩ := exceptional_contact h hs ha hb ab hx nonempty
  by_cases good : ∃ a ∈ A.erase x, ∃ b ∈ A.erase x, a ≠ b ∧ G.Adj v a ∧ G.Adj x b
  · exact Or.inl good
  have eq : u = w := by_contra fun ne => good ⟨u,ku,w,kw,ne,vu,xw⟩
  subst w
  have vuniq {y : V} (hy : y ∈ A.erase x) (e : G.Adj v y) : y = u :=
    by_contra fun ne => good ⟨y,hy,u,ku,ne,e,xw⟩
  have xuniq {y : V} (hy : y ∈ A.erase x) (e : G.Adj x y) : y = u :=
    by_contra fun ne => good ⟨u,ku,y,hy,Ne.symm ne,vu,e⟩
  right
  refine ⟨u,?_,vu,xw⟩
  apply Finset.eq_singleton_iff_unique_mem.mpr
  refine ⟨ku,?_⟩
  intro y hy
  by_contra yu
  let D := (A.erase x).erase u
  have one : Attached (G := G) u {x} := by
    refine ⟨by simpa using ux,by simp,?_⟩
    intro a hm b e
    obtain rfl : a = x := Finset.mem_singleton.mp hm
    rcases ha.2.2 _ hx b e with bin | rfl
    · exact Or.inr (xuniq (Finset.mem_erase.mpr ⟨e.ne.symm,bin⟩) e)
    · exact (vx e.symm).elim
  have rest : Attached (G := G) u D := by
    refine ⟨by simp [D],⟨y,Finset.mem_erase.mpr ⟨yu,hy⟩⟩,?_⟩
    intro a hm b e
    obtain ⟨au,ak⟩ := Finset.mem_erase.mp hm
    rcases ha.2.2 a (Finset.mem_of_mem_erase ak) b e with bin | rfl
    · by_cases bu : b = u
      · exact Or.inr bu
      · exact Or.inl (Finset.mem_erase.mpr ⟨bu,Finset.mem_erase.mpr
          ⟨fun bx => au (xuniq ak (bx ▸ e.symm)),bin⟩⟩)
    · exact (au (vuniq ak e.symm)).elim
  have outside : Attached (G := G) u Aᶜ := by
    refine ⟨by simpa using hu,⟨v,Finset.mem_compl.mpr ha.1⟩,?_⟩
    intro a hm b e
    by_cases bin : b ∈ A
    · obtain rfl := (ha.2.2 b bin a e.symm).resolve_left (Finset.mem_compl.mp hm)
      exact Or.inr (vuniq (Finset.mem_erase.mpr ⟨fun bx => vx (bx ▸ e),bin⟩) e)
    · exact Or.inl (Finset.mem_compl.mpr bin)
  apply no_three_branches h hs one rest outside
  · simp [D]
  · simpa using hx
  · exact Finset.disjoint_left.mpr fun a hm co =>
      Finset.mem_compl.mp co (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))

end Wow189Contacts
