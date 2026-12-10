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

@[expose] public section

namespace Wow189Traceability.Core.M045

/-! Short odd cycles at the edges incident to a unique omitted vertex. -/

open SimpleGraph Finset

namespace OmissionCycles

open _root_.Wow189Traceability.Core.M027.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M031.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M040.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} {G : SimpleGraph α}

private theorem close_path {z x : α} (e : G.Adj z x) (q : G.Walk x z)
    (path : q.IsPath) (len : q.length ≠ 1) : (Walk.cons e q).IsCycle := by
  apply Path.cons_isCycle ⟨q, path⟩ e
  intro he
  exact len (path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he))

private theorem steps {v t : α} (h : G.Connected) (ht : G.dist v t = 3) :
    ∃ a b, G.Adj v a ∧ G.Adj a b ∧ G.Adj b t ∧ G.dist a t = 2 ∧ G.dist b t = 1 := by
  obtain ⟨q,hq⟩ := (h v t).exists_walk_length_eq_dist
  rw [ht] at hq
  cases q with
  | nil => simp at hq
  | @cons _ a _ ea q =>
    cases q with
    | nil => simp at hq
    | @cons _ b _ eb q =>
      cases q with
      | nil => simp at hq
      | cons ec q =>
        cases q with
        | cons _ _ => simp at hq
        | nil =>
          refine ⟨a,b,ea,eb,ec,?_,G.dist_eq_one_iff_adj.mpr ec⟩
          have lo := h.dist_triangle (u := v) (v := a) (w := t)
          rw [G.dist_eq_one_iff_adj.mpr ea, ht] at lo
          have hi := G.dist_le (Walk.cons eb (Walk.cons ec Walk.nil))
          simp only [Walk.length_cons, Walk.length_nil] at hi
          omega

private theorem cycles_through_midpoint {z x t : α} (h : G.Connected) (e : G.Adj z x)
    (free : ∀ v, G.Adj x v → ¬ G.Adj z v) (hz : G.dist z t = 3) (hx : G.dist x t = 3) :
    (∃ c : G.Walk z z, c.IsCycle ∧ c.getVert 1 = x ∧ c.length = 5) ∨
    ∃ c : G.Walk z z, c.IsCycle ∧ c.getVert 1 = x ∧ c.length = 7 ∧ c.getVert 4 = t := by
  obtain ⟨a,b,xa,ab,bt,da,db⟩ := steps h hx
  obtain ⟨u,v,zu,uv,vt,du,dv⟩ := steps h hz
  have hau : a ≠ u := fun eq => free a xa (eq ▸ zu)
  have hzx := e.ne
  have dt := G.dist_self (v := t)
  by_cases hb : b = v
  · subst v
    let q := Walk.cons xa (Walk.cons ab (Walk.cons uv.symm (Walk.cons zu.symm Walk.nil)))
    have path : q.IsPath := by
      simp [q, Walk.isPath_def]
      grind (splits := 32)
    exact Or.inl ⟨_,close_path e q path (by simp [q]),rfl,rfl⟩
  · let q := Walk.cons xa (Walk.cons ab (Walk.cons bt (Walk.cons vt.symm
        (Walk.cons uv.symm (Walk.cons zu.symm Walk.nil)))))
    have path : q.IsPath := by
      simp [q, Walk.isPath_def]
      grind (splits := 32)
    exact Or.inr ⟨_,close_path e q path (by simp [q]),rfl,rfl,rfl⟩

/-- Every edge from the unique omission lies on a triangle or pentagon, or on heptagons
with at least as many distinct opposite vertices as the degree of the omission. -/
theorem short_odd_cycles_at_each_unique_omission_edge
    [Fintype α] [DecidableEq α] [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z x : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support) (e : G.Adj z x) :
    (∃ c : G.Walk z z, c.IsCycle ∧ c.getVert 1 = x ∧ (c.length = 3 ∨ c.length = 5)) ∨
    ∃ T : Finset α, G.degree z ≤ T.card ∧ ∀ t ∈ T, ∃ c : G.Walk z z,
      c.IsCycle ∧ c.getVert 1 = x ∧ c.length = 7 ∧ c.getVert 4 = t := by
  classical
  by_cases short : ∃ c : G.Walk z z, c.IsCycle ∧ c.getVert 1 = x ∧
      (c.length = 3 ∨ c.length = 5)
  · exact Or.inl short
  have free (v) (xv : G.Adj x v) (zv : G.Adj z v) : False := by
    let q := Walk.cons xv (Walk.cons zv.symm Walk.nil)
    have path : q.IsPath := by simp [q, Walk.isPath_def, xv.ne, zv.ne.symm, e.ne.symm]
    exact short ⟨_,close_path e q path (by simp [q]),rfl,Or.inl rfl⟩
  obtain ⟨_,_,_,_,radius,_⟩ := unique_gateway_of_triangle_free_contact G h hσ p hp hm hz hall e free
  let Q := univ.filter fun w => G.dist z w = G.dist x w
  let E := univ.filter fun w => G.dist z w = G.dist x w ∧ Even (G.dist z w)
  let T := Q \ E
  have cap := card_add_twice_even_eq_le_of_adj G h hσ e
  change Fintype.card α + 2 * E.card ≤ 2 + 2 * G.secondSmallestDegree + Q.card at cap
  have n := card_le_univ (insert z p.support.toFinset)
  rw [card_insert_of_notMem (by simpa using hz),List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support] at n
  have gap := unique_omission_degree_gap G h hσ p hp hm hz hall
  have sub : E ⊆ Q := fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩
  have split : T.card + E.card = Q.card := card_sdiff_add_card_eq_card sub
  refine Or.inr ⟨T,by omega,?_⟩
  intro t ht
  obtain ⟨eqt,miss⟩ := mem_sdiff.mp ht
  have eq := (mem_filter.mp eqt).2
  have odd : ¬ Even (G.dist z t) := fun ev => miss (mem_filter.mpr ⟨mem_univ _, eq, ev⟩)
  have one : G.dist z t ≠ 1 := by
    intro e1
    exact free t (G.dist_eq_one_iff_adj.mp (eq ▸ e1)) (G.dist_eq_one_iff_adj.mp e1)
  have ht3 : G.dist z t = 3 := by
    have bound := radius t
    have nz : G.dist z t ≠ 0 := fun hn => odd (by simp [hn])
    have nt : G.dist z t ≠ 2 := fun hn => odd (by simp [hn])
    omega
  rcases cycles_through_midpoint h e free ht3 (eq ▸ ht3) with ⟨c,hc,cx,c5⟩ | h7
  · exact (short ⟨c,hc,cx,Or.inr c5⟩).elim
  · exact h7

end OmissionCycles
