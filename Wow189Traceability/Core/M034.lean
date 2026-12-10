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

@[expose] public section

namespace Wow189Traceability.Core.M034

/-! Distinct branches at contacts of a uniquely missed vertex. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M027.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Every neighbor x of a uniquely omitted vertex z misses a vertex
at distance two from z. Otherwise all vertices outside the closed neighborhood
of z have a shortest path from z starting with x. -/
theorem exists_missed_second_neighbor_of_unique_omission
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support)
    {x : α} (hzx : G.Adj z x) :
    ∃ y w, G.Adj z y ∧ G.Adj y w ∧ w ≠ z ∧ ¬ G.Adj z w ∧ ¬ G.Adj x w := by
  classical
  by_contra! dominates
  let E := fun t => Finset.univ.filter fun v : α => Even (G.dist t v)
  have route (t : α) (hne : t ≠ z) (hn : ¬ G.Adj z t) :
      G.dist z t = G.dist x t + 1 := by
    obtain ⟨q,hq⟩ := (h z t).exists_walk_length_eq_dist
    cases q with
    | nil => exact (hne rfl).elim
    | @cons z y t hzy rem =>
      cases rem with
      | nil => exact (hn hzy).elim
      | @cons y w t hyw rest =>
        simp only [Walk.length_cons] at hq
        have hwz : w ≠ z := by
          rintro rfl
          have := G.dist_le rest
          omega
        have hzw : ¬G.Adj z w := by
          intro he
          have hh := G.dist_le (Walk.cons he rest)
          rw [Walk.length_cons] at hh
          omega
        have hxt := G.dist_le (Walk.cons (dominates y w hzy hyw hwz hzw) rest)
        rw [Walk.length_cons] at hxt
        have hzt := h.dist_triangle (u := z) (v := x) (w := t)
        rw [G.dist_eq_one_iff_adj.mpr hzx] at hzt
        omega
  have cover : (univ : Finset α) ⊆ (E z ∪ E x) ∪ (G.neighborFinset z).erase x := by
    intro t _
    by_cases htz : t = z
    · subst t
      simp [E]
    by_cases htx : t = x
    · subst t
      simp [E]
    by_cases hzt : G.Adj z t
    · exact mem_union_right _ (mem_erase.mpr ⟨htx,(G.mem_neighborFinset _ _).mpr hzt⟩)
    apply mem_union_left
    by_cases e : Even (G.dist x t)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_univ _,by rwa [route t htz hzt,Nat.even_add_one]⟩
  have hc := (card_le_card cover).trans (card_union_le _ _)
  have hu := card_union_le (E z) (E x)
  rw [card_univ,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hzx),
    G.card_neighborFinset_eq_degree] at hc
  have ep (v : α) : (E v).card = G.distEven v := rfl
  rw [ep,ep] at hu
  have hs := card_le_univ (insert z p.support.toFinset)
  rw [card_insert_of_notMem (by simpa using hz),List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support] at hs
  have hgap := unique_omission_degree_gap G h hσ p hp hm hz hall
  have := hσ z
  have := hσ x
  have := hzx.degree_pos_left
  omega

end WrittenOnTheWallII.GraphConjecture189
