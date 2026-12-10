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
public import Wow189Traceability.Core.M045
public import Wow189Traceability.Core.M046
public import Wow189Traceability.Core.M047

@[expose] public section

namespace Wow189Traceability.Core.M048

/-! Order and component bounds at two contacts of a unique omitted vertex. -/

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M034.WrittenOnTheWallII.GraphConjecture189

namespace TwoContactOrder
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- If the two contacts separate two sets that both attach to them, each set has
more than σ vertices. The order bound also applies without separation. -/
theorem two_contact_order_and_block_sizes
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z x y : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support)
    (xy : x ≠ y) (zx : G.Adj z x) (zy : G.Adj z y)
    (two : ∀ v, G.Adj z v → v = x ∨ v = y) :
    Fintype.card α ≤ 3 * G.secondSmallestDegree + 1 ∧
    ∀ C : Finset α, C.Nonempty → (∀ v ∈ C, v ≠ z ∧ ¬ G.Adj z v) →
      (∀ v ∈ C, ∀ w, G.Adj v w → w ∈ C ∨ G.Adj z w) →
      (∃ t, t ∉ C ∧ t ≠ z ∧ ¬ G.Adj z t ∧ (G.Adj x t ∨ G.Adj y t)) →
      G.secondSmallestDegree < C.card := by
  classical
  let E (v : α) := univ.filter fun w => Even (G.dist v w)
  have even2 {a b c} (ab : G.Adj a b) (bc : G.Adj b c) (ne : a ≠ c) (ac : ¬ G.Adj a c) :
      c ∈ E a := mem_filter.mpr ⟨mem_univ _,even_of_two_step_nonedge G ab bc ne ac⟩
  have diag (v) : v ∈ E v := by simp [E]
  have cap (v) : (E v).card ≤ 1 + G.secondSmallestDegree := hσ v
  have privateNbr {u v : α} (zu : G.Adj z u)
      (only : ∀ w, G.Adj z w → w = u ∨ w = v) :
      ∃ w, w ≠ z ∧ ¬ G.Adj z w ∧ ¬ G.Adj u w ∧ G.Adj v w ∧ w ∈ E z := by
    obtain ⟨k,w,zk,kw,wz,az,au⟩ := exists_missed_second_neighbor_of_unique_omission
      G h hσ p hp hm hz hall zu
    rcases only k zk with rfl | rfl
    · exact (au kw).elim
    · exact ⟨w,wz,az,au,kw,even2 zk kw wz.symm az⟩
  obtain ⟨r,rz,zr,xr,yr,re⟩ := privateNbr zx two
  obtain ⟨s,sz,zs,ys,xs,se⟩ := privateNbr zy (fun w hw => (two w hw).symm)
  have rs : r ≠ s := fun eq => xr (eq ▸ xs)
  have cov : (univ : Finset α) ⊆ E z ∪ (E x ∪ E y) := by
    intro t _
    by_cases ev : Even (G.dist z t)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ev⟩)
    obtain ⟨q,hq⟩ := (h z t).exists_walk_length_eq_dist
    cases q with
    | nil => simp at ev
    | @cons _ w _ zw rem =>
      have lo := h.dist_triangle (u := z) (v := w) (w := t)
      rw [G.dist_eq_one_iff_adj.mpr zw] at lo
      have hi := G.dist_le rem
      rw [Walk.length_cons] at hq
      have dt : G.dist z t = G.dist w t + 1 := by omega
      rw [dt,Nat.even_add_one] at ev
      have ew : t ∈ E w := mem_filter.mpr ⟨mem_univ _,Classical.not_not.mp ev⟩
      rcases two w zw with rfl | rfl
      · exact mem_union_right _ (mem_union_left _ ew)
      · exact mem_union_right _ (mem_union_right _ ew)
  have pair {a b : α} {S : Finset α} (ne : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) : 2 ≤ S.card := by
    have sub : {a,b} ⊆ S := insert_subset ha (singleton_subset_iff.mpr hb)
    simpa [ne] using card_le_card sub
  have order : Fintype.card α ≤ 3 * G.secondSmallestDegree + 1 := by
    have cnt := card_le_card cov
    rw [card_univ] at cnt
    have cs := card_union_add_card_inter (E z) (E x ∪ E y)
    have cp := card_union_add_card_inter (E x) (E y)
    have := cap z
    have := cap x
    have := cap y
    by_cases adj : G.Adj x y
    · have wr : r ∈ E x := even2 adj yr (fun eq => zr (eq ▸ zx))
          xr
      have ws : s ∈ E y := even2 adj.symm xs (fun eq => zs (eq ▸ zy)) ys
      have := pair rs (mem_inter.mpr ⟨re,mem_union_left _ wr⟩ : r ∈ E z ∩ (E x ∪ E y))
        (mem_inter.mpr ⟨se,mem_union_right _ ws⟩)
      omega
    · have ex := even2 zx.symm zy xy adj
      have ey := even2 zy.symm zx xy.symm (fun he => adj he.symm)
      have := pair xy (mem_inter.mpr ⟨diag x,ey⟩ : x ∈ E x ∩ E y)
        (mem_inter.mpr ⟨ex,diag y⟩)
      omega
  refine ⟨order,?_⟩
  intro C nonempty out closed outside
  by_contra! small
  have low := degree_lt_second_of_unique_omission G h hσ p hp hm hz hall
  have high {v} (hv : v ∈ C) : G.secondSmallestDegree ≤ G.degree v := by
    have := secondSmallestDegree_le_max_degree G (out v hv).1
    omega
  have pos := card_pos.mpr nonempty
  have inE : C ⊆ E z := by
    intro v hv
    have has : ∃ w, G.Adj v w ∧ w ∉ C := by
      by_contra! all
      have sub : G.neighborFinset v ⊆ C.erase v := fun w hw => by
        have vw := (G.mem_neighborFinset _ _).mp hw
        exact mem_erase.mpr ⟨vw.ne.symm,all w vw⟩
      have := card_le_card sub
      rw [G.card_neighborFinset_eq_degree,card_erase_of_mem hv] at this
      have := high hv
      omega
    obtain ⟨w,vw,hw⟩ := has
    exact even2 ((closed v hv w vw).resolve_left hw) vw.symm (out v hv).1.symm (out v hv).2
  have zn : z ∉ C := fun hz => (out _ hz).1 rfl
  obtain ⟨t,tn,tz,zt,att⟩ := outside
  have te : t ∈ E z := att.elim (fun e => even2 zx e tz.symm zt) (fun e => even2 zy e tz.symm zt)
  have inc : insert z (insert t C) ⊆ E z := insert_subset (diag z) (insert_subset te inE)
  have ci := card_le_card inc
  rw [card_insert_of_notMem (by simp [tz.symm,zn]),card_insert_of_notMem tn] at ci
  have ce := cap z
  have both {v} (hv : v ∈ C) {u w : α} (only : ∀ b, G.Adj z b → b = u ∨ b = w) :
      G.Adj u v := by
    by_contra non
    have sub : G.neighborFinset v ⊆ insert w (C.erase v) := by
      intro t ht
      have vt := (G.mem_neighborFinset _ _).mp ht
      rcases closed v hv t vt with mem | contact
      · exact mem_insert_of_mem (mem_erase.mpr ⟨vt.ne.symm,mem⟩)
      rcases only t contact with rfl | rfl
      · exact (non vt.symm).elim
      · exact mem_insert_self _ _
    have cnt := (card_le_card sub).trans (card_insert_le _ _)
    rw [G.card_neighborFinset_eq_degree,card_erase_of_mem hv] at cnt
    have := high hv
    omega
  have rn : r ∉ C := fun hr => xr (both hr two)
  have sn : s ∉ C := fun hs => ys (both hs (fun v hv => (two v hv).symm))
  have inc2 : insert z (insert r (insert s C)) ⊆ E z :=
    insert_subset (diag z) (insert_subset re (insert_subset se inE))
  have cnt := card_le_card inc2
  rw [card_insert_of_notMem (by simp [rz.symm,sz.symm,zn]),
    card_insert_of_notMem (by simp [rs,rn]),card_insert_of_notMem sn] at cnt
  obtain ⟨v,hv⟩ := nonempty
  have sub : G.neighborFinset v ⊆ insert x (insert y (C.erase v)) := by
    intro w hw
    have vw := (G.mem_neighborFinset _ _).mp hw
    rcases closed v hv w vw with hw | hw
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨vw.ne.symm,hw⟩))
    rcases two w hw with rfl | rfl <;> simp
  have h1 := card_le_card sub
  rw [G.card_neighborFinset_eq_degree] at h1
  have h2 := card_insert_le x (insert y (C.erase v))
  have h3 := card_insert_le y (C.erase v)
  rw [card_erase_of_mem hv] at h3
  have := high hv
  omega

end TwoContactOrder
