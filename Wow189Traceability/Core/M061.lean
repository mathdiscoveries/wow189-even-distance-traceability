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
public import Wow189Traceability.Core.M048
public import Wow189Traceability.Core.M049
public import Wow189Traceability.Core.M050
public import Wow189Traceability.Core.M051
public import Wow189Traceability.Core.M052
public import Wow189Traceability.Core.M053
public import Wow189Traceability.Core.M054
public import Wow189Traceability.Core.M055
public import Wow189Traceability.Core.M056
public import Wow189Traceability.Core.M057
public import Wow189Traceability.Core.M058
public import Wow189Traceability.Core.M059
public import Wow189Traceability.Core.M060

@[expose] public section

namespace Wow189Traceability.Core.M061

/-! Second-sphere packing for high exterior attachments. -/

namespace CriticalContactRadius

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Both flanks of each spaced contact lie in the second sphere. Keeping the
sphere in the conclusion makes the witnesses disjoint from all higher layers. -/
theorem contact_second_sphere (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {a b r : α} (p : G.Walk a b) (hp : p.IsPath)
    (out : r ∉ p.support)
    (margin : ∀ i ≤ p.length, G.Adj r (p.getVert i) → 1 ≤ i ∧ i < p.length)
    (sep : ∀ i j, i < j → j ≤ p.length → G.Adj r (p.getVert i) →
      G.Adj r (p.getVert j) → i + 3 ≤ j) :
    2 * ((G.neighborFinset r).filter (· ∈ p.support)).card ≤
      (univ.filter fun t => G.dist r t = 2).card := by
  classical
  let I := (range (p.length + 1)).filter (fun i => G.Adj r (p.getVert i))
  have data {i} (hi : i ∈ I) : 1 ≤ i ∧ i < p.length ∧ G.Adj r (p.getVert i) := by
    obtain ⟨le, edge⟩ := mem_filter.mp hi
    obtain ⟨pos, lt⟩ := margin i (Nat.le_of_lt_succ (mem_range.mp le)) edge
    exact ⟨pos, lt, edge⟩
  have count : I.card = ((G.neighborFinset r).filter (· ∈ p.support)).card := by
    apply card_bij (fun i _ => p.getVert i)
    · intro i hi
      exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (data hi).2.2, p.getVert_mem_support i⟩
    · intro i hi j hj eq
      exact path_getVert_inj G hp (data hi).2.1.le (data hj).2.1.le eq
    · intro v hv
      obtain ⟨adj, mem⟩ := mem_filter.mp hv
      obtain ⟨i,rfl,le⟩ := Walk.mem_support_iff_exists_getVert.mp mem
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),(G.mem_neighborFinset _ _).mp adj⟩,rfl⟩
  let J := (univ : Finset (Fin 2)) ×ˢ I
  let ix := fun z : Fin 2 × ℕ => z.2 - 1 + 2*z.1.val
  have flank {z : Fin 2 × ℕ} (hz : z ∈ J) :
      ix z ≤ p.length ∧ (ix z + 1 = z.2 ∨ ix z = z.2 + 1) := by
    have hi := data (mem_product.mp hz).2
    have hb := z.1.isLt
    dsimp [ix]
    omega
  have step {z} (hz : z ∈ J) : G.Adj (p.getVert z.2) (p.getVert (ix z)) := by
    rcases (flank hz).2 with eq | eq
    · have e := p.adj_getVert_succ (i := ix z) (by have := data (mem_product.mp hz).2; omega)
      rw [eq] at e
      exact e.symm
    · rw [eq]
      exact p.adj_getVert_succ (data (mem_product.mp hz).2).2.1
  have bound := card_le_card_of_injOn (s := J)
    (t := univ.filter fun t => G.dist r t = 2) (fun z => p.getVert (ix z)) (by
      intro z hz
      have hi := data (mem_product.mp hz).2
      have hj := flank hz
      have non : ¬ G.Adj r (p.getVert (ix z)) := by
        intro edge
        rcases hj.2 with eq | eq
        · have := sep (ix z) z.2 (by omega) hi.2.1.le edge hi.2.2
          omega
        · have := sep z.2 (ix z) (by omega) hj.1 hi.2.2 edge
          omega
      have lt := h.dist_triangle (u := r) (v := p.getVert z.2) (w := p.getVert (ix z))
      rw [G.dist_eq_one_iff_adj.mpr hi.2.2, G.dist_eq_one_iff_adj.mpr (step hz)] at lt
      have nz : G.dist r (p.getVert (ix z)) ≠ 0 := by
        intro e
        have eq := (G.dist_eq_zero_iff_eq_or_not_reachable.mp e).resolve_right (not_not.mpr (h r _))
        exact out (eq ▸ p.getVert_mem_support (ix z))
      have no : G.dist r (p.getVert (ix z)) ≠ 1 := fun e => non (G.dist_eq_one_iff_adj.mp e)
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      change G.dist r (p.getVert (ix z)) = 2
      exact Nat.le_antisymm lt (Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.pos_of_ne_zero nz) no.symm))) (by
      intro z hz w hw eq
      have same := path_getVert_inj G hp (flank hz).1 (flank hw).1 eq
      have u := data (mem_product.mp hz).2
      have v := data (mem_product.mp hw).2
      have a := (flank hz).2
      have b := (flank hw).2
      have c : z.2 = w.2 := by
        rcases lt_trichotomy z.2 w.2 with lt | eq | gt
        · have := sep _ _ lt v.2.1.le u.2.2 v.2.2
          omega
        · exact eq
        · have := sep _ _ gt u.2.1.le v.2.2 u.2.2
          omega
      apply Prod.ext _ c
      apply Fin.ext
      dsimp [ix] at same
      omega)
  simpa [J,card_product,count] using bound

/-- A full second sphere excludes distance four anywhere on a shortest path. -/
theorem radius_three_of_full_second_sphere (G : SimpleGraph α) (h : G.Connected)
    {r : α} (full : G.distEven r ≤ 1 + (univ.filter fun t => G.dist r t = 2).card) :
    ∀ t, G.dist r t ≤ 3 := by
  classical
  intro t
  by_contra! far
  obtain ⟨q,short⟩ := (h r t).exists_walk_length_eq_dist
  let x := q.getVert 4
  have ge := h.dist_triangle (u := r) (v := x) (w := t)
  have left := G.dist_le (q.take 4)
  have right := G.dist_le (q.drop 4)
  rw [Walk.take_length, Nat.min_eq_left (by omega)] at left
  rw [Walk.drop_length] at right
  change G.dist r x ≤ 4 at left
  change G.dist x t ≤ _ at right
  have dx : G.dist r x = 4 := by omega
  let S := univ.filter fun t => G.dist r t = 2
  have rx : r ≠ x := by intro eq; rw [← eq, G.dist_self] at dx; omega
  have newx : x ∉ S := by simp [S,dx]
  have newr : r ∉ insert x S := by simp [S,rx]
  have sub : insert r (insert x S) ⊆ univ.filter (fun t => Even (G.dist r t)) := by
    intro y hy
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hy with rfl | hy
    · simp
    rcases mem_insert.mp hy with rfl | hy
    · rw [dx]; decide
    · rw [(mem_filter.mp hy).2]; decide
  have cnt := card_le_card sub
  rw [card_insert_of_notMem newr,card_insert_of_notMem newx] at cnt
  change S.card + 1 + 1 ≤ G.distEven r at cnt
  change G.distEven r ≤ 1 + S.card at full
  omega

open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189

/-- At critical component order every high root on an exterior triangle has
exactly half the second-smallest degree in path contacts. Its entire second
sphere consists of their flanks and its eccentricity is at most three. -/
theorem critical_triangle_layers (G : SimpleGraph α) [Nontrivial α] [DecidableRel G.Adj]
    (h : G.Connected) {a b r : α} (p : G.Walk a b) (hp : p.IsPath)
    (C : Finset α) (hr : r ∈ C) (out : ∀ v ∈ C, v ∉ p.support)
    (closed : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C)
    (critical : 2 * C.card ≤ G.secondSmallestDegree + 2)
    (high : G.secondSmallestDegree ≤ G.degree r)
    (budget : G.distEven r ≤ 1 + G.secondSmallestDegree)
    (triangle : ∃ u ∈ C, ∃ v ∈ C, G.Adj r u ∧ G.Adj u v ∧ G.Adj r v)
    (inheritance : ∀ y ∈ C, G.secondSmallestDegree ≤ G.degree y →
      ∀ v ∈ C, ∀ t ∈ p.support, G.Adj v t → G.Adj y t)
    (margin : ∀ i ≤ p.length, G.Adj r (p.getVert i) → 1 ≤ i ∧ i < p.length)
    (gap : ∀ (u v : α) (q : G.Walk u v), q.IsPath → (∀ t ∈ q.support, t ∈ C) →
      ∀ {i j : ℕ}, i < j → j ≤ p.length → G.Adj (p.getVert i) u →
        G.Adj v (p.getVert j) → i + q.length + 2 ≤ j) :
    2 * ((G.neighborFinset r).filter (· ∈ p.support)).card = G.secondSmallestDegree ∧
    (univ.filter fun t => G.dist r t = 2).card = G.secondSmallestDegree ∧
    ∀ t, G.dist r t ≤ 3 := by
  classical
  obtain ⟨u,hu,v,hv,ru,uv,rv⟩ := triangle
  obtain ⟨y,hy,ry,yd⟩ : ∃ y ∈ C, G.Adj r y ∧ G.secondSmallestDegree ≤ G.degree y := by
    rcases le_max_iff.mp (secondSmallestDegree_le_max_degree G uv.ne) with ud | vd
    · exact ⟨u,hu,ru,ud⟩
    · exact ⟨v,hv,rv,vd⟩
  have sep {i j : ℕ} (lt : i < j) (le : j ≤ p.length)
      (lhs : G.Adj r (p.getVert i)) (rhs : G.Adj r (p.getVert j)) : i+3 ≤ j := by
    have right := inheritance y hy yd r hr _ (p.getVert_mem_support j) rhs
    have stay : ∀ t ∈ ry.toWalk.support, t ∈ C := by
      intro t ht
      simp only [SimpleGraph.Adj.toWalk, Walk.support_cons, Walk.support_nil,
        List.mem_cons, List.not_mem_nil, or_false] at ht
      exact ht.elim (fun eq => eq.symm ▸ hr) (fun eq => eq.symm ▸ hy)
    have len := gap r y ry.toWalk (by simp [ry.ne]) stay lt le lhs.symm right
    simpa [SimpleGraph.Adj.toWalk, Nat.add_assoc] using len
  let A := (G.neighborFinset r).filter (· ∈ p.support)
  have inside : (G.neighborFinset r).filter (· ∉ p.support) ⊆ C.erase r := by
    intro t ht
    obtain ⟨nbr,np⟩ := mem_filter.mp ht
    have edge := (G.mem_neighborFinset _ _).mp nbr
    exact mem_erase.mpr ⟨edge.ne.symm, closed r hr t edge np⟩
  have ci := card_le_card inside
  rw [card_erase_of_mem hr] at ci
  have part := card_filter_add_card_filter_not (s := G.neighborFinset r) (· ∈ p.support)
  rw [G.card_neighborFinset_eq_degree] at part
  change A.card + _ = _ at part
  have pos := card_pos.mpr (show C.Nonempty from ⟨r, hr⟩)
  have many : G.secondSmallestDegree ≤ 2*A.card := by omega
  let S := univ.filter fun t => G.dist r t = 2
  have pack : 2*A.card ≤ S.card :=
    contact_second_sphere G h p hp (out r hr) margin (fun _ _ => sep)
  have fresh : r ∉ S := by simp [S]
  have sub : insert r S ⊆ univ.filter (fun t => Even (G.dist r t)) := by
    intro t ht
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_insert.mp ht with rfl | ht
    · simp
    · rw [(mem_filter.mp ht).2]; decide
  have cnt := card_le_card sub
  rw [card_insert_of_notMem fresh] at cnt
  change S.card+1 ≤ G.distEven r at cnt
  refine ⟨show 2*A.card = _ by omega, show S.card = _ by omega, ?_⟩
  apply radius_three_of_full_second_sphere G h
  change G.distEven r ≤ 1 + S.card
  omega

end CriticalContactRadius

#print axioms CriticalContactRadius.critical_triangle_layers
