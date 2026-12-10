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

@[expose] public section

namespace Wow189Traceability.Core.M012

/-! Parity and path length at an omitted edge with a degree-two endpoint. -/
namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M002.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
theorem two_vertices_to_each_end_of_missed_edge (G : SimpleGraph α)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    {i : ℕ} (hi : i ≤ p.length) (hx : G.Adj z (p.getVert i)) :
    2 ≤ i ∧ i + 2 ≤ p.length := by
  have hdrop : (p.drop i).support ⊆ p.support := by
    rw [Walk.drop_support_eq_support_drop_min]; exact List.drop_subset ..
  have htake : (p.take i).support ⊆ p.support := by
    rw [Walk.support_take]; exact List.take_subset ..
  have hq := Walk.IsPath.cons (h := hx) (hp.drop i) (fun h => hz (hdrop h))
  have hwq : w ∉ (Walk.cons hx (p.drop i)).support := by
    exact fun hh => (List.mem_cons.mp hh).elim hzw.ne.symm (fun H => hw (hdrop H))
  have hm₁ := hm w b _ (Walk.IsPath.cons (h := hzw.symm) hq hwq)
  have hr := (hp.take i).concat (fun h => hz (htake h)) hx.symm
  have hwr : w ∉ ((p.take i).concat hx.symm).support := by
    simp [Walk.support_concat,hzw.ne.symm,show w ∉ (p.take i).support from fun h => hw (htake h)]
  have hm₂ := hm a w _ (hr.concat hwr hzw)
  simp only [Walk.length_cons,Walk.drop_length] at hm₁
  simp only [Walk.length_concat,Walk.take_length, Nat.min_eq_left hi] at hm₂
  omega

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
theorem even_of_two_step_nonedge (G : SimpleGraph α) {z x y : α}
    (hx : G.Adj z x) (hy : G.Adj x y) (hne : z ≠ y) (hn : ¬ G.Adj z y) :
    Even (G.dist z y) := by
  let q := Walk.cons hx (Walk.cons hy Walk.nil)
  have hl : G.dist z y ≤ 2 := by simpa [q] using G.dist_le q
  have h₀ : G.dist z y ≠ 0 := fun H => ((G.dist_eq_zero_iff_eq_or_not_reachable.mp H).elim
    hne (fun f => f ⟨q⟩))
  have h₁ : G.dist z y ≠ 1 := fun H => hn (G.dist_eq_one_iff_adj.mp H)
  exact ⟨1,by omega⟩

omit [Nontrivial α] in
theorem dist_succ_of_attached_pair (G : SimpleGraph α) (h : G.Connected)
    {z w x v : α} (hx : G.Adj z x) (hvx : v ≠ x) (hvz : v ≠ z) (hvw : v ≠ w)
    (hzc : ∀ y, G.Adj z y → y = x ∨ y = w)
    (hwc : ∀ y, G.Adj w y → y = x ∨ y = z) : G.dist z v = 1 + G.dist x v := by
  apply dist_eq_one_add_dist_across_cut G h x hx.ne hvx hx.symm
  rintro ⟨r⟩
  have hstay : ∀ {s t : {u : α // u ≠ x}}
      (q : (G.induce {u : α | u ≠ x}).Walk s t), s.val = z ∨ s.val = w →
      t.val = z ∨ t.val = w := by
    intro s t q
    induction q with
    | nil => exact id
    | @cons s k t hsk tail ih =>
      intro hs
      apply ih
      change G.Adj s.val k.val at hsk
      rcases hs with hh | hh
      · exact Or.inr ((hzc _ (hh ▸ hsk)).resolve_left k.property)
      · exact Or.inl ((hwc _ (hh ▸ hsk)).resolve_left k.property)
  exact (hstay r (Or.inl rfl)).elim hvz hvw

open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M010.WrittenOnTheWallII.GraphConjecture189

/-- In the residual degree-two case, the two flanks exhaust the distance-two
sphere. The sole attachment separates the exterior edge, leaving only a
five-vertex path. Its two endpoints would both have degree one. -/
theorem impossible_degree_two_missed_pair
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    (hs : secondSmallestDegree G = 2)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    (hall : ∀ v, v ≠ z → v ≠ w → v ∈ p.support)
    (hd : G.degree z = 2) : False := by
  classical
  have hex : ∃ x ∈ p.support, G.Adj z x := by
    by_contra! hbad
    have hsub : G.neighborFinset z ⊆ {w} := by
      intro y hy
      have hb := (G.mem_neighborFinset z y).mp hy
      by_contra hny
      have hne : y ≠ w := by simpa using hny
      exact hbad y (hall y hb.ne.symm hne) hb
    have hc := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, Finset.card_singleton] at hc
    omega
  obtain ⟨x,hxp,hzx⟩ := hex
  obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hxp
  let x := p.getVert i
  let L := p.getVert (i-1)
  let R := p.getVert (i+1)
  have hbounds := two_vertices_to_each_end_of_missed_edge G p hp hm hz hw hzw hi hzx
  have hinj := fun j k => @path_getVert_inj _ G _ _ p hp j k
  have hLR : L ≠ R := fun e => by have := hinj (i-1) (i+1) (by omega) (by omega) e; omega
  have hLx : L ≠ x := fun e => by have := hinj (i-1) i (by omega) hi e; omega
  have hRx : R ≠ x := fun e => by have := hinj (i+1) i (by omega) hi e; omega
  have hpz : ∀ j, p.getVert j ≠ z := fun j e => hz (e ▸ p.getVert_mem_support j)
  have hpw : ∀ j, p.getVert j ≠ w := fun j e => hw (e ▸ p.getVert_mem_support j)
  have hpair : G.neighborFinset z = {x,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr (by assumption)
    · rw [G.card_neighborFinset_eq_degree,hd]
      simp [hpw i, x]
  have hzc : ∀ y, G.Adj z y → y = x ∨ y = w := by
    intro y hy
    have := (G.mem_neighborFinset z y).mpr hy
    simpa [hpair] using this
  have hstep : i-1+1 = i := by omega
  have hxL : G.Adj x L := by
    have H := (p.adj_getVert_succ (by omega : i-1 < p.length)).symm
    simpa only [hstep] using H
  have hxR : G.Adj x R := p.adj_getVert_succ (by omega)
  let E (v : α) := Finset.univ.filter (fun y => Even (G.dist v y))
  have hEc : ∀ v, (E v).card ≤ 3 := by intro v; simpa [E,distEven,hs] using hσ v
  have hev : ∀ y ∈ p.support, y ≠ x → (G.Adj x y ∨ G.Adj w y) → y ∈ E z := by
    intro y hy hyx hstep'
    have hyz : y ≠ z := fun e => hz (e ▸ hy)
    have hn : ¬ G.Adj z y := fun edge => (hzc y edge).elim hyx (fun e => hw (e ▸ hy))
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases hstep' with e | e
    · exact even_of_two_step_nonedge G hzx e hyz.symm hn
    · exact even_of_two_step_nonedge G hzw e hyz.symm hn
  have hE : E z = {z,L,R} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · simp [E]
      · exact hev L (p.getVert_mem_support _) hLx (Or.inl hxL)
      · exact hev R (p.getVert_mem_support _) hRx (Or.inl hxR)
    · have hnzL := (hpz (i-1)).symm
      have hnzR := (hpz (i+1)).symm
      simpa [hLR,show z ≠ L from hnzL,show z ≠ R from hnzR] using hEc z
  have hflank : ∀ y ∈ p.support, y ≠ x → (G.Adj x y ∨ G.Adj w y) → y = L ∨ y = R := by
    intro y hy hyx hadj
    have hh := hev y hy hyx hadj
    rw [hE] at hh
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    exact hh.resolve_left (fun e => hz (e ▸ hy))
  have hwc : ∀ y, G.Adj w y → y = x ∨ y = z := by
    intro y hwy
    by_contra! hn
    have hy := hall y hn.2 hwy.ne.symm
    rcases hflank y hy hn.1 (Or.inr hwy) with rfl | rfl
    · exact no_exterior_edge_bridge G p hp hm hw hz hzw.symm
        (by omega : i-1 < p.length) ⟨hwy, by simpa [hstep] using hzx⟩
    · exact no_exterior_edge_bridge G p hp hm hz hw hzw
        (by omega : i < p.length) ⟨hzx,hwy⟩
  have hcover : p.support.toFinset ⊆ insert L (insert R (E x)) := by
    intro y hy
    have hmem := List.mem_toFinset.mp hy
    by_cases hl : y = L
    · simp [hl]
    by_cases hr : y = R
    · simp [hr]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    by_cases hxx : y = x
    · simp [hxx]
    have hyz : y ≠ z := fun e => hz (e ▸ hmem)
    have hyw : y ≠ w := fun e => hw (e ▸ hmem)
    have hnot : ¬ Even (G.dist z y) := by
      intro ev
      have H : y ∈ E z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ev⟩
      simp [hE,hyz,hl,hr] at H
    have heq : G.dist z y = 1 + G.dist x y := dist_succ_of_attached_pair G h hzx hxx hyz hyw hzc hwc
    rw [heq,Nat.even_iff] at hnot
    rw [Nat.even_iff]; omega
  have hcard := Finset.card_le_card hcover
  rw [List.toFinset_card_of_nodup hp.support_nodup,p.length_support] at hcard
  have hc₁ := Finset.card_insert_le L (insert R (E x))
  have hc₂ := Finset.card_insert_le R (E x)
  have hc₃ := hEc x
  have hlen : p.length = 4 := by omega
  have hi₂ : i = 2 := by omega
  subst i
  have h₀ : p.getVert 0 = a := p.getVert_zero
  have h₄ : p.getVert 4 = b := hlen ▸ p.getVert_length
  have hab : a ≠ b := by
    intro e
    have := hinj 0 4 (by omega) (by omega) (h₀.trans (e.trans h₄.symm))
    omega
  have habn := (longest_path_degree_sum_le G h hp hm
    (fun H => hz (H.mem_support z))).2
  have hax : ¬ G.Adj a x := by
    intro hadj
    rcases hflank a p.start_mem_support hadj.ne (Or.inl hadj.symm) with e | e
    · have := hinj 0 1 (by omega) (by omega) (h₀.trans e); omega
    · have := hinj 0 3 (by omega) (by omega) (h₀.trans e); omega
  have hbx : ¬ G.Adj b x := by
    intro hadj
    rcases hflank b p.end_mem_support hadj.ne (Or.inl hadj.symm) with e | e
    · have := hinj 4 1 (by omega) (by omega) (h₄.trans e); omega
    · have := hinj 4 3 (by omega) (by omega) (h₄.trans e); omega
  have haR : ¬ G.Adj a R := by
    intro ha
    obtain ⟨q,hq,he,hS⟩ := path_rotate_left G hp (by omega : 2 < p.length) ha
    exact hz ((hS z).mp (adj_mem_support_of_longest_left G hq
      (fun c d r hr => he.symm ▸ hm c d r hr) hzx.symm))
  have hbL : ¬ G.Adj b L := by
    intro hb
    obtain ⟨q,hq,he,hS⟩ := path_rotate_right G hp (by omega : 1 < p.length) hb
    exact hz ((hS z).mp (adj_mem_support_of_longest_right G hq
      (fun c d r hr => he.symm ▸ hm c d r hr) hzx.symm))
  have hda : G.neighborFinset a ⊆ {L} := by
    intro y hy
    have hadj := (G.mem_neighborFinset a y).mp hy
    obtain ⟨j,rfl,hj⟩ := Walk.mem_support_iff_exists_getVert.mp
      (adj_mem_support_of_longest_left G hp hm hadj)
    rw [hlen] at hj
    interval_cases j
    · rw [h₀] at hadj; exact (hadj.ne rfl).elim
    · exact Finset.mem_singleton_self _
    · exact (hax hadj).elim
    · exact (haR hadj).elim
    · exact (habn (h₄ ▸ hadj)).elim
  have hdb : G.neighborFinset b ⊆ {R} := by
    intro y hy
    have hadj := (G.mem_neighborFinset b y).mp hy
    obtain ⟨j,rfl,hj⟩ := Walk.mem_support_iff_exists_getVert.mp
      (adj_mem_support_of_longest_right G hp hm hadj)
    rw [hlen] at hj
    interval_cases j
    · exact (habn (h₀ ▸ hadj.symm)).elim
    · exact (hbL hadj).elim
    · exact (hbx hadj).elim
    · exact Finset.mem_singleton_self _
    · rw [h₄] at hadj; exact (hadj.ne rfl).elim
  have h₁ := Finset.card_le_card hda
  have h₂ := Finset.card_le_card hdb
  rw [G.card_neighborFinset_eq_degree, Finset.card_singleton] at h₁ h₂
  have := secondSmallestDegree_le_max_degree G hab
  omega

end WrittenOnTheWallII.GraphConjecture189
