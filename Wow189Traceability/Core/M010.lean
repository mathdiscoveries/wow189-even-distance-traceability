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

@[expose] public section

namespace Wow189Traceability.Core.M010

/-! An adjacent pair omitted by a longest path. -/
namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- An exterior edge cannot bridge one path edge. -/
theorem no_exterior_edge_bridge (G : SimpleGraph α) {a b z w : α} (p : G.Walk a b)
    (hp : p.IsPath) (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w) {i : ℕ} (hi : i < p.length) :
    ¬ (G.Adj z (p.getVert i) ∧ G.Adj w (p.getVert (i+1))) := by
  rintro ⟨hx,hy⟩
  let l := p.support.take i
  let r := p.support.drop (i+2)
  let x := p.getVert i
  let y := p.getVert (i+1)
  have h₁ : i < p.support.length := by rw [p.length_support]; omega
  have h₂ : i+1 < p.support.length := by rw [p.length_support]; omega
  have he : l ++ x :: y :: r = p.support := by
    simp only [l,r,x,y, Walk.getVert_eq_support_getElem p (le_of_lt hi),
      Walk.getVert_eq_support_getElem p (Nat.succ_le_of_lt hi)]
    rw [List.getElem_cons_drop h₂, List.getElem_cons_drop h₁, List.take_append_drop]
  have hc := p.isChain_adj_support
  have hn := hp.support_nodup
  rw [← he] at hc hn hz hw
  let t := l ++ x :: z :: w :: y :: r
  have ht : t.IsChain G.Adj := by
    simp only [List.isChain_append_cons_cons] at hc
    exact List.isChain_append_cons_cons.mpr ⟨hc.1,hx.symm,List.isChain_cons_cons.mpr ⟨hzw,List.isChain_cons_cons.mpr ⟨hy,hc.2.2⟩⟩⟩
  have htne : t ≠ [] := by simp [t]
  let q := Walk.ofSupport t htne ht
  have hpath : q.IsPath := by
    rw [Walk.isPath_def,Walk.support_ofSupport]
    simp only [t,List.nodup_append,List.nodup_cons,List.mem_cons,List.mem_append] at hn hz hw ⊢
    have := hzw.ne
    grind
  have hlen := congrArg List.length he
  have hmax := hm _ _ q hpath
  simp only [Walk.length_ofSupport,q,t,List.length_append,List.length_cons,Walk.length_support] at hlen hmax
  omega

/-- Whenever a longest path misses precisely an adjacent pair, the contacts of either
omitted endpoint cannot flank a common path vertex under the parity bound. -/
theorem no_two_step_contacts_of_two_omissions
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    (hall : ∀ v, v ≠ z → v ≠ w → v ∈ p.support)
    {i : ℕ} (hi : i+2 ≤ p.length)
    (hx : G.Adj z (p.getVert i)) (hy : G.Adj z (p.getVert (i+2))) : False := by
  classical
  let l := p.support.take i
  let r := p.support.drop (i+3)
  let x := p.getVert i
  let v := p.getVert (i+1)
  let y := p.getVert (i+2)
  have h₁ : i < p.support.length := by rw [p.length_support]; omega
  have h₂ : i+1 < p.support.length := by rw [p.length_support]; omega
  have h₃ : i+2 < p.support.length := by rw [p.length_support]; omega
  have he : l ++ x :: v :: y :: r = p.support := by
    simp only [l,r,x,v,y, Walk.getVert_eq_support_getElem p (by omega : i ≤ p.length),
      Walk.getVert_eq_support_getElem p (by omega : i+1 ≤ p.length),
      Walk.getVert_eq_support_getElem p hi]
    rw [List.getElem_cons_drop h₃,List.getElem_cons_drop h₂,List.getElem_cons_drop h₁,
      List.take_append_drop]
  have hvw : ¬ G.Adj w v := fun H => no_exterior_edge_bridge G p hp hm hz hw hzw
    (by omega : i < p.length) ⟨hx,H⟩
  have hc := p.isChain_adj_support
  have hn := hp.support_nodup
  rw [← he] at hc hn hz hw hall
  let t := l ++ x :: z :: y :: r
  have ht : t.IsChain G.Adj := by
    simp only [List.isChain_append_cons_cons,List.isChain_cons_cons] at hc
    exact List.isChain_append_cons_cons.mpr
      ⟨hc.1,hx.symm,List.isChain_cons_cons.mpr ⟨hy,hc.2.2.2⟩⟩
  have htne : t ≠ [] := by simp [t]
  let q := Walk.ofSupport t htne ht
  have hn' : t.Nodup := by
    simp only [t,List.nodup_append,List.nodup_cons,List.mem_cons,List.mem_append] at hn hz ⊢
    grind
  have hq : q.IsPath := by rw [Walk.isPath_def,Walk.support_ofSupport]; exact hn'
  have hlen := congrArg List.length he
  have heq : q.length = p.length := by
    simp only [q,Walk.length_ofSupport,t,List.length_append,List.length_cons,
      Walk.length_support] at hlen ⊢
    omega
  have hout : ∀ u, u ∉ q.support ↔ u = v ∨ u = w := by
    intro u
    rw [Walk.support_ofSupport]
    have hzw' := hzw.ne
    simp only [t,List.nodup_append,List.nodup_cons,List.mem_cons,List.mem_append] at hn hz hw hall ⊢
    grind
  have hm' : ∀ (u t : α) (r : G.Walk u t), r.IsPath → r.length ≤ q.length :=
    fun u t r hr => heq.symm ▸ hm u t r hr
  have hlow : ∀ u, (u = v ∨ u = w) → G.degree u < secondSmallestDegree G := by
    intro u hu
    have hiso : ∀ k, G.Adj u k → k ∈ q.support := by
      intro k hadj
      by_contra hk
      have hk' := (hout k).mp hk
      have := hadj.ne
      rcases hu with rfl | rfl <;> rcases hk' with rfl | rfl <;> grind [SimpleGraph.adj_comm]
    have hb := distEven_ge_degree_add_two_of_isolated_outside_longest_path G h q hq hm' u
      ((hout u).mpr hu) hiso
    have := hσ u
    omega
  have hv := hlow v (Or.inl rfl)
  have hw' := hlow w (Or.inr rfl)
  have hne : v ≠ w := by intro eq; apply hw; simp [← eq]
  have := secondSmallestDegree_le_max_degree G hne
  omega

end WrittenOnTheWallII.GraphConjecture189
