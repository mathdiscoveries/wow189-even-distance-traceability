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

@[expose] public section

namespace Wow189Traceability.Core.M043

/-! A minimum exterior component across paths of the same maximum length. -/

namespace ExteriorCore

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M011.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M025.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M039.WrittenOnTheWallII.GraphConjecture189

/-- Under the even-distance bound with second degree at least two,
every component containing an edge outside a longest path contains a triangle in a
vertex set where each vertex has at most half the second degree in neighbors outside
that set. -/
theorem exists_spaced_exterior_component
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hs : 2 ≤ G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (C : Finset α) {z w : α} (hz : z ∈ C) (hw : w ∈ C) (hzw : G.Adj z w)
    (out : ∀ x ∈ C, x ∉ p.support)
    (cl : ∀ x ∈ C, ∀ y, G.Adj x y → y ∉ p.support → y ∈ C) :
    ∃ (c d : α) (q : G.Walk c d), q.IsPath ∧ q.length = p.length ∧ ∃ D ⊆ C,
      (∀ r ∈ D, r ∉ q.support) ∧
      (∃ u ∈ D, ∃ v ∈ D, ∃ w ∈ D, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w) ∧
      ∀ r ∈ D, (∀ i, i+2 ≤ q.length → G.Adj r (q.getVert i) →
        ¬ G.Adj r (q.getVert (i+2))) ∧ 2 * ((G.neighborFinset r).filter (· ∉ D)).card ≤ G.secondSmallestDegree := by
  classical
  let region {c d : α} (q : G.Walk c d) (k : α) (D : Finset α) :=
    ∀ v, v ∈ D ↔ ∃ (hk : k ∉ q.support) (hv : v ∉ q.support),
      (G.induce {x : α | x ∉ q.support}).Reachable ⟨k,hk⟩ ⟨v,hv⟩
  let P (n : ℕ) := ∃ (c d : α) (q : G.Walk c d), q.IsPath ∧ q.length = p.length ∧
    ∃ D : Finset α, D ⊆ C ∧ D.card = n ∧ ∃ k ∈ D, ∃ t ∈ D, G.Adj k t ∧ region q k D
  let initial := univ.filter fun v => ∃ hv : v ∉ p.support,
    (G.induce {x : α | x ∉ p.support}).Reachable ⟨z,out _ hz⟩ ⟨v,hv⟩
  have memI (v) : v ∈ initial ↔ ∃ hv : v ∉ p.support,
      (G.induce {x : α | x ∉ p.support}).Reachable ⟨z,out _ hz⟩ ⟨v,hv⟩ := by simp [initial]
  have existsP : ∃ n, P n := by
    have incl : initial ⊆ C := by
      intro v hv
      obtain ⟨hv,⟨walk⟩⟩ := (memI v).mp hv
      have stay {x y : {u : α // u ∉ p.support}} (q : (G.induce {u : α | u ∉ p.support}).Walk x y) :
          x.val ∈ C → y.val ∈ C := by
        induction q with
        | nil => exact id
        | @cons a b c e _ ih => exact fun ha => ih (cl _ ha _ e b.property)
      exact stay walk hz
    have edge : (G.induce {v : α | v ∉ p.support}).Adj ⟨z,out _ hz⟩ ⟨w,out _ hw⟩ := hzw
    exact ⟨_,a,b,p,hp,rfl,initial,incl,rfl,z,(memI _).mpr ⟨_,.rfl⟩,w,
      (memI _).mpr ⟨_,edge.reachable⟩,hzw,fun v =>
        ⟨fun hv => ⟨out _ hz,(memI _).mp hv⟩,fun ⟨_,hv⟩ => (memI _).mpr hv⟩⟩
  obtain ⟨c,d,q,hq,len,D,sub,size,k,hk,t,ht,ekt,mem⟩ := Nat.find_spec existsP
  have longest : ∀ (x y : α) (s : G.Walk x y), s.IsPath → s.length ≤ q.length :=
    fun x y s path => len ▸ hm x y s path
  have outside (v) (hv : v ∈ D) : v ∉ q.support := by
    obtain ⟨_,hvo,_⟩ := (mem v).mp hv
    exact hvo
  let H := G.induce {v : α | v ∉ q.support}
  have root (v) (hv : v ∈ D) : H.Reachable ⟨k,outside _ hk⟩ ⟨v,outside _ hv⟩ := by
    obtain ⟨_,_,reach⟩ := (mem v).mp hv
    exact reach
  have closed (v) (hv : v ∈ D) (y) (e : G.Adj v y) (hy : y ∉ q.support) : y ∈ D := by
    have adj : H.Adj ⟨v,outside _ hv⟩ ⟨y,hy⟩ := e
    exact (mem y).mpr ⟨_,hy,(root v hv).trans adj.reachable⟩
  have size3 : 3 ≤ D.card := by
    by_contra! small
    have pair : ({k,t} : Finset α) ⊆ D := by
      intro j hj
      obtain rfl | hj := mem_insert.mp hj
      · exact hk
      · exact mem_singleton.mp hj ▸ ht
    have eq : D = {k,t} := (eq_of_subset_of_card_le pair (by simp [ekt.ne]; omega)).symm
    have only (u v : α) (pairEq : D = {u,v}) (hu : u ∈ D) (y : α) (adj : G.Adj u y)
        (hy : y ∉ q.support) : y = v := by
      have hyD := closed u hu y adj hy
      rw [pairEq] at hyD
      exact (mem_insert.mp hyD).elim (fun e => (adj.ne e.symm).elim) mem_singleton.mp
    exact no_isolated_exterior_edge G h hσ q hq longest (outside _ hk) (outside _ ht) ekt
      (only k t eq hk) (only t k (by rw [eq,Finset.pair_comm]) ht)
  have conn (v) (hv : v ∈ D) : ∃ s : G.Walk k v, ∀ y ∈ s.support, y ∈ D := by
    obtain ⟨s⟩ := root v hv
    let emb := SimpleGraph.Embedding.induce (G := G) {u : α | u ∉ q.support}
    refine ⟨s.map emb.toHom,?_⟩
    intro y hy
    change y ∈ (s.map emb.toHom).support at hy
    rw [Walk.support_map] at hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    exact (mem _).mpr ⟨outside _ hk,u.property,⟨s.takeUntil u hu⟩⟩
  obtain ⟨u,hu,_,_,v,hv,w,hw,uv,vw,uw⟩ :=
    exists_triangle_at_high_exterior_attachment G h hσ hs q hq longest D size3
      hk ht ekt outside closed conn
  refine ⟨c,d,q,hq,len,D,sub,outside,⟨u,hu,v,hv,w,hw,uv,vw,uw⟩,?_⟩
  intro r hr
  have survive : ∃ x ∈ D, x ≠ r ∧ ∃ y ∈ D, y ≠ r ∧ G.Adj x y := by
    by_cases ur : u = r
    · subst r
      exact ⟨v,hv,uv.ne.symm,w,hw,uw.ne.symm,vw⟩
    by_cases vr : v = r
    · subst r
      exact ⟨u,hu,ur,w,hw,vw.ne.symm,uw⟩
    exact ⟨u,hu,ur,v,hv,vr,uv⟩
  obtain ⟨x,hx,xr,y,hy,yr,exy⟩ := survive
  have separated {i : ℕ} (hi : i+2 ≤ q.length) (hl : G.Adj r (q.getVert i))
      (hh : G.Adj r (q.getVert (i+2))) : False := by
    obtain ⟨a',b',s,path,eq,S,inc,lt,xS,yS,reg⟩ :=
      _root_.Wow189Traceability.Core.M042.ExteriorGapMidpoint.smaller_component_of_two_step_contact G q hq longest D hr
        outside closed (fun j hj => (root _ hr).symm.trans (root _ hj)) hx xr hy yr exy hi hl.symm hh
    have smaller : P S.card := ⟨a',b',s,path,eq.trans len,S,
      fun z hz => sub ((Finset.mem_erase.mp (inc hz)).2),rfl,x,xS,y,yS,exy,reg⟩
    exact (Nat.find_min existsP (lt.trans_le size.le)) smaller
  refine ⟨fun _ => separated,?_⟩
  have flanks := twice_contacts_add_one_le_distEven G h q hq longest (outside _ hr) separated
  have cover : (G.neighborFinset r).filter (· ∉ D) ⊆ (G.neighborFinset r).filter (· ∈ q.support) := by
    intro j hj
    obtain ⟨edge,hjD⟩ := mem_filter.mp hj
    apply mem_filter.mpr
    refine ⟨edge,?_⟩
    by_contra miss
    exact hjD (closed _ hr _ ((G.mem_neighborFinset _ _).mp edge) miss)
  have := card_le_card cover
  have := hσ r
  omega

end ExteriorCore
