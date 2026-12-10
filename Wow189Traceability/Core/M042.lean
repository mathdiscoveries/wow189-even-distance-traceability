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

@[expose] public section

namespace Wow189Traceability.Core.M042

/-! Two-step contacts and strictly smaller exterior components of longest paths. -/

open SimpleGraph
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M020.WrittenOnTheWallII.GraphConjecture189

namespace ExteriorGapMidpoint

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- Exchange the midpoint while retaining an exact description of the support. -/
theorem swap_midpoint_support
    (G : SimpleGraph α) {a b r : α} (p : G.Walk a b) (hp : p.IsPath)
    (hr : r ∉ p.support) {i : ℕ} (hi : i+2 ≤ p.length)
    (hl : G.Adj (p.getVert i) r) (hh : G.Adj r (p.getVert (i+2))) :
    ∃ (c d : α) (q : G.Walk c d), q.IsPath ∧ q.length = p.length ∧
      ∀ z, z ∈ q.support ↔ z = r ∨ z ∈ p.support ∧ z ≠ p.getVert (i+1) := by
  classical
  let v := p.getVert (i+1)
  let l := p.support.take i
  let t := p.support.drop (i+3)
  let x := p.getVert i
  let y := p.getVert (i+2)
  have h₁ : i < p.support.length := by rw [p.length_support]; omega
  have h₂ : i+1 < p.support.length := by rw [p.length_support]; omega
  have h₃ : i+2 < p.support.length := by rw [p.length_support]; omega
  have split : l ++ x :: v :: y :: t = p.support := by
    simp only [l,t,x,v,y,Walk.getVert_eq_support_getElem p (by omega : i ≤ p.length),
      Walk.getVert_eq_support_getElem p (by omega : i+1 ≤ p.length),
      Walk.getVert_eq_support_getElem p hi]
    rw [List.getElem_cons_drop h₃,List.getElem_cons_drop h₂,List.getElem_cons_drop h₁,
      List.take_append_drop]
  have chain := p.isChain_adj_support
  have nodup := hp.support_nodup
  rw [← split] at chain nodup hr
  let s := l ++ x :: r :: y :: t
  have sc : s.IsChain G.Adj := by
    simp only [List.isChain_append_cons_cons,List.isChain_cons_cons] at chain
    exact List.isChain_append_cons_cons.mpr
      ⟨chain.1,hl,List.isChain_cons_cons.mpr ⟨hh,chain.2.2.2⟩⟩
  let q := Walk.ofSupport s (by simp [s]) sc
  have hq : q.IsPath := by
    rw [Walk.isPath_def,Walk.support_ofSupport]
    simp only [s,List.nodup_append,List.nodup_cons,List.mem_append,List.mem_cons] at nodup hr ⊢
    grind
  have len : q.length = p.length := by
    have eq := congrArg List.length split
    simp only [q,Walk.length_ofSupport,s,List.length_append,List.length_cons,
      Walk.length_support] at eq ⊢
    omega
  refine ⟨_,_,q,hq,len,?_⟩
  intro z
  rw [Walk.support_ofSupport, ← split]
  simp only [s,List.nodup_append,List.nodup_cons,List.mem_append,List.mem_cons] at nodup hr ⊢
  grind

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- Consecutive path vertices cannot touch the same exterior component. -/
theorem distinct_components_of_consecutive_contacts
    (G : SimpleGraph α) {a b r u : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hr : r ∉ p.support) (hu : u ∉ p.support) {i : ℕ} (hi : i+1 ≤ p.length)
    (hl : G.Adj (p.getVert i) r) (edge : G.Adj (p.getVert (i+1)) u) :
    ¬ (G.induce {v : α | v ∉ p.support}).Reachable ⟨r,hr⟩ ⟨u,hu⟩ := by
  classical
  rintro ⟨walk⟩
  let path := walk.toPath
  let emb := SimpleGraph.Embedding.induce (G := G) {v : α | v ∉ p.support}
  let detour := path.val.map emb.toHom
  have simple : detour.IsPath := path.property.map emb.injective
  have outside : ∀ z ∈ detour.support, z ∉ p.support := by
    intro z hz
    rw [Walk.support_map] at hz
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
    exact w.property
  have bound := exterior_path_length_le_contact_gap G p hp hm detour simple outside
    (i := i) (j := i+1) (by omega) (by omega) hl edge.symm
  omega

/-- The vertex between two contacts of the same missed vertex can be exchanged
for it. A midpoint of degree at least the second degree must therefore have a
neighbor outside the original path, disconnected there from the contact vertex. -/
theorem other_component_at_high_midpoint
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b r : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hr : r ∉ p.support) {i : ℕ} (hi : i + 2 ≤ p.length)
    (hl : G.Adj (p.getVert i) r) (hh : G.Adj r (p.getVert (i+2)))
    (high : G.secondSmallestDegree ≤ G.degree (p.getVert (i+1))) :
    ∃ u, ∃ hu : u ∉ p.support, G.Adj (p.getVert (i+1)) u ∧
      ¬ (G.induce {v : α | v ∉ p.support}).Reachable ⟨r,hr⟩ ⟨u,hu⟩ := by
  classical
  let v := p.getVert (i+1)
  obtain ⟨c,d,q,hq,len,sp⟩ := swap_midpoint_support G p hp hr hi hl hh
  have ne : v ≠ r := fun e => hr (e ▸ p.getVert_mem_support (i+1))
  have miss : v ∉ q.support := fun hv => ((sp v).mp hv).elim ne (fun hv => hv.2 rfl)
  have low := distEven_ge_degree_add_two_of_isolated_outside_longest_path G h q hq
    (fun _ _ w hw => len ▸ hm _ _ w hw) v miss
  have ex : ∃ u, G.Adj v u ∧ u ∉ q.support := by
    by_contra! no
    have := low no
    have := hσ v
    change G.secondSmallestDegree ≤ G.degree v at high
    omega
  obtain ⟨u,edge,absent⟩ := ex
  have hu : u ∉ p.support := fun hu => absent ((sp u).mpr (.inr ⟨hu,edge.ne.symm⟩))
  exact ⟨u,hu,edge,distinct_components_of_consecutive_contacts G p hp hm hr hu
    (by omega) hl edge⟩

omit [Nontrivial α] in
/-- If removing the two-step contact vertex leaves an edge of its exterior
component, exchanging the midpoint preserves maximal length and yields a
strictly smaller exterior component containing that edge. -/
theorem smaller_component_of_two_step_contact
    (G : SimpleGraph α) {a b r k t : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (C : Finset α) (hr : r ∈ C) (hout : ∀ z ∈ C, z ∉ p.support)
    (closed : ∀ z ∈ C, ∀ u, G.Adj z u → u ∉ p.support → u ∈ C)
    (conn : ∀ z (hz : z ∈ C), (G.induce {v : α | v ∉ p.support}).Reachable
      ⟨r,hout _ hr⟩ ⟨z,hout _ hz⟩)
    (hk : k ∈ C) (hkr : k ≠ r) (ht : t ∈ C) (htr : t ≠ r) (ekt : G.Adj k t)
    {i : ℕ} (hi : i+2 ≤ p.length) (hl : G.Adj (p.getVert i) r)
    (hh : G.Adj r (p.getVert (i+2))) :
    ∃ (c d : α) (q : G.Walk c d), q.IsPath ∧ q.length = p.length ∧
      ∃ D : Finset α, D ⊆ C.erase r ∧ D.card < C.card ∧ k ∈ D ∧ t ∈ D ∧
        ∀ z, z ∈ D ↔ ∃ (hkq : k ∉ q.support) (hzq : z ∉ q.support),
          (G.induce {v : α | v ∉ q.support}).Reachable ⟨k,hkq⟩ ⟨z,hzq⟩ := by
  classical
  obtain ⟨c,d,q,hq,len,sp⟩ := swap_midpoint_support G p hp (hout _ hr) hi hl hh
  let H := G.induce {v : α | v ∉ q.support}
  have off {z} (hz : z ∈ C) (ne : z ≠ r) : z ∉ q.support :=
    fun ins => ((sp z).mp ins).elim ne (fun hpz => hout _ hz hpz.1)
  have hkq := off hk hkr
  have htq := off ht htr
  let D := Finset.univ.filter fun z => ∃ hz : z ∉ q.support, H.Reachable ⟨k,hkq⟩ ⟨z,hz⟩
  have mem (z) : z ∈ D ↔ ∃ hz : z ∉ q.support, H.Reachable ⟨k,hkq⟩ ⟨z,hz⟩ := by simp [D]
  have stay {x y : {v : α // v ∉ q.support}} (walk : H.Walk x y) :
      x.val ∈ C → y.val ∈ C := by
    induction walk with
    | nil => exact id
    | @cons a b c e _ ih =>
      intro ha
      have edge : G.Adj a.val b.val := e
      apply ih
      apply closed _ ha _ edge
      intro hbp
      by_cases eq : b.val = p.getVert (i+1)
      · have adj : G.Adj (p.getVert (i+1)) a.val := eq ▸ edge.symm
        exact distinct_components_of_consecutive_contacts G p hp hm (hout _ hr)
          (hout _ ha) (by omega) hl adj (conn _ ha)
      · exact b.property ((sp _).mpr (.inr ⟨hbp,eq⟩))
  have sub : D ⊆ C.erase r := by
    intro z hz
    obtain ⟨out,⟨walk⟩⟩ := (mem z).mp hz
    exact Finset.mem_erase.mpr ⟨fun e => out ((sp _).mpr (.inl e)), stay walk hk⟩
  have count := Finset.card_le_card sub
  have strict := Finset.card_erase_lt_of_mem hr
  have edge : H.Adj ⟨k,hkq⟩ ⟨t,htq⟩ := ekt
  refine ⟨c,d,q,hq,len,D,sub,lt_of_le_of_lt count strict,(mem k).mpr ⟨hkq,.rfl⟩,
    (mem t).mpr ⟨htq,edge.reachable⟩,?_⟩
  intro z
  exact ⟨fun hz => ⟨hkq,(mem z).mp hz⟩, fun ⟨_,hz⟩ => (mem z).mpr hz⟩

end ExteriorGapMidpoint
