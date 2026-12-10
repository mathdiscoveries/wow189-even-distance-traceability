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

@[expose] public section

namespace Wow189Traceability.Core.M054

/-! Contact rigidity when a missed component attains the even-degree order bound. -/

namespace CriticalExterior

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M042.ExteriorGapMidpoint
open _root_.Wow189Traceability.Core.M043.ExteriorCore
open _root_.Wow189Traceability.Core.M052.ExteriorDepth
open _root_.Wow189Traceability.Core.M053.ExteriorContactBudget

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

private theorem core_size (G : SimpleGraph α) [DecidableRel G.Adj] (D : Finset α)
    (cap : ∀ v ∈ D, 2 * ((G.neighborFinset v).filter (· ∉ D)).card ≤ G.secondSmallestDegree)
    {x y : α} (hx : x ∈ D) (hy : y ∈ D) (edge : G.Adj x y) :
    G.secondSmallestDegree + 2 ≤ 2*D.card := by
  obtain ⟨_,q,path,stay,len⟩ := core_root_depth G D cap hx ⟨y,hy,edge⟩
  have sub : q.support.toFinset ⊆ D := fun v hv => stay v (List.mem_toFinset.mp hv)
  have count := card_le_card sub
  rw [List.toFinset_card_of_nodup path.support_nodup,Walk.length_support] at count
  omega

theorem missed_component_order (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (bound : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hs : 2 ≤ G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (C : Finset α) {z w : α} (hz : z ∈ C) (hw : w ∈ C) (edge : G.Adj z w)
    (out : ∀ v ∈ C, v ∉ p.support)
    (closed : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C) :
    G.secondSmallestDegree + 2 ≤ 2*C.card := by
  obtain ⟨_,_,_,_,_,D,sub,_,⟨x,hx,y,hy,_,_,xy,_,_⟩,cap⟩ :=
    exists_spaced_exterior_component G h bound hs p hp hm C hz hw edge out closed
  have := core_size G D (fun v hv => (cap v hv).2) hx hy xy
  have := card_le_card sub
  omega

/-- At the critical order, every high vertex sees every path contact of the component.
All high vertices thus have identical external neighborhoods in the original graph. -/
theorem critical_component_inherits_boundary (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (bound : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hs : 2 ≤ G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (C : Finset α) {z w : α} (hz : z ∈ C) (hw : w ∈ C) (edge : G.Adj z w)
    (out : ∀ v ∈ C, v ∉ p.support)
    (closed : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C)
    (size : 2*C.card ≤ G.secondSmallestDegree + 2) (three : 3 ≤ C.card)
    (interior : ∀ v ∈ C, ∀ i ≤ p.length, G.Adj v (p.getVert i) → 1 ≤ i ∧ i < p.length)
    (succ : ∀ r ∈ C, ∀ y ∈ C, ∀ {i}, i+1 ≤ p.length → G.Adj r (p.getVert i) →
      ¬ G.Adj y (p.getVert (i+1)))
    (pred : ∀ r ∈ C, ∀ y ∈ C, ∀ {i}, 1 ≤ i → i ≤ p.length → G.Adj r (p.getVert i) →
      ¬ G.Adj y (p.getVert (i-1))) :
    ∀ r ∈ C, G.secondSmallestDegree ≤ G.degree r → ∀ y ∈ C, ∀ t ∈ p.support,
      G.Adj y t → G.Adj r t := by
  classical
  obtain ⟨_,_,_,_,_,D,sub,_,⟨x,hx,y,hy,_,_,xy,_,_⟩,cap⟩ :=
    exists_spaced_exterior_component G h bound hs p hp hm C hz hw edge out closed
  have lower := core_size G D (fun v hv => (cap v hv).2) hx hy xy
  have eq : D = C := eq_of_subset_of_card_le sub (by omega)
  subst D
  have sat {r : α} (hr : r ∈ C) (deg : G.secondSmallestDegree ≤ G.degree r) :
      (G.neighborFinset r).filter (· ∈ C) = C.erase r ∧
      G.secondSmallestDegree ≤ 2*((G.neighborFinset r).filter (· ∈ p.support)).card := by
    let A := (G.neighborFinset r).filter (· ∈ C)
    have inc : A ⊆ C.erase r := by
      intro v hv
      obtain ⟨adj,inC⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp adj).ne.symm,inC⟩
    have part := card_filter_add_card_filter_not (s := G.neighborFinset r) (fun v => v ∈ C)
    change A.card + _ = _ at part
    rw [G.card_neighborFinset_eq_degree] at part
    have outside_eq : (G.neighborFinset r).filter (· ∉ C) =
        (G.neighborFinset r).filter (· ∈ p.support) := by
      ext v
      simp only [mem_filter,G.mem_neighborFinset]
      exact and_congr_right fun adj => ⟨fun nc => by_contra fun np => nc (closed r hr v adj np),
        fun mem vc => out v vc mem⟩
    have upper := card_le_card inc
    rw [card_erase_of_mem hr] at upper
    have c := (cap r hr).2
    refine ⟨eq_of_subset_of_card_le inc ?_,?_⟩
    · rw [card_erase_of_mem hr]
      change C.card-1 ≤ A.card
      omega
    · rw [← outside_eq]
      omega
  have adj_high {r v : α} (hr : r ∈ C) (hv : v ∈ C) (ne : v ≠ r)
      (deg : G.secondSmallestDegree ≤ G.degree r) : G.Adj r v := by
    have mem : v ∈ (G.neighborFinset r).filter (· ∈ C) := (sat hr deg).1.symm ▸ mem_erase.mpr ⟨ne,hv⟩
    exact (G.mem_neighborFinset _ _).mp (mem_filter.mp mem).1
  have clique {v u : α} (hv : v ∈ C) (hu : u ∈ C) (ne : v ≠ u) : G.Adj v u := by
    have either := secondSmallestDegree_le_max_degree G ne
    rcases le_max_iff.mp either with hvd | hud
    · exact adj_high hv hu ne.symm hvd
    · exact (adj_high hu hv ne hud).symm
  intro r hr deg y hy t ht yt
  by_cases eq : r = y
  · exact eq ▸ yt
  apply inherits_contacts_at_saturation G p hp C hr (out r hr) (interior r hr) _ (succ r hr)
    (pred r hr) (by have := (sat hr deg).2; have := bound r; omega) hy (clique hr hy eq) ht yt
  intro i hi left right
  obtain ⟨c,d,q,path,len,mem⟩ := swap_midpoint_support G p hp (out r hr) hi left.symm right
  have small : 1 < (C.erase r).card := by rw [card_erase_of_mem hr]; omega
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp small
  have qout (u) (hu : u ∈ C.erase r) : u ∉ q.support := by
    intro inside
    rcases (mem u).mp inside with e | ⟨onp,_⟩
    · exact (mem_erase.mp hu).1 e
    · exact out u (mem_erase.mp hu).2 onp
  have qcl (u) (hu : u ∈ C.erase r) (v) (uv : G.Adj u v) (off : v ∉ q.support) : v ∈ C.erase r := by
    have ne : v ≠ r := fun e => off ((mem v).mpr (Or.inl e))
    refine mem_erase.mpr ⟨ne,closed u (mem_erase.mp hu).2 v uv ?_⟩
    intro onp
    by_cases e : v = p.getVert (i+1)
    · exact succ r hr u (mem_erase.mp hu).2 (by omega) left (e ▸ uv)
    · exact off ((mem v).mpr (Or.inr ⟨onp,e⟩))
  have smaller := missed_component_order G h bound hs q path
    (fun u v walk path => len ▸ hm u v walk path) (C.erase r) hu hv
    (clique (mem_erase.mp hu).2 (mem_erase.mp hv).2 ne) qout qcl
  rw [card_erase_of_mem hr] at smaller
  omega

end CriticalExterior
