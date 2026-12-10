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

@[expose] public section

namespace Wow189Traceability.Core.M037

/-! Attachment rigidity for exterior vertices with many even-distance witnesses. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M014.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Two adjacent high-degree vertices outside a longest path must have the same
attachment whenever each has at least as many exterior even-distance vertices
as exterior neighbors. -/
theorem equal_contacts_of_exterior_even_ge_neighbors
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    {z w s t : α} (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    (high : ∀ v ∈ ({z,w} : Finset α), G.secondSmallestDegree ≤ G.degree v)
    (many : ∀ v ∈ ({z,w} : Finset α),
      ((G.neighborFinset v).filter (· ∉ p.support)).card ≤
        (univ.filter fun u => u ∉ p.support ∧ Even (G.dist v u)).card)
    (hs : s ∈ p.support) (ht : t ∈ p.support) (hzs : G.Adj z s) (hwt : G.Adj w t) :
    s = t := by
  classical
  obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hs
  obtain ⟨j,rfl,hj⟩ := Walk.mem_support_iff_exists_getVert.mp ht
  have impossible {u v : α} (hu : u ∉ p.support) (hv : v ∉ p.support)
      (huv : G.Adj u v) (hmem : u ∈ ({z,w} : Finset α)) {k l : ℕ} (hlt : k < l)
      (hl : l ≤ p.length) (huk : G.Adj u (p.getVert k)) (hvl : G.Adj v (p.getVert l)) :
      False := by
    have hb := contacts_and_exterior_even_le_of_ordered_edge G h p hp hm hu hv huv hlt hl huk hvl
    have splitN := card_filter_add_card_filter_not (s := G.neighborFinset u)
      (p := fun v => v ∈ p.support)
    rw [G.card_neighborFinset_eq_degree] at splitN
    have := many u hmem
    have := high u hmem
    have := hσ u
    omega
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact (impossible hz hw hzw (by simp) hij hj hzs hwt).elim
  · rfl
  · exact (impossible hw hz hzw.symm (by simp) hji hi hwt hzs).elim

end WrittenOnTheWallII.GraphConjecture189
