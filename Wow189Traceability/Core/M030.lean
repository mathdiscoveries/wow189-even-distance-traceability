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

@[expose] public section

namespace Wow189Traceability.Core.M030

/-! A path-separated part of a missed component constrains its endpoints. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M002.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- A missed vertex separating an adjacent missed vertex from the path
bounds the number of vertices on the path by twice the second degree. -/
theorem length_lt_twice_second_of_missed_cut (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z u : α} (p : G.Walk a b) (hp : p.IsPath)
    (hz : z ∉ p.support) (hu : u ∉ p.support) (hzu : G.Adj z u)
    (hcut : ∀ t (ht : t ∈ p.support), ¬ (G.induce {v : α | v ≠ z}).Reachable
      ⟨u,hzu.ne.symm⟩ ⟨t,fun e => hz (e ▸ ht)⟩) :
    p.length < 2 * G.secondSmallestDegree := by
  classical
  let E := fun v : α => Finset.univ.filter (fun t : α => Even (G.dist v t))
  have sub : p.support.toFinset ⊆ ((E z).erase z) ∪ ((E u).erase u) := by
    intro t ht
    have htp := List.mem_toFinset.mp ht
    have htz : t ≠ z := fun e => hz (e ▸ htp)
    have htu : t ≠ u := fun e => hu (e ▸ htp)
    by_cases hpar : Even (G.dist z t)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨htz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpar⟩⟩)
    · apply Finset.mem_union_right
      refine Finset.mem_erase.mpr ⟨htu,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      rw [dist_eq_one_add_dist_across_cut G h z hzu.ne.symm htz hzu (hcut t htp),Nat.add_comm,Nat.even_add_one]
      exact hpar
  have hc := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have self (v : α) : v ∈ E v := by simp [E]
  rw [Finset.card_erase_of_mem (self z),Finset.card_erase_of_mem (self u),
    List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support] at hc
  have he (v : α) : (E v).card = G.distEven v := rfl
  rw [he,he] at hc
  have := hσ z
  have := hσ u
  omega

/-- If an exterior leaf is below the second degree, the rest of the component
cannot be joined to the path only by that leaf and its unique exterior neighbor. -/
theorem no_boundary_confined_to_leaf_edge (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b r w u : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (C : Finset α) (hr : r ∈ C) (hw : w ∈ C) (hu : u ∈ C) (hru : G.Adj r u)
    (huw : u ≠ w) (hlow : G.degree w < G.secondSmallestDegree)
    (hout : ∀ x ∈ C, x ∉ p.support)
    (hcl : ∀ x ∈ C, ∀ y, G.Adj x y → y ∉ p.support → y ∈ C)
    (hleaf : ∀ y ∈ C, G.Adj w y → y = r)
    (hboundary : ∀ x ∈ C, ∀ t ∈ p.support, G.Adj x t → x = r ∨ x = w) : False := by
  classical
  have hcut : ∀ t (ht : t ∈ p.support), ¬ (G.induce {v : α | v ≠ r}).Reachable
      ⟨u,hru.ne.symm⟩ ⟨t,fun e => hout _ hr (e ▸ ht)⟩ := by
    intro t ht reach
    obtain ⟨q⟩ := reach
    have stay : ∀ {v y : {k : α // k ≠ r}}, (G.induce {k : α | k ≠ r}).Walk v y →
        v.val ∈ C → v.val ≠ w → y.val ∈ C := by
      intro v y walk hv hvw
      induction walk with
      | nil => exact hv
      | @cons v x y hvx _ ih =>
        have hadj : G.Adj v.val x.val := hvx
        have hxo : x.val ∉ p.support := fun hxp =>
          ((hboundary _ hv _ hxp hadj).elim v.property hvw)
        have hxw : x.val ≠ w := fun e => v.property (hleaf _ hv (e ▸ hadj.symm))
        exact ih (hcl _ hv _ hadj hxo) hxw
    exact hout _ (stay q hu huw) ht
  have hlen := length_lt_twice_second_of_missed_cut G h hσ p hp
    (hout _ hr) (hout _ hu) hru hcut
  have high {v : α} (hv : v ∈ p.support) : G.secondSmallestDegree ≤ G.degree v := by
    have e : v ≠ w := fun e => hout _ hw (e ▸ hv)
    have := secondSmallestDegree_le_max_degree G e
    omega
  have ha := high p.start_mem_support
  have hb := high p.end_mem_support
  have hs := (longest_path_degree_sum_le G h hp hm (fun hh => hout _ hr (hh.mem_support r))).1
  omega
end WrittenOnTheWallII.GraphConjecture189
