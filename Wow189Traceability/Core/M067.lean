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
public import Wow189Traceability.Core.M061
public import Wow189Traceability.Core.M062
public import Wow189Traceability.Core.M063
public import Wow189Traceability.Core.M064
public import Wow189Traceability.Core.M065
public import Wow189Traceability.Core.M066

@[expose] public section

namespace Wow189Traceability.Core.M067

/-! Strict order for a nontrivial closed set missed by a longest path. -/

namespace StrictExteriorOrder

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M020.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M043.ExteriorCore
open _root_.Wow189Traceability.Core.M044.ComponentFlanks
open _root_.Wow189Traceability.Core.M052.ExteriorDepth
open _root_.Wow189Traceability.Core.M054.CriticalExterior
open _root_.Wow189Traceability.Core.M058.ExteriorCliquePacking
open _root_.Wow189Traceability.Core.M066.ExteriorUniversalDetour

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- At equality the core exhausts C. Its high vertices form universal roots
with half the second-smallest degree in exits. Traversing the exterior
clique between two such roots gives the forbidden saturated detour. -/
theorem strict_component_order (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (budget : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (C : Finset α) (three : 3 ≤ C.card) {z w : α} (hz : z ∈ C) (hw : w ∈ C)
    (zw : G.Adj z w) (out : ∀ v ∈ C, v ∉ p.support)
    (closed : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C) :
    G.secondSmallestDegree + 3 ≤ 2*C.card := by
  classical
  by_contra! small
  have hs : 2 ≤ G.secondSmallestDegree := by omega
  obtain ⟨_,_,_,_,_,D,sub,_,⟨u,hu,v,hv,_,_,uv,_,_⟩,caps⟩ :=
    exists_spaced_exterior_component G h budget hs p hp hm C hz hw zw out closed
  obtain ⟨_,q,path,stay,len⟩ := core_root_depth G D (fun t ht => (caps t ht).2)
    hu ⟨v,hv,uv⟩
  have count := card_le_card (show q.support.toFinset ⊆ D from
    fun _ ht => stay _ (List.mem_toFinset.mp ht))
  rw [List.toFinset_card_of_nodup path.support_nodup,Walk.length_support] at count
  have : D = C := eq_of_subset_of_card_le sub (by omega)
  subst D
  let k := C.card-1
  have kc : k+1 = C.card := by dsimp [k]; omega
  have sig : G.secondSmallestDegree = 2*k := by omega
  have sat {x} (hx : x ∈ C) (high : G.secondSmallestDegree ≤ G.degree x) :
      (G.neighborFinset x).filter (· ∈ C) = C.erase x ∧
      ((G.neighborFinset x).filter (· ∉ C)).card = k := by
    have inc : (G.neighborFinset x).filter (· ∈ C) ⊆ C.erase x := by
      intro t ht
      obtain ⟨nbr,mem⟩ := mem_filter.mp ht
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp nbr).ne.symm,mem⟩
    have cnt := card_le_card inc
    rw [card_erase_of_mem hx] at cnt
    have parts := card_filter_add_card_filter_not (s := G.neighborFinset x) (· ∈ C)
    rw [G.card_neighborFinset_eq_degree] at parts
    have cap := (caps x hx).2
    refine ⟨eq_of_subset_of_card_le inc ?_,by omega⟩
    rw [card_erase_of_mem hx]; omega
  have highadj {x t} (hx : x ∈ C) (ht : t ∈ C) (diff : x ≠ t)
      (dg : G.secondSmallestDegree ≤ G.degree x) : G.Adj x t := by
    have mem : t ∈ (G.neighborFinset x).filter (· ∈ C) :=
      (sat hx dg).1.symm ▸ mem_erase.mpr ⟨diff.symm,ht⟩
    exact (G.mem_neighborFinset _ _).mp (mem_filter.mp mem).1
  have clique (x) (hx : x ∈ C) (t) (ht : t ∈ C) (diff : x ≠ t) : G.Adj x t := by
    rcases le_max_iff.mp (secondSmallestDegree_le_max_degree G diff) with dx | dt
    · exact highadj hx ht diff dx
    · exact (highadj ht hx diff.symm dt).symm
  have conn (x) (hx : x ∈ C) : ∃ q : G.Walk z x, ∀ t ∈ q.support, t ∈ C := by
    by_cases e : z=x
    · subst x; exact ⟨.nil, by simpa using hz⟩
    exact ⟨(clique z hz x hx e).toWalk,by simpa [Adj.toWalk] using And.intro hz hx⟩
  have gap (x y : α) (q : G.Walk x y) (hq : q.IsPath) (stay : ∀ t ∈ q.support, t ∈ C)
      {i j : ℕ} (ij : i < j) (jl : j ≤ p.length) (ei : G.Adj (p.getVert i) x)
      (ej : G.Adj y (p.getVert j)) : i+q.length+2 ≤ j :=
    exterior_path_length_le_contact_gap G p hp hm q hq (fun t ht => out t (stay t ht)) ij jl ei ej
  have interior (x) (hx : x ∈ C) (i) (le : i ≤ p.length) (e : G.Adj x (p.getVert i)) :
      1 ≤ i ∧ i < p.length := by
    have m := rooted_exterior_path_margins G p hp hm (Walk.nil : G.Walk x x)
      Walk.IsPath.nil (by simpa using out x hx) le e
    simp only [Walk.length_nil] at m
    omega
  have inherit := critical_component_inherits_boundary G h budget hs p hp hm C hz hw zw out closed
    (by omega) three interior
    (fun _ hx _ hy _ hi e => no_adj_succ_of_component_contact G p C conn
      (fun x y q hq st _ _ => gap x y q hq st) hx hy hi e)
    (fun _ hx _ hy _ hi₀ hi e => no_adj_pred_of_component_contact G p C conn
      (fun x y q hq st _ _ => gap x y q hq st) hx hy hi₀ hi e)
  obtain ⟨low,_,high,_⟩ := exists_min_vertex_and_secondSmallestDegree G
  have enough : 1 < (C.erase low).card := by
    by_cases hl : low ∈ C
    · rw [card_erase_of_mem hl]; omega
    · rw [erase_eq_of_notMem hl]; omega
  obtain ⟨r,hr,y,hy,diff⟩ := one_lt_card.mp enough
  obtain ⟨rhi,rC⟩ := mem_erase.mp hr
  obtain ⟨yhi,yC⟩ := mem_erase.mp hy
  obtain ⟨q',qp,inside,size⟩ := clique_traversal G C clique yC rC diff.symm
  have exit {x} (hx : x ∈ C) (dg : G.secondSmallestDegree ≤ G.degree x)
      (v) (vc : v ∈ C) (s) (sc : s ∉ C) (vs : G.Adj v s) : G.Adj x s := by
    exact inherit x hx dg v vc s (by_contra fun off => sc (closed v vc s vs off)) vs
  have run {a' b'} (l : G.Walk a' b') (lp : l.IsPath) (ll : l.length = p.length)
      (supp : ∀ v, v ∈ l.support ↔ v ∈ p.support) (endhigh : G.secondSmallestDegree ≤ G.degree a') :
      False :=
    no_saturated_universal_detour G h l lp (fun x y q hq => ll ▸ hm x y q hq) C
      (fun x hx hl => out x hx ((supp x).1 hl))
      (fun x hx t xt hl => closed x hx t xt (fun ht => hl ((supp t).2 ht))) q' qp inside
      (exit rC (high r rhi)) (exit yC (high y yhi) r rC)
      (by omega : 2 ≤ k) (sat rC (high r rhi)).2 (by omega)
      (fun v => by have := budget v; omega) (by omega)
  have ne : a ≠ b := by
    intro eq
    subst b
    have nil := Walk.isPath_iff_eq_nil.mp hp
    have pos := longest_path_length_pos G h hm
    simp [nil] at pos
  rcases le_max_iff.mp (secondSmallestDegree_le_max_degree G ne) with da | db
  · exact run p hp rfl (fun _ => Iff.rfl) da
  · exact run p.reverse hp.reverse p.length_reverse (fun _ => by simp) db

end StrictExteriorOrder

#print axioms StrictExteriorOrder.strict_component_order
