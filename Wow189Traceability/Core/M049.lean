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

@[expose] public section

namespace Wow189Traceability.Core.M049

/-! Spanning paths through the two sides of a two-contact separation. -/

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189

namespace TwoContactPaths
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem spanning_from_contact
    (G : SimpleGraph α) [DecidableRel G.Adj] (C : Finset α) {x y : α}
    (attach : ∃ v ∈ C, G.Adj x v)
    (closed : ∀ v ∈ C, ∀ w, G.Adj v w → w ∈ C ∨ w = x ∨ w = y)
    (lo : ∀ v ∈ C, G.secondSmallestDegree ≤ G.degree v)
    (size : C.card + 3 ≤ 2 * G.secondSmallestDegree) (three : 3 ≤ C.card) :
    ∃ a b : C, ∃ q : (G.induce (C : Set α)).Walk a b, q.IsHamiltonian ∧ G.Adj x a.val := by
  classical
  let H := G.induce (C : Set α)
  let _ : Nontrivial C := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
  have inside (v : C) (w : α) (vw : G.Adj v.val w) (hw : w ∈ C) :
      w ∈ (H.neighborFinset v).image Subtype.val :=
    mem_image.mpr ⟨⟨w,hw⟩,(H.mem_neighborFinset _ _).mpr vw,rfl⟩
  have imageSize (v : C) : ((H.neighborFinset v).image Subtype.val).card = H.degree v := by
    rw [card_image_of_injective _ Subtype.val_injective,H.card_neighborFinset_eq_degree]
  have lower (v : C) : G.secondSmallestDegree ≤ H.degree v + 2 := by
    have inc : G.neighborFinset v.val ⊆ insert x (insert y ((H.neighborFinset v).image Subtype.val)) := by
      intro w hw
      have vw := (G.mem_neighborFinset _ _).mp hw
      rcases closed _ v.property _ vw with cc | rfl | rfl
      · exact mem_insert_of_mem (mem_insert_of_mem (inside v _ vw cc))
      all_goals simp
    have cnt := card_le_card inc
    rw [G.card_neighborFinset_eq_degree] at cnt
    have c1 := card_insert_le x (insert y ((H.neighborFinset v).image Subtype.val))
    have c2 := card_insert_le y ((H.neighborFinset v).image Subtype.val)
    rw [imageSize] at c2
    have := lo v v.property
    omega
  have better (v : C) (non : ¬ G.Adj x v.val) : G.secondSmallestDegree ≤ H.degree v + 1 := by
    have inc : G.neighborFinset v.val ⊆ insert y ((H.neighborFinset v).image Subtype.val) := by
      intro w hw
      have vw := (G.mem_neighborFinset _ _).mp hw
      rcases closed _ v.property _ vw with cc | rfl | rfl
      · exact mem_insert_of_mem (inside v _ vw cc)
      · exact (non vw.symm).elim
      · exact mem_insert_self _ _
    have cnt := (card_le_card inc).trans (card_insert_le _ _)
    rw [G.card_neighborFinset_eq_degree,imageSize] at cnt
    exact (lo v v.property).trans cnt
  have cardC : Fintype.card (C : Set α) = C.card := Fintype.card_coe C
  have ore (a b : (C : Set α)) : Fintype.card (C : Set α) - 1 ≤ H.degree a + H.degree b := by
    rw [cardC]
    have := lower a
    have := lower b
    omega
  have conn : H.Connected := by
    constructor
    intro a b
    by_cases eq : a = b
    · exact eq ▸ Reachable.rfl
    by_cases adj : H.Adj a b
    · exact adj.reachable
    by_contra miss
    have dis : Disjoint (H.neighborFinset a) (H.neighborFinset b) := by
      exact disjoint_left.mpr fun w aw bw => miss
        (((H.mem_neighborFinset _ _).mp aw).reachable.trans ((H.mem_neighborFinset _ _).mp bw).symm.reachable)
    have nab : ¬ H.Adj b a := fun e => adj e.symm
    have cnt := card_le_univ (insert a (insert b (H.neighborFinset a ∪ H.neighborFinset b)))
    rw [card_insert_of_notMem (by simp [eq,nab]),card_insert_of_notMem (by simp [adj]),
      card_union_of_disjoint dis,H.card_neighborFinset_eq_degree,H.card_neighborFinset_eq_degree] at cnt
    have := ore a b
    omega
  obtain ⟨a,b,p,ham⟩ := exists_hamiltonian_path_of_ore H conn (fun a b _ _ => ore a b)
  by_cases xa : G.Adj x a.val
  · exact ⟨a,b,p,ham,xa⟩
  by_cases xb : G.Adj x b.val
  · exact ⟨b,a,p.reverse,ham.isPath.reverse.isHamiltonian_of_mem (fun v => by
      simpa using ham.mem_support v),xb⟩
  have len := ham.length_eq
  rw [cardC] at len
  let A := (univ : Finset (Fin p.length)).filter fun i => H.Adj a (p.getVert (i.val+1))
  let B := (univ : Finset (Fin p.length)).filter fun i => H.Adj b (p.getVert i.val)
  have da : H.degree a ≤ A.card := by
    rw [← H.card_neighborFinset_eq_degree]
    apply card_le_card_of_surjOn (fun i : Fin p.length => p.getVert (i.val+1))
    intro t ht
    have at' := (H.mem_neighborFinset _ _).mp ht
    obtain ⟨j,rfl,hj⟩ := Walk.mem_support_iff_exists_getVert.mp (ham.mem_support t)
    have nz : j ≠ 0 := by rintro rfl; simp at at'
    have eq : j-1+1 = j := by omega
    exact ⟨⟨j-1,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simpa [eq] using at'⟩,by simp [eq]⟩
  have db : H.degree b ≤ B.card := by
    rw [← H.card_neighborFinset_eq_degree]
    apply card_le_card_of_surjOn (fun i : Fin p.length => p.getVert i.val)
    intro t ht
    have bt := (H.mem_neighborFinset _ _).mp ht
    obtain ⟨j,rfl,hj⟩ := Walk.mem_support_iff_exists_getVert.mp (ham.mem_support t)
    have ne : j ≠ p.length := by rintro rfl; simp at bt
    exact ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,bt⟩,rfl⟩
  obtain ⟨i,ia,ib⟩ : ∃ i, i ∈ A ∧ i ∈ B := by
    by_contra! none
    have dis := disjoint_left.mpr none
    have cnt := card_le_univ (A ∪ B)
    rw [card_union_of_disjoint dis,Fintype.card_fin] at cnt
    have := better a xa
    have := better b xb
    omega
  obtain ⟨c,cyc,clen,cover⟩ := split_path_cross_cycle H ham.isPath i.isLt (by omega)
    (mem_filter.mp ia).2 (mem_filter.mp ib).2
  obtain ⟨w,hw,xw⟩ := attach
  let t : C := ⟨w,hw⟩
  have tc := (cover t).mpr (ham.mem_support t)
  let r := c.rotate t tc
  have cr : r.IsCycle := cyc.rotate tc
  refine ⟨t,_,r.tail.reverse,Walk.isHamiltonian_iff_isPath_and_length_eq.mpr
    ⟨cr.isPath_tail.reverse,?_⟩,xw⟩
  have ct := Walk.length_tail_add_one cr.not_nil
  have rl : r.length = c.length := Walk.length_rotate _ _ _
  rw [Walk.length_reverse]
  change _ = Fintype.card (C : Set α) - 1
  rw [cardC]
  omega

/- The two directed attachments distinguish which end of the connecting segment
is to be used on each side. -/
theorem no_separated_sides_of_degree_two_omission [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z x y : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support)
    (xy : x ≠ y) (zx : G.Adj z x) (zy : G.Adj z y)
    (two : ∀ v, G.Adj z v → v = x ∨ v = y)
    (C D : Finset α) (dis : Disjoint C D)
    (cover : ∀ v, v = z ∨ v = x ∨ v = y ∨ v ∈ C ∨ v ∈ D)
    (out : ∀ v ∈ C ∪ D, v ≠ z ∧ ¬ G.Adj z v)
    (sep : ∀ v ∈ C, ∀ w ∈ D, ¬ G.Adj v w)
    (cx : ∃ v ∈ C, G.Adj x v) (dy : ∃ v ∈ D, G.Adj y v) : False := by
  classical
  obtain ⟨c,cm,xc⟩ := cx
  obtain ⟨d,dm,yd⟩ := dy
  obtain ⟨order,minSize⟩ := _root_.Wow189Traceability.Core.M048.TwoContactOrder.two_contact_order_and_block_sizes G h hσ p hp hm hz hall xy zx zy two
  have oc v (hv : v ∈ C) := out v (mem_union_left _ hv)
  have od v (hv : v ∈ D) := out v (mem_union_right _ hv)
  have cc v (hv : v ∈ C) w (vw : G.Adj v w) : w ∈ C ∨ G.Adj z w := by
    rcases cover w with rfl | rfl | rfl | hw | hw
    · exact ((oc v hv).2 vw.symm).elim
    · exact Or.inr zx
    · exact Or.inr zy
    · exact Or.inl hw
    · exact (sep v hv w hw vw).elim
  have dc v (hv : v ∈ D) w (vw : G.Adj v w) : w ∈ D ∨ G.Adj z w := by
    rcases cover w with rfl | rfl | rfl | hw | hw
    · exact ((od v hv).2 vw.symm).elim
    · exact Or.inr zx
    · exact Or.inr zy
    · exact (sep w hw v hv vw.symm).elim
    · exact Or.inl hw
  have cd := Finset.disjoint_left.mp dis
  have cs := minSize C ⟨c,cm⟩ oc cc ⟨d,fun e => cd e dm,(od d dm).1,(od d dm).2,Or.inr yd⟩
  have ds := minSize D ⟨d,dm⟩ od dc ⟨c,cd cm,(oc c cm).1,(oc c cm).2,Or.inl xc⟩
  have zn : z ∉ C ∪ D := fun e => (out z e).1 rfl
  have xn : x ∉ C ∪ D := fun e => (out x e).2 zx
  have yn : y ∉ C ∪ D := fun e => (out y e).2 zy
  have all : insert z (insert x (insert y (C ∪ D))) = univ := by
    apply eq_univ_of_forall
    intro v
    simpa only [mem_insert,mem_union] using cover v
  have cnt := congrArg Finset.card all
  rw [card_insert_of_notMem (by simp [zx.ne,zy.ne,zn]),card_insert_of_notMem (by simp [xy,xn]),
    card_insert_of_notMem yn,card_union_of_disjoint dis,card_univ] at cnt
  have low := _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189.degree_lt_second_of_unique_omission G h hσ p hp hm hz hall
  have high {v} (ne : v ≠ z) : G.secondSmallestDegree ≤ G.degree v := by
    have := _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189.secondSmallestDegree_le_max_degree G ne
    omega
  have σ4 := (_root_.Wow189Traceability.Core.M022.WrittenOnTheWallII.GraphConjecture189.unique_omission_size_bounds G h hσ p hp hm hz hall).1
  obtain ⟨a₀,a₁,P,Ph,xP⟩ := spanning_from_contact G C ⟨c,cm,xc⟩
    (fun v hv w e => (cc v hv w e).imp id (two w)) (fun v hv => high (oc v hv).1)
    (by omega) (by omega)
  obtain ⟨b₀,b₁,Q,Qh,yQ⟩ := spanning_from_contact G D ⟨d,dm,yd⟩
    (fun v hv w e => (dc v hv w e).imp id (fun e => (two w e).symm))
    (fun v hv => high (od v hv).1) (by omega) (by omega)
  let A : G.Walk a₁.val a₀.val := P.reverse.map (SimpleGraph.Embedding.induce (G := G) (C : Set α)).toHom
  let B : G.Walk b₀.val b₁.val := Q.map (SimpleGraph.Embedding.induce (G := G) (D : Set α)).toHom
  have ap : A.IsPath := Ph.isPath.reverse.map (SimpleGraph.Embedding.induce (G := G) (C : Set α)).injective
  have bp : B.IsPath := Qh.isPath.map (SimpleGraph.Embedding.induce (G := G) (D : Set α)).injective
  have ac {v} (hv : v ∈ A.support) : v ∈ C := by
    change v ∈ (P.reverse.map _).support at hv
    rw [Walk.support_map] at hv
    obtain ⟨w,_,eq⟩ := List.mem_map.mp hv
    exact eq ▸ w.property
  have bd {v} (hv : v ∈ B.support) : v ∈ D := by
    change v ∈ (Q.map _).support at hv
    rw [Walk.support_map] at hv
    obtain ⟨w,_,eq⟩ := List.mem_map.mp hv
    exact eq ▸ w.property
  let R : G.Walk a₁.val b₁.val := A.append (Walk.cons xP.symm (Walk.cons zx.symm (Walk.cons zy (Walk.cons yQ B))))
  have supp : R.support = A.support ++ ([x,z,y] ++ B.support) := by
    dsimp only [R]
    rw [Walk.support_append]
    rfl
  have nd : ([x,z,y] ++ B.support).Nodup := by
    simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨zx.ne.symm,xy,fun e => xn (mem_union_right _ (bd e))⟩,
      ⟨zy.ne,fun e => zn (mem_union_right _ (bd e))⟩,
      (fun e => yn (mem_union_right _ (bd e))),bp.support_nodup⟩
  have path : R.IsPath := by
    rw [Walk.isPath_def,supp,List.nodup_append]
    refine ⟨ap.support_nodup,nd,?_⟩
    intro v hv w hw eq
    subst w
    have vc := ac hv
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with (rfl | rfl | rfl) | hw
    · exact xn (mem_union_left _ vc)
    · exact zn (mem_union_left _ vc)
    · exact yn (mem_union_left _ vc)
    · exact cd vc (bd hw)
  have len := hm _ _ R path
  have al : A.length = P.length := (Walk.length_map _ _).trans (Walk.length_reverse _)
  have bl : B.length = Q.length := Walk.length_map _ _
  have rl : R.length = A.length + (B.length+1+1+1+1) := Walk.length_append _ _
  rw [rl,al,bl] at len
  have plen := Ph.length_eq
  have qlen := Qh.length_eq
  rw [show Fintype.card (C : Set α) = C.card from Fintype.card_coe C] at plen
  rw [show Fintype.card (D : Set α) = D.card from Fintype.card_coe D] at qlen
  have small := card_le_univ (insert z p.support.toFinset)
  rw [card_insert_of_notMem (by simpa using hz),List.toFinset_card_of_nodup hp.support_nodup,
    Walk.length_support] at small
  omega

end TwoContactPaths
