/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Geodesic.M001
public import Wow189Traceability.Geodesic.M002
public import Wow189Traceability.Geodesic.M003
public import Wow189Traceability.Geodesic.M004
public import Wow189Traceability.Geodesic.M005
public import Wow189Traceability.Geodesic.M006
public import Wow189Traceability.Geodesic.M007
public import Wow189Traceability.Geodesic.M008
public import Wow189Traceability.Geodesic.M009
public import Wow189Traceability.Geodesic.M011
public import Wow189Traceability.Geodesic.M012
public import Wow189Traceability.Geodesic.M013
public import Wow189Traceability.Geodesic.M014
public import Wow189Traceability.Geodesic.M015
public import Wow189Traceability.Geodesic.M016
public import Wow189Traceability.Geodesic.M017
public import Wow189Traceability.Geodesic.M018

@[expose] public section

namespace Wow189Traceability.Geodesic.M019

/-! Rooted paths across a clique and two distinguished vertices. -/
namespace Wow189CliqueRoute
open SimpleGraph
variable {U : Type*} [Fintype U] [DecidableEq U]

theorem rooted_route (H : SimpleGraph U) (z x : U) (zx : z ≠ x) (K : Finset U)
    (mem : ∀ a, a ∈ K ↔ a ≠ z ∧ a ≠ x)
    (cl : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → H.Adj a b)
    (contacts :
      (H.Adj z x ∧ ∃ u ∈ K, H.Adj x u) ∨
      (∃ u ∈ K, ∃ w ∈ K, u ≠ w ∧ H.Adj z u ∧ H.Adj x w) ∨
      (∃ u, K = {u} ∧ H.Adj z u ∧ H.Adj x u)) :
    ∃ l : List U, (z :: l).Perm Finset.univ.toList ∧ (z :: l).IsChain H.Adj := by
  classical
  have chain (l : List U) (nd : l.Nodup) (sub : ∀ a ∈ l, a ∈ K) : l.IsChain H.Adj :=
    (nd.imp_of_mem fun ha hb ne => cl _ (sub _ ha) _ (sub _ hb) ne).isChain
  have perm (l : List U) (nd : l.Nodup) (all : ∀ a, a ∈ l) : l.Perm Finset.univ.toList :=
    (List.perm_ext_iff_of_nodup nd Finset.univ.nodup_toList).mpr (by simpa using all)
  have zn : z ∉ K := fun hz => ((mem _).mp hz).1 rfl
  have xn : x ∉ K := fun hx => ((mem _).mp hx).2 rfl
  rcases contacts with ⟨e,u,uk,xu⟩ | ⟨u,uk,w,wk,uw,zu,xw⟩ | ⟨u,ku,zu,xu⟩
  · let mid := (K.erase u).toList
    have hm (a : U) : a ∈ mid ↔ a ≠ u ∧ a ∈ K := by simp [mid]
    have und := (mem u).mp uk
    have nd : (z :: x :: u :: mid).Nodup := by simp [mid,zx,und.1.symm,und.2.symm,zn,xn,Finset.nodup_toList]
    refine ⟨_, perm _ nd (by intro a; simp only [List.mem_cons, hm, mem]; tauto),?_⟩
    exact List.isChain_cons_cons.mpr ⟨e,List.isChain_cons_cons.mpr ⟨xu,
      chain _ (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2 (by
        intro a ha; rcases List.mem_cons.mp ha with rfl | h; exact uk; exact ((hm _).mp h).2)⟩⟩
  · let mid := ((K.erase u).erase w).toList
    have hm (a : U) : a ∈ mid ↔ a ≠ w ∧ a ≠ u ∧ a ∈ K := by simp [mid]
    have hu := (mem u).mp uk
    have hw := (mem w).mp wk
    have ndm : mid.Nodup := Finset.nodup_toList _
    have ndK : (u :: (mid ++ [w])).Nodup := by
      simp [List.nodup_append, hm, uw, ndm]
      exact fun _ aw _ _ => aw
    have ch := chain _ ndK (by
      intro a ha; simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,hm] at ha
      rcases ha with rfl | hm | rfl; exact uk; exact hm.2.2; exact wk)
    have nt : (z :: u :: (mid ++ [w,x])).Nodup := by
      simp [List.nodup_append, hm, zx, hu.1.symm, hu.2, hw.1.symm, hw.2, uw, ndm, zn]
      exact fun a aw _ ak => ⟨aw,((mem a).mp ak).2⟩
    refine ⟨_,perm _ nt (by intro a; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hm, mem]; tauto),?_⟩
    exact List.isChain_cons_cons.mpr ⟨zu,List.isChain_cons_append_cons_cons.mpr ⟨ch,xw.symm,by simp⟩⟩
  · have uk : u ∈ K := ku ▸ Finset.mem_singleton_self _
    have hu := (mem u).mp uk
    refine ⟨[u,x],perm _ (by simp [zx,hu.1.symm,hu.2]) ?_,by simp [zu,xu.symm]⟩
    intro a
    by_cases az : a = z <;> by_cases ax : a = x <;> simp [az,ax]
    simpa [ku] using (mem a).mpr ⟨az,ax⟩

end Wow189CliqueRoute

namespace Wow189CutRoot
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M006.Wow189Cut
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Every submaximal cut branch with at least two vertices is traceable from its attachment. -/
theorem rooted_submax_branch_of_deficient_pair (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {v : V} {A B : Finset V} (ha : Attached (G := G) v A) (hb : Attached (G := G) v B)
    (ab : Disjoint A B) (small : A.card < 2 * G.secondSmallestDegree)
    (a b : (A : Set V)) (ne : a ≠ b) (_non : ¬ G.Adj a.val b.val)
    (_def : (G.induce (A : Set V)).degree a + (G.induce (A : Set V)).degree b < A.card) :
    ∃ l : List V, (v :: l).Nodup ∧ (v :: l).IsChain G.Adj ∧
      ∀ w, w ∈ v :: l ↔ w = v ∨ w ∈ A := by
  classical
  obtain ⟨x,hx,min⟩ := Finset.exists_min_image A (fun y => G.degree y) ha.2.1
  have pos : (A.erase x).Nonempty := by
    by_cases ax : a.val = x
    · exact ⟨b.val,Finset.mem_erase.mpr ⟨fun bx => ne (Subtype.ext (ax.trans bx.symm)),b.property⟩⟩
    · exact ⟨a.val,Finset.mem_erase.mpr ⟨ax,a.property⟩⟩
  let S := insert v A
  let U := {y : V // y ∈ S}
  let z : U := ⟨v,Finset.mem_insert_self _ _⟩
  let e : U := ⟨x,Finset.mem_insert_of_mem hx⟩
  have zx : z ≠ e := fun eq => ha.1 ((show v = x from congrArg Subtype.val eq).symm ▸ hx)
  let K := Finset.univ.filter (fun y : U => y ≠ z ∧ y ≠ e)
  have km (y : U) : y ∈ K ↔ y ≠ z ∧ y ≠ e := by simp [K]
  have ambient (y : U) : y ∈ K ↔ y.val ∈ A.erase x := by
    have key : y.val = v ∨ y.val ∈ A := Finset.mem_insert.mp y.property
    rw [km,Finset.mem_erase]
    constructor
    · rintro ⟨yv,yx⟩
      exact ⟨fun eq => yx (Subtype.ext eq),key.resolve_left (fun eq => yv (Subtype.ext eq))⟩
    · rintro ⟨yx,hy⟩
      exact ⟨fun eq => ha.1 ((show y.val = v from congrArg Subtype.val eq) ▸ hy),fun eq => yx (congrArg Subtype.val eq)⟩
  let lift (u : V) (hu : u ∈ A.erase x) : U :=
    ⟨u,Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hu)⟩
  let I : SimpleGraph U := G.induce (S : Set V)
  let H : SimpleGraph U := {
    Adj := fun u w => I.Adj u w ∨ (u ∈ K ∧ w ∈ K ∧ u ≠ w)
    symm.symm := fun {u w} t => t.elim (fun t => Or.inl t.symm)
      (fun t => Or.inr ⟨t.2.1,t.1,t.2.2.symm⟩)
    loopless.irrefl := fun u t => t.elim (I.loopless.irrefl u) (fun t => t.2.2 rfl) }
  have init : ∃ l : List U, (z :: l).Perm Finset.univ.toList ∧ (z :: l).IsChain H.Adj := by
    apply Wow189CliqueRoute.rooted_route H z e zx K km (fun _ hu _ hw ne => Or.inr ⟨hu,hw,ne⟩)
    by_cases vx : G.Adj v x
    · obtain ⟨u,hu,xu⟩ := _root_.Wow189Traceability.Geodesic.M017.Wow189Contacts.exceptional_contact h hs ha hb ab hx pos
      exact Or.inl ⟨Or.inl vx,lift u hu,(ambient _).mpr hu,Or.inl xu⟩
    · rcases _root_.Wow189Traceability.Geodesic.M017.Wow189Contacts.distinct_contacts h hs ha hb ab hx pos vx with
        ⟨u,hu,w,hw,uw,vu,xw⟩ | ⟨u,ku,vu,xu⟩
      · exact Or.inr (Or.inl ⟨lift u hu,(ambient _).mpr hu,lift w hw,(ambient _).mpr hw,
          fun eq => uw (congrArg Subtype.val eq),Or.inl vu,Or.inl xw⟩)
      · have hu : u ∈ A.erase x := ku ▸ Finset.mem_singleton_self _
        refine Or.inr (Or.inr ⟨lift u hu,?_,Or.inl vu,Or.inl xu⟩)
        ext y
        rw [ambient,ku,Finset.mem_singleton,Finset.mem_singleton]
        exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have deg (u : U) (uk : u ∈ K) : G.secondSmallestDegree ≤ I.degree u := by
    obtain ⟨ux,ua⟩ := Finset.mem_erase.mp ((ambient u).mp uk)
    have high := _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree G ux
    rw [max_eq_left (min u.val ua)] at high
    have sub : G.neighborFinset u.val ⊆ S := by
      intro y hy
      rcases ha.2.2 _ ua y ((G.mem_neighborFinset _ _).mp hy) with t | rfl
      · exact Finset.mem_insert_of_mem t
      · exact Finset.mem_insert_self _ _
    have eq := congrArg Finset.card (G.map_neighborFinset_induce (s := (S : Set V)) u)
    have eq' : I.degree u = (G.neighborFinset u.val ∩ S).card := by
      convert eq using 1 <;> simp [I] <;> congr 1 <;> exact Subsingleton.elim _ _
    rwa [eq',Finset.inter_eq_left.mpr sub,G.card_neighborFinset_eq_degree]
  obtain ⟨l,pl,cl⟩ := _root_.Wow189Traceability.Geodesic.M016.Wow189Pinned.pinned_transfer I H z (by
    intro u w _ edge bad
    obtain ⟨uk,wk,_⟩ := edge.resolve_left bad
    have du := deg u uk
    have dw := deg w wk
    have card : Fintype.card U = A.card + 1 := by
      change Fintype.card (↥S) = _
      rw [Fintype.card_coe, Finset.card_insert_of_notMem ha.1]
    omega) init
  refine ⟨l.map Subtype.val, (pl.nodup_iff.mpr Finset.univ.nodup_toList).map Subtype.val_injective,?_,?_⟩
  · change ((z :: l).map Subtype.val).IsChain G.Adj
    rw [List.isChain_map]
    exact cl
  · intro w
    change w ∈ (z :: l).map Subtype.val ↔ _
    constructor
    · rintro hw
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hw
      exact Finset.mem_insert.mp y.property
    · intro hw
      let y : U := ⟨w,Finset.mem_insert.mpr hw⟩
      exact List.mem_map.mpr ⟨y,pl.mem_iff.mpr (by simp),rfl⟩

#print axioms rooted_submax_branch_of_deficient_pair
end Wow189CutRoot
