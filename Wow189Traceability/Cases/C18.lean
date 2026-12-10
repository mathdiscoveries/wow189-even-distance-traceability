/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case18

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189.CriticalPackingCase
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M020.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M043.ExteriorCore
open _root_.Wow189Traceability.Core.M044.ComponentFlanks
open _root_.Wow189Traceability.Core.M052.ExteriorDepth
open _root_.Wow189Traceability.Core.M054.CriticalExterior

/-- If a path misses a closed exterior set of k ≥ 3 vertices
containing an edge, and 2k equals the second-smallest degree plus two, then
either the path can be strictly lengthened, or else (i) it has at least k² + k − 2 edges,
and (ii) for every high-degree root in the exterior set, at least two path vertices
outside its exits lie at odd distance from the root and at even distance from a unique
exit, and among any k indexed edges in the graph obtained by deleting the set and its
exits, two distinct indices have first endpoints in the same connected component. -/
theorem longer_path_or_quadratic_length_of_critical_exterior
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (bound : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (C : Finset α) (three : 3 ≤ C.card) (critical : 2*C.card = G.secondSmallestDegree + 2)
    {z w : α} (hz : z ∈ C) (hw : w ∈ C) (edge : G.Adj z w)
    (out : ∀ v ∈ C, v ∉ p.support)
    (closed : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C) :
    (∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ p.length < q.length) ∨
    (C.card*C.card + C.card ≤ p.length+2 ∧ ∀ r ∈ C, G.secondSmallestDegree ≤ G.degree r →
      let S := (G.neighborFinset r).filter (· ∉ C)
      let H := G.induce {v | v ∉ C ∧ v ∉ S}
      2 ≤ (p.support.toFinset.filter (fun v => v ∉ S ∧ ¬Even (G.dist r v) ∧
        (S.filter fun s => Even (G.dist s v)).card = 1)).card ∧
      ∀ A B : Fin C.card → {v : α // v ∉ C ∧ v ∉ S}, (∀ i, H.Adj (A i) (B i)) →
        ∃ i j, i ≠ j ∧ H.Reachable (A i) (A j)) := by
  classical
  by_cases longer : ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ p.length < q.length
  · exact Or.inl longer
  push Not at longer
  have hm := longer
  right
  have hs : 2 ≤ G.secondSmallestDegree := by omega
  obtain ⟨_,_,_,_,_,D,sub,_,⟨u,hu,v,hv,_,_,uv,_,_⟩,caps⟩ :=
    exists_spaced_exterior_component G h bound hs p hp hm C hz hw edge out closed
  obtain ⟨_,q,path,stay,depth⟩ := core_root_depth G D (fun t ht => (caps t ht).2)
    hu ⟨v,hv,uv⟩
  have inc : q.support.toFinset ⊆ D := fun t ht => stay t (List.mem_toFinset.mp ht)
  have count := card_le_card inc
  rw [List.toFinset_card_of_nodup path.support_nodup,Walk.length_support] at count
  have eq : D = C := eq_of_subset_of_card_le sub (by omega)
  subst D
  obtain ⟨low,_,high,_⟩ := exists_min_vertex_and_secondSmallestDegree G
  have sat {t : α} (ht : t ∈ C) (dg : G.secondSmallestDegree ≤ G.degree t) :
      (G.neighborFinset t).filter (· ∈ C) = C.erase t ∧
      ((G.neighborFinset t).filter (· ∉ C)).card+1 = C.card := by
    have inc : (G.neighborFinset t).filter (· ∈ C) ⊆ C.erase t := by
      intro y hy
      obtain ⟨adj,mem⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨((G.mem_neighborFinset _ _).mp adj).ne.symm,mem⟩
    have parts := card_filter_add_card_filter_not (s := G.neighborFinset t) (fun y => y ∈ C)
    rw [G.card_neighborFinset_eq_degree] at parts
    have inner := card_le_card inc
    rw [card_erase_of_mem ht] at inner
    have cap := (caps t ht).2
    refine ⟨eq_of_subset_of_card_le inc ?_,by omega⟩
    rw [card_erase_of_mem ht]
    omega
  have adj {t v : α} (ht : t ∈ C) (hv : v ∈ C) (diff : v ≠ t)
      (dg : G.secondSmallestDegree ≤ G.degree t) : G.Adj t v := by
    have n : v ∈ (G.neighborFinset t).filter (· ∈ C) :=
      (sat ht dg).1.symm ▸ mem_erase.mpr ⟨diff,hv⟩
    exact (G.mem_neighborFinset _ _).mp (mem_filter.mp n).1
  have clique : ∀ t ∈ C, ∀ v ∈ C, t ≠ v → G.Adj t v := by
    intro t ht v hv ne
    by_cases e : t = low
    · exact (adj hv ht ne (high v (fun f => ne (e.trans f.symm)))).symm
    · exact adj ht hv ne.symm (high t e)
  have conn (t) (ht : t ∈ C) : ∃ q : G.Walk z t, ∀ v ∈ q.support, v ∈ C := by
    by_cases e : z = t
    · subst t
      exact ⟨Walk.nil,by simpa using hz⟩
    exact ⟨Walk.cons (clique z hz t ht e) Walk.nil,by simpa using And.intro hz ht⟩
  have gap (u v : α) (q : G.Walk u v) (hq : q.IsPath) (stay : ∀ t ∈ q.support, t ∈ C)
      {i j : ℕ} (ij : i < j) (jl : j ≤ p.length) (ei : G.Adj (p.getVert i) u)
      (ej : G.Adj v (p.getVert j)) : i + q.length + 2 ≤ j :=
    exterior_path_length_le_contact_gap G p hp hm q hq (fun t ht => out t (stay t ht)) ij jl ei ej
  have interior (t) (ht : t ∈ C) (i : ℕ) (hi : i ≤ p.length) (e : G.Adj t (p.getVert i)) :
      1 ≤ i ∧ i < p.length := by
    have margin := rooted_exterior_path_margins G p hp hm (Walk.nil : G.Walk t t)
      Walk.IsPath.nil (by simpa using out t ht) hi e
    simp only [Walk.length_nil] at margin
    omega
  have inherit := critical_component_inherits_boundary G h bound hs p hp hm C hz hw edge
    out closed critical.le three interior
    (fun _ hr _ hy _ hi e => no_adj_succ_of_component_contact G p C conn
      (fun u v q hq st _ _ => gap u v q hq st) hr hy hi e)
    (fun _ hr _ hy _ hi₀ hi e => no_adj_pred_of_component_contact G p C conn
      (fun u v q hq st _ _ => gap u v q hq st) hr hy hi₀ hi e)
  have room : 1 < (C.erase low).card := by
    by_cases hl : low ∈ C
    · rw [card_erase_of_mem hl]; omega
    · rw [erase_eq_of_notMem hl]; omega
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp room
  obtain ⟨xhi,xC⟩ := mem_erase.mp hx
  obtain ⟨yhi,yC⟩ := mem_erase.mp hy
  let I := (range (p.length+1)).filter fun i => G.Adj x (p.getVert i)
  have idx (i) : i ∈ I ↔ i ≤ p.length ∧ G.Adj x (p.getVert i) := by simp [I]
  have incl : (G.neighborFinset x).filter (· ∉ C) ⊆ I.image p.getVert := by
    intro t ht
    obtain ⟨e,nc⟩ := mem_filter.mp ht
    have xt := (G.mem_neighborFinset _ _).mp e
    have onp : t ∈ p.support := by_contra fun off => nc (closed x xC t xt off)
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp onp
    exact mem_image.mpr ⟨i,(idx i).mpr ⟨hi,xt⟩,rfl⟩
  have many := (card_le_card incl).trans card_image_le
  have size := (sat xC (high x xhi)).2
  have room : C.card-2+1 ≤ I.card := by omega
  let s := I.orderEmbOfCardLe room
  have si (i) := (idx _).mp (I.orderEmbOfCardLe_mem room i)
  have packed := _root_.Wow189Traceability.Core.M058.ExteriorCliquePacking.packed_contacts G p hp hm C out clique xC yC ne
    (fun u v q hq st _ _ => gap u v q hq st) s s.strictMono (fun i => (si i).1)
    (fun i => ⟨(si i).2,inherit y yC (high y yhi) x xC _ (p.getVert_mem_support _) (si i).2⟩)
  have tw : C.card - 2 + 2 = C.card := by omega
  have plen : C.card*C.card + C.card ≤ p.length+2 := by
    nlinarith [congrArg (fun t => t*(C.card+1)) tw]
  refine ⟨plen,?_⟩
  intro r hr dg S H
  have countS : S.card+1 = C.card := (sat hr dg).2
  have exit (v) (hv : v ∈ C) (s) (sc : s ∉ C) (vs : G.Adj v s) : G.Adj r s :=
    inherit r hr dg v hv s (by_contra fun off => sc (closed v hv s vs off)) vs
  constructor
  · apply _root_.Wow189Traceability.Core.M059.ExteriorPrivateContacts.two_private_contacts G h
      G.secondSmallestDegree (fun t => by simpa [Nat.add_comm] using bound t) p hp C hr out exit S rfl
    have e := congrArg (fun t => S.card*t) critical
    have f := congrArg (fun t => t*C.card) countS
    nlinarith only [plen,critical,countS,e,f]
  intro A B edges
  by_contra! sep
  let parts (i : Fin C.card) := univ.filter fun v =>
    ∃ hv : v ∉ C ∧ v ∉ S, H.Reachable (A i) ⟨v,hv⟩
  have member (i) (t : {v : α // v ∉ C ∧ v ∉ S}) :
      t.val ∈ parts i ↔ H.Reachable (A i) t := by simp [parts, t.property]
  have nontriv (i) : 2 ≤ (parts i).card := by
    apply one_lt_card.mpr
    exact ⟨_,(member i (A i)).mpr .rfl,_,(member i (B i)).mpr (edges i).reachable,
      fun e => (edges i).ne (Subtype.ext e)⟩
  have outs (i) (t) (ht : t ∈ parts i) : t ∉ C ∧ t ∉ S := ((mem_filter.mp ht).2).choose
  apply _root_.Wow189Traceability.Core.M060.CriticalContactSeparator.no_separated_pieces G h bound C S three rfl critical.symm countS
    hr rfl exit parts nontriv _ outs
  · intro i v hv t vt
    by_cases st : t ∈ S
    · exact Or.inr st
    have tc : t ∉ C := by
      intro tc
      have rv := exit t tc v (outs i v hv).1 vt.symm
      exact (outs i v hv).2 (mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr rv,(outs i v hv).1⟩)
    have step : H.Adj (⟨v,outs i v hv⟩ : {x : α // x ∉ C ∧ x ∉ S}) ⟨t,tc,st⟩ := vt
    exact Or.inl ((member i ⟨t,tc,st⟩).mpr
      (((member i ⟨v,outs i v hv⟩).mp hv).trans step.reachable))
  · intro i j ne
    apply Finset.disjoint_left.mpr
    intro t ti tj
    let v : {v : α // v ∉ C ∧ v ∉ S} := ⟨t,outs i t ti⟩
    exact sep i j ne (((member i v).mp ti).trans ((member j v).mp tj).symm)

end WrittenOnTheWallII.GraphConjecture189.CriticalPackingCase

end Wow189Traceability.Case18
