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

@[expose] public section

namespace Wow189Traceability.Core.M060

/-! Bound the number of separated pieces beyond the contacts of a critical exterior set. -/

namespace CriticalContactSeparator
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M057.BoundaryEvenCover

private theorem sum_with_exception {k : ℕ} (f : Fin k → ℕ) (j : Fin k)
    {b c : ℕ} (one : b ≤ f j) (rest : ∀ i, i ≠ j → c ≤ f i) :
    b + (k-1)*c ≤ ∑ i, f i := by
  classical
  let T := (univ : Finset (Fin k)).erase j
  have bound := sum_le_sum (s := T) (f := fun _ => c) (g := f)
    (fun i hi => rest i (mem_erase.mp hi).1)
  have card : T.card = k-1 := by simp [T]
  rw [sum_const,card,nsmul_eq_mul] at bound
  change (k-1)*c ≤ ∑ i ∈ T, f i at bound
  have total := sum_erase_add (s := univ) f (mem_univ j)
  change (∑ i ∈ T, f i) + f j = _ at total
  omega

/-- A critical component with k−1 common exits cannot coexist with k disjoint
nontrivial sets whose only exits are those same vertices. -/
theorem no_separated_pieces {α : Type*} (G : SimpleGraph α) [Fintype α] [DecidableEq α] [Nontrivial α]
    [DecidableRel G.Adj] (h : G.Connected)
    (budget : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (C S : Finset α) {k : ℕ} (three : 3 ≤ k) (size : C.card = k)
    (crit : G.secondSmallestDegree+2 = 2*k) (gsize : S.card+1 = k)
    {r : α} (hr : r ∈ C) (gs : S = (G.neighborFinset r).filter (· ∉ C))
    (exit : ∀ v ∈ C, ∀ s ∉ C, G.Adj v s → G.Adj r s)
    (B : Fin k → Finset α) (nontriv : ∀ i, 2 ≤ (B i).card)
    (dis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (outside : ∀ i, ∀ v ∈ B i, v ∉ C ∧ v ∉ S)
    (closed : ∀ i, ∀ v ∈ B i, ∀ t, G.Adj v t → t ∈ B i ∨ t ∈ S) : False := by
  classical
  have ambient := order_le_of_universal_boundary G h (K := G.secondSmallestDegree)
    (fun v => by simpa [Nat.add_comm] using budget v) C hr exit
  rw [← gs,size] at ambient
  obtain ⟨low,_,high,_⟩ := exists_min_vertex_and_secondSmallestDegree G
  have small (i) : k ≤ (B i).card := by
    obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < (B i).card from nontriv i)
    obtain ⟨v,hv,dg⟩ : ∃ v ∈ B i, G.secondSmallestDegree ≤ G.degree v := by
      by_cases e : a = low
      · exact ⟨b,hb,high b (fun f => ne (e.trans f.symm))⟩
      · exact ⟨a,ha,high a e⟩
    have inc : G.neighborFinset v ⊆ (B i).erase v ∪ S := by
      intro t ht
      have vt := (G.mem_neighborFinset _ _).mp ht
      rcases closed i v hv t vt with inside | gate
      · exact mem_union_left _ (mem_erase.mpr ⟨vt.ne.symm,inside⟩)
      · exact mem_union_right _ gate
    have count := (card_le_card inc).trans (card_union_le _ _)
    rw [G.card_neighborFinset_eq_degree,card_erase_of_mem hv] at count
    have := nontriv i
    omega
  let E := (univ.filter fun t => Even (G.dist r t)).erase r
  have esize : E.card ≤ G.secondSmallestDegree := by
    have self : r ∈ univ.filter (fun t => Even (G.dist r t)) := by simp
    have := budget r
    change (univ.filter fun t => Even (G.dist r t)).card ≤ _ at this
    simp only [E,card_erase_of_mem self]
    omega
  have even_of_gate {i v} (hv : v ∈ B i) {s} (hs : s ∈ S) (sv : G.Adj s v) : v ∈ E := by
    have so := (mem_filter.mp (gs ▸ hs)).1
    have rs := (G.mem_neighborFinset _ _).mp so
    have ne : v ≠ r := fun e => (outside i v hv).1 (e ▸ hr)
    have non : ¬G.Adj r v := fun edge => (outside i v hv).2
      (gs.symm ▸ mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge,(outside i v hv).1⟩)
    exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem_univ _,even_of_two_step_nonedge G rs sv ne.symm non⟩⟩
  have meets (i) : 1 ≤ ((B i) ∩ E).card := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B i).card by have := nontriv i; omega)
    have nr : r ∉ B i := fun e => (outside i r e).1 hr
    obtain ⟨x,y,hx,hy,xy⟩ := exists_adj_mem_notMem_of_connected G h (B i).toList
      (mem_toList.mpr hv) (by simpa using nr)
    have xb := mem_toList.mp hx
    have sy := (closed i x xb y xy).resolve_left (by simpa using hy)
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨xb,even_of_gate xb sy xy.symm⟩⟩
  have spent : (∑ i, ((B i) ∩ E).card) ≤ E.card := by
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
    · intro i _ j _ ne
      exact (dis ne).mono inter_subset_left inter_subset_left
  have interior (i) : ∃ v ∈ B i, v ∉ E := by
    by_contra! all
    have eq : B i ∩ E = B i := inter_eq_left.mpr all
    have big : k ≤ (B i ∩ E).card := by rw [eq]; exact small i
    have cnt := sum_with_exception (fun j => (B j ∩ E).card) i big (fun j _ => meets j)
    simp only [Nat.mul_one] at cnt
    omega
  choose v mem odd using interior
  have large (i) (ne : v i ≠ low) : 2*k-1 ≤ (B i).card := by
    have inc : G.neighborFinset (v i) ⊆ (B i).erase (v i) := by
      intro t ht
      have vt := (G.mem_neighborFinset _ _).mp ht
      refine mem_erase.mpr ⟨vt.ne.symm,(closed i _ (mem i) _ vt).resolve_right ?_⟩
      exact fun st => odd i (even_of_gate (mem i) st vt.symm)
    have cnt := card_le_card inc
    rw [G.card_neighborFinset_eq_degree,card_erase_of_mem (mem i)] at cnt
    have := high _ ne
    have := small i
    omega
  obtain ⟨j,hj⟩ : ∃ j : Fin k, ∀ i, i ≠ j → v i ≠ low := by
    by_cases ex : ∃ i, v i = low
    · obtain ⟨j,hit⟩ := ex
      exact ⟨j,fun i ne eq => Finset.disjoint_left.mp (dis ne) (mem i) (eq.trans hit.symm ▸ mem j)⟩
    · exact ⟨⟨0,by omega⟩,fun i _ eq => ex ⟨i,eq⟩⟩
  have needed := sum_with_exception (fun i => (B i).card) j (small j) (fun i ne => large i (hj i ne))
  let U := univ.biUnion B
  have uc : U.card = ∑ i, (B i).card := card_biUnion (fun _ _ _ _ ne => dis ne)
  have cs : Disjoint C S := by
    rw [gs]
    exact Finset.disjoint_left.mpr fun _ hc hs => (mem_filter.mp hs).2 hc
  have sep : Disjoint U (C ∪ S) := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ht
    exact (mem_union.mp ht').elim (outside i t hi).1 (outside i t hi).2
  have count := card_le_univ (U ∪ (C ∪ S))
  rw [card_union_of_disjoint sep,card_union_of_disjoint cs,uc,size] at count
  have k1 : k-1+1=k := by omega
  have k2 : 2*k-1+1=2*k := by omega
  have e1 := congrArg (fun n => n*(2*k-1)) k1
  have e2 := congrArg (fun n => S.card*n) (show G.secondSmallestDegree+1 = 2*k-1 by omega)
  have e3 := congrArg (fun n => n*(2*k-1)) (show S.card = k-1 by omega)
  nlinarith only [needed,count,ambient,crit,gsize,k1,k2,e1,e2,e3]

end CriticalContactSeparator
