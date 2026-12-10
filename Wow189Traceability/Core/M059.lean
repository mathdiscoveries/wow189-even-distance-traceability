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

@[expose] public section

namespace Wow189Traceability.Core.M059

/-! Parity double counting at the common contacts of a critical exterior component. -/

namespace ExteriorPrivateContacts
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M057.BoundaryEvenCover

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If a path is long relative to the number of common exits, at least two
path vertices have odd distance to the exterior root and even distance to
exactly one exit. Only the global parity budget at the exits can force this. -/
theorem two_private_contacts (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (K : ℕ) (budget : ∀ v, G.distEven v ≤ K+1)
    {a b r : α} (p : G.Walk a b) (hp : p.IsPath) (C : Finset α) (hr : r ∈ C)
    (out : ∀ v ∈ C, v ∉ p.support)
    (exit : ∀ v ∈ C, ∀ s ∉ C, G.Adj v s → G.Adj r s)
    (S : Finset α) (gates : S = (G.neighborFinset r).filter (· ∉ C))
    (long : 2 * (K + S.card) + S.card*K + 2 ≤ 2*(p.length+1)) :
    2 ≤ (p.support.toFinset.filter (fun v => v ∉ S ∧ ¬Even (G.dist r v) ∧
      (S.filter fun s => Even (G.dist s v)).card = 1)).card := by
  classical
  let E (s : α) := univ.filter fun v => Even (G.dist s v)
  let V := p.support.toFinset
  let W := V.filter fun v => v ∉ S ∧ ¬Even (G.dist r v)
  let deg (v : α) := (S.filter fun s => Even (G.dist s v)).card
  let P := W.filter fun v => deg v = 1
  have self (s : α) : s ∈ E s := by simp [E]
  have bnd (s : α) : (E s).card ≤ K+1 := budget s
  have wmem {v} (hv : v ∈ W) : v ∈ p.support ∧ v ∉ S ∧ ¬Even (G.dist r v) :=
    ⟨List.mem_toFinset.mp (mem_filter.mp hv).1,(mem_filter.mp hv).2⟩
  have covered {v} (hv : v ∈ W) : 1 ≤ deg v := by
    obtain ⟨onp,_,odd⟩ := wmem hv
    obtain ⟨s,sc,rs,dist⟩ := shortest_exit G h C hr (fun vc => out v vc onp) exit
    rw [dist,Nat.even_add_one] at odd
    apply card_pos.mpr
    refine ⟨s,mem_filter.mpr ⟨?_,Classical.not_not.mp odd⟩⟩
    rw [gates]
    exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr rs,sc⟩
  have point (v) (hv : v ∈ W) : 2 ≤ deg v + (if deg v = 1 then 1 else 0) := by
    have := covered hv
    split <;> omega
  have lower := sum_le_sum point
  have indicator : (∑ v ∈ W, if deg v = 1 then 1 else 0) = P.card := by
    simp only [P,card_filter]
  rw [sum_add_distrib,indicator] at lower
  simp only [sum_const,nsmul_eq_mul] at lower
  change W.card*2 ≤ (∑ v ∈ W, deg v) + P.card at lower
  have transposed : (∑ v ∈ W, deg v) = ∑ s ∈ S, (W.filter fun v => Even (G.dist s v)).card :=
    (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := W) (fun s v => Even (G.dist s v))).symm
  have per (s : α) (hs : s ∈ S) : (W.filter fun v => Even (G.dist s v)).card ≤ K := by
    have inc : (W.filter fun v => Even (G.dist s v)) ⊆ (E s).erase s := by
      intro v hv
      obtain ⟨vw,ev⟩ := mem_filter.mp hv
      exact mem_erase.mpr ⟨fun e => (wmem vw).2.1 (e ▸ hs),mem_filter.mpr ⟨mem_univ _,ev⟩⟩
    have count := card_le_card inc
    rw [card_erase_of_mem (self s)] at count
    have := bnd s
    omega
  rw [transposed] at lower
  have upper := sum_le_sum per
  simp only [sum_const,nsmul_eq_mul] at upper
  change (∑ s ∈ S, (W.filter fun v => Even (G.dist s v)).card) ≤ S.card*K at upper
  have combined := Nat.le_trans lower (Nat.add_le_add_right upper P.card)
  have cover : V ⊆ W ∪ S ∪ (E r).erase r := by
    intro v hv
    by_cases vs : v ∈ S
    · exact mem_union_left _ (mem_union_right _ vs)
    by_cases ev : Even (G.dist r v)
    · apply mem_union_right
      exact mem_erase.mpr ⟨fun e => out r hr (e ▸ List.mem_toFinset.mp hv),
        mem_filter.mpr ⟨mem_univ _,ev⟩⟩
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hv,vs,ev⟩))
  have cv := (card_le_card cover).trans (card_union_le _ _)
  have ws := card_union_le W S
  rw [card_erase_of_mem (self r)] at cv
  have vr : V.card = p.length+1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support]
  have := bnd r
  have pc : 2 ≤ P.card := by omega
  simpa [P,W,V,deg,filter_filter,and_assoc] using pc

end ExteriorPrivateContacts
