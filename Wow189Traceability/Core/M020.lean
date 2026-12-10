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

@[expose] public section

namespace Wow189Traceability.Core.M020

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M017.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [DecidableEq α]

/-- An exterior path between the contacts at i and j can replace that segment.
Consequently the gap between contacts is at least the exterior length plus two. -/
theorem exterior_path_length_le_contact_gap (G : SimpleGraph α)
    {a b x y : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (w : G.Walk u v), w.IsPath → w.length ≤ p.length)
    (q : G.Walk x y) (hq : q.IsPath) (ho : ∀ v ∈ q.support, v ∉ p.support)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hx : G.Adj (p.getVert i) x) (hy : G.Adj y (p.getVert j)) :
    i + q.length + 2 ≤ j := by
  let l := (p.take i).support
  let r := (p.drop j).support
  have hr : r = p.support.drop j := by simp [r, Nat.min_eq_left hj]
  have hl : l = p.support.take (i+1) := Walk.support_take ..
  have hlt : l = (p.support.take j).take (i+1) := by
    simp [hl,List.take_take,Nat.min_eq_left (show i+1 ≤ j by omega)]
  have hlp : l ⊆ p.support := by rw [hl]; exact List.take_subset ..
  have hrp : r ⊆ p.support := by rw [hr]; exact List.drop_subset ..
  have hsplit : (p.support.take j ++ r).Nodup := by simpa [hr] using hp.support_nodup
  have hnodup := List.nodup_append.mp hsplit
  have hd : (l ++ q.support ++ r).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_append.mpr ⟨(hp.take i).support_nodup,hq.support_nodup,?_⟩,
      (hp.drop j).support_nodup,?_⟩
    · intro u hu v hv e
      exact ho _ hv (e ▸ hlp hu)
    · intro u hu v hv e
      rcases List.mem_append.mp hu with hu | hu
      · rw [hlt] at hu
        exact hnodup.2.2 u (List.mem_of_mem_take hu) v hv e
      · exact ho _ hu (e.symm ▸ hrp hv)
  have hhead {u v : α} (s : G.Walk u v) : s.support.head? = some u := by
    rw [List.head?_eq_some_head s.support_ne_nil,s.head_support]
  have hlast {u v : α} (s : G.Walk u v) : s.support.getLast? = some v := by
    rw [List.getLast?_eq_some_getLast s.support_ne_nil,s.getLast_support]
  have hc₁ : (l ++ q.support).IsChain G.Adj := by
    apply List.IsChain.append (p.take i).isChain_adj_support q.isChain_adj_support
    intro u hu v hv
    change (p.take i).support.getLast? = some u at hu
    rw [hlast,Option.some.injEq] at hu
    change q.support.head? = some v at hv
    rw [hhead,Option.some.injEq] at hv
    exact hu ▸ hv ▸ hx
  have hc : (l ++ q.support ++ r).IsChain G.Adj := by
    apply List.IsChain.append hc₁ (p.drop j).isChain_adj_support
    intro u hu v hv
    have hlast' : (l ++ q.support).getLast? = some y := by
      simp [List.getLast?_append, hlast]
    change (l ++ q.support).getLast? = some u at hu
    rw [hlast',Option.some.injEq] at hu
    change (p.drop j).support.head? = some v at hv
    rw [hhead,Option.some.injEq] at hv
    exact hu ▸ hv ▸ hy
  have hne : l ++ q.support ++ r ≠ [] := by simp
  let t := Walk.ofSupport _ hne hc
  have ht : t.IsPath := by simpa [t,Walk.isPath_def,Walk.support_ofSupport] using hd
  have bound := hm _ _ t ht
  simp only [t,Walk.length_ofSupport,List.length_append,l,r,Walk.length_support,
    Walk.take_length,Walk.drop_length,Nat.min_eq_left (by omega : i ≤ p.length)] at bound
  omega

end WrittenOnTheWallII.GraphConjecture189
