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

@[expose] public section

namespace Wow189Traceability.Core.M026

/-! A nontrivial exterior component cannot attach only through a low-degree vertex. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M002.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- A missed cut vertex that separates a neighbor from the entire longest
path cannot have degree below the second smallest. The two distance parities
cover the path, while the endpoint degree sum forces one more vertex. -/
theorem second_le_degree_of_missed_separator (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    (hsep : ∀ t (ht : t ∈ p.support), ¬ (G.induce {x : α | x ≠ z}).Reachable
      ⟨w,hzw.ne.symm⟩ ⟨t,fun e => hz (e ▸ ht)⟩) :
    G.secondSmallestDegree ≤ G.degree z := by
  classical
  by_contra! hlow
  have high {u : α} (hu : u ∈ p.support) : G.secondSmallestDegree ≤ G.degree u := by
    have hne : z ≠ u := fun e => hz (e.symm ▸ hu)
    have := secondSmallestDegree_le_max_degree G hne
    omega
  let E := fun v : α => Finset.univ.filter (fun t : α => Even (G.dist v t))
  have sub : p.support.toFinset ⊆ ((E z).erase z) ∪ ((E w).erase w) := by
    intro t ht
    have htp := List.mem_toFinset.mp ht
    have htz : t ≠ z := fun e => hz (e ▸ htp)
    have htw : t ≠ w := fun e => hw (e ▸ htp)
    by_cases hpar : Even (G.dist z t)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨htz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpar⟩⟩)
    · apply Finset.mem_union_right
      apply Finset.mem_erase.mpr
      refine ⟨htw,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
      rw [dist_eq_one_add_dist_across_cut G h z hzw.ne.symm htz hzw (hsep t htp),Nat.add_comm,Nat.even_add_one]
      exact hpar
  have hcard := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have self (v : α) : v ∈ E v := by simp [E]
  rw [Finset.card_erase_of_mem (self z),Finset.card_erase_of_mem (self w),
    List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support] at hcard
  have ecard (v : α) : (E v).card = G.distEven v := rfl
  rw [ecard,ecard] at hcard
  have ha := high p.start_mem_support
  have hb := high p.end_mem_support
  have hlen := (longest_path_degree_sum_le G h hp hm (fun hh => hz (hh.mem_support z))).1
  have := hσ z
  have := hσ w
  omega

/-- At least one boundary vertex on the component side has degree at least σ. -/
theorem exists_high_attachment_in_exterior_component (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v : α, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (C : Finset α) (hzC : z ∈ C) (hwC : w ∈ C) (hzw : G.Adj z w)
    (hout : ∀ x ∈ C, x ∉ p.support)
    (hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∉ p.support → y ∈ C)
    (hconn : ∀ x ∈ C, ∃ q : G.Walk z x, ∀ v ∈ q.support, v ∈ C) :
    ∃ x ∈ C, G.secondSmallestDegree ≤ G.degree x ∧ ∃ t ∈ p.support, G.Adj x t := by
  classical
  by_contra! hbad
  have ha : a ∉ C := fun ha => hout _ ha p.start_mem_support
  obtain ⟨r,s,hr,hs,hrs⟩ := exists_adj_mem_notMem_of_connected G h C.toList
    (Finset.mem_toList.mpr hzC) (by simpa using ha)
  have hrC := Finset.mem_toList.mp hr
  have hsout : s ∉ C := by simpa using hs
  have hsp : s ∈ p.support := by by_contra hn; exact hsout (hclosed _ hrC _ hrs hn)
  have hlow : G.degree r < G.secondSmallestDegree := by
    by_contra! hge
    exact hbad r hrC hge s hsp hrs
  have hclosed' {v : α} (hv : v ∈ C) (hne : v ≠ r) {t : α} (hvt : G.Adj v t) : t ∈ C := by
    apply hclosed _ hv _ hvt
    have hdeg := secondSmallestDegree_le_max_degree G hne
    exact fun ht => hbad v hv (by omega) t ht hvt
  have neighbor : ∃ u ∈ C, G.Adj r u := by
    by_cases e : r = z
    · exact ⟨w,hwC,e ▸ hzw⟩
    obtain ⟨q,hq⟩ := hconn r hrC
    have step : ∀ {v t : α} (walk : G.Walk v t), v ≠ t →
        (∀ x ∈ walk.support, x ∈ C) → ∃ u ∈ C, G.Adj v u := by
      intro v t walk ht hstay
      cases walk with
      | nil => exact (ht rfl).elim
      | cons hv walk => exact ⟨_,hstay _ (List.mem_cons_of_mem _ walk.start_mem_support),hv⟩
    exact step q.reverse e (fun x hx => hq x (by simpa using hx))
  obtain ⟨u,hu,hru⟩ := neighbor
  apply hlow.not_ge (second_le_degree_of_missed_separator G h hσ p hp hm
    (hout _ hrC) (hout _ hu) hru ?_)
  intro t ht reach
  obtain ⟨q⟩ := reach
  have stay : ∀ {v t : {x : α // x ≠ r}}, (G.induce {x : α | x ≠ r}).Walk v t →
      v.val ∈ C → t.val ∈ C := by
    intro v t walk hv
    induction walk with
    | nil => exact hv
    | @cons v y t hxy _ ih => exact ih (hclosed' hv v.property hxy)
  exact hout _ (stay q hu) ht

end WrittenOnTheWallII.GraphConjecture189
