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

@[expose] public section

namespace Wow189Traceability.Geodesic.M016

/-! Degree-sum completion preserving a prescribed endpoint. -/
namespace Wow189Pinned
open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

def pendant (z : V) : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, some y => y = z
    | some x, none => x = z
    | none, none => False
  symm.symm := by rintro (_|x) (_|y) <;> simp_all [G.adj_comm]
  loopless.irrefl := by rintro (_|x) <;> simp

/-- A path through a leaf can be oriented to start there. -/
theorem leaf_first (z : V) (l : List (Option V)) (has : none ∈ l)
    (nd : l.Nodup) (ch : l.IsChain (pendant G z).Adj) :
    ∃ r, (none :: r).Perm l ∧ (none :: r).IsChain (pendant G z).Adj := by
  obtain ⟨p,q,eq⟩ := List.append_of_mem has
  subst l
  cases q with
  | nil =>
    have re : (p ++ [none]).reverse = none :: p.reverse := by simp
    refine ⟨p.reverse,re ▸ List.reverse_perm (p ++ [none]),?_⟩
    simpa using _root_.Wow189Traceability.Geodesic.M013.Wow189DistantEdge.reverse_chain _ ch
  | cons b q =>
    induction p using List.reverseRecOn with
    | nil => exact ⟨_,List.Perm.refl _,ch⟩
    | append_singleton p a _ =>
      have mid : (p ++ a :: none :: b :: q).IsChain (pendant G z).Adj := by simpa using ch
      have e := List.isChain_append_cons_cons.mp mid
      have f := List.isChain_cons_cons.mp e.2.2
      have an : a = some z := by cases a <;> simpa [pendant] using e.2.1
      have bn : b = some z := by cases b <;> simpa [pendant] using f.1
      subst a; subst b
      have clash := (List.nodup_append.mp nd).2.2 (some z) (by simp) (some z) (by simp) rfl
      exact clash.elim

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] in
theorem degree_some_le (z x : V) [DecidableRel (pendant G z).Adj] :
    G.degree x ≤ (pendant G z).degree (some x) := by
  classical
  have sub : (G.neighborFinset x).map Function.Embedding.some ⊆
      (pendant G z).neighborFinset (some x) := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hy
    exact ((pendant G z).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ht)
  simpa using Finset.card_le_card sub

/-- Completing nonedges of degree sum at least the order preserves a spanning
path starting at a specified vertex. -/
theorem pinned_transfer (H : SimpleGraph V) (z : V)
    (bound : ∀ a b, a ≠ b → H.Adj a b → ¬ G.Adj a b →
      Fintype.card V ≤ G.degree a + G.degree b)
    (init : ∃ l : List V, (z :: l).Perm Finset.univ.toList ∧ (z :: l).IsChain H.Adj) :
    ∃ l : List V, (z :: l).Perm Finset.univ.toList ∧ (z :: l).IsChain G.Adj := by
  classical
  let : Nonempty V := ⟨z⟩
  obtain ⟨l,pl,cl⟩ := init
  let t : List (Option V) := none :: (z :: l).map some
  have ct : t.IsChain (pendant H z).Adj := by
    apply List.isChain_cons_cons.mpr
    refine ⟨rfl, ?_⟩
    change ((z :: l).map some).IsChain (pendant H z).Adj
    rw [List.isChain_map]
    exact cl
  have nt : t.Nodup := List.nodup_cons.mpr ⟨by simp, (pl.nodup_iff.mpr Finset.univ.nodup_toList).map (Option.some_injective V)⟩
  have all (x : Option V) : x ∈ t := by
    cases x with
    | none => exact List.mem_cons_self
    | some x =>
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,pl.mem_iff.mpr (by simp),rfl⟩)
  obtain ⟨a,b,p,hp⟩ := _root_.Wow189Traceability.Geodesic.M008.RelativeOre.path_transfer
    (pendant G z) (pendant H z) (by
      rintro (_|x) (_|y) ne e bad
      · exact (ne rfl).elim
      · exact (bad e).elim
      · exact (bad e).elim
      · have le := bound x y (fun eq => ne (congrArg some eq)) e bad
        have dx := degree_some_le G z x
        have dy := degree_some_le G z y
        rw [Fintype.card_option]
        omega) ⟨_,_, Walk.ofSupport t (by simp [t]) ct, by
          apply Walk.IsPath.isHamiltonian_iff (by simpa [Walk.isPath_def] using nt) |>.mpr
          simpa [Walk.support_ofSupport] using all⟩
  obtain ⟨r,pr,cr⟩ := leaf_first G z p.support (hp.mem_support _) hp.isPath.support_nodup p.isChain_adj_support
  have ndr := pr.nodup_iff.mpr hp.isPath.support_nodup
  obtain ⟨s,es⟩ : ∃ s : List V, r = s.map some := by
    have no := (List.nodup_cons.mp ndr).1
    clear_value t
    clear pr cr ndr
    induction r with
    | nil => exact ⟨[],rfl⟩
    | cons x r ih =>
      cases x with
      | none => simp at no
      | some x =>
        obtain ⟨s,eq⟩ := ih (fun hr => no (List.mem_cons_of_mem _ hr))
        exact ⟨x :: s, by simp [eq]⟩
  subst r
  have mem (x : V) : x ∈ s := by
    have := pr.mem_iff.mpr (hp.mem_support (some x))
    simpa using this
  cases s with
  | nil => simpa using mem z
  | cons x s =>
    have e := List.isChain_cons_cons.mp cr
    have xz : x = z := e.1
    subst x
    refine ⟨s, List.perm_ext_iff_of_nodup ?_ Finset.univ.nodup_toList |>.mpr (by simpa using mem), ?_⟩
    · exact List.Nodup.of_map _ (List.nodup_cons.mp ndr).2
    · have ch : ((z :: s).map some).IsChain (pendant G z).Adj := e.2
      rw [List.isChain_map] at ch
      exact ch

end Wow189Pinned
