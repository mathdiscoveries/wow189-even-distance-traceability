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

@[expose] public section

namespace Wow189Traceability.Core.M029

/-! Escaping an exceptional endpoint by a single Pósa rotation. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- A nonspanning longest path with two non-leaf endpoints is at least twice
the second-smallest degree. If the exceptional vertex is an endpoint, rotate
at its second incident edge to obtain two nonexceptional endpoints. -/
theorem twice_second_le_length_of_nonleaf_ends (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hn : ¬p.IsHamiltonian) (ha : 2 ≤ G.degree a) (hb : 2 ≤ G.degree b) :
    2 * G.secondSmallestDegree ≤ p.length := by
  classical
  obtain ⟨z,_,hdeg,_⟩ := exists_min_vertex_and_secondSmallestDegree G
  have positive := longest_path_length_pos G h hm
  have hab : a ≠ b := by
    rintro rfl
    rw [(Walk.isPath_iff_nil.mp hp).eq_nil] at positive
    simp at positive
  have rotate {x : α} (q : G.Walk z x) (hq : q.IsPath)
      (he : q.length = p.length) (hsp : ∀ v, v ∈ q.support ↔ v ∈ p.support)
      (hx : x ≠ z) (hz : 2 ≤ G.degree z) : 2 * G.secondSmallestDegree ≤ p.length := by
    have hmq : ∀ (u v : α) (r : G.Walk u v), r.IsPath → r.length ≤ q.length :=
      fun u v r hr => he ▸ hm u v r hr
    have hex : ∃ t, G.Adj z t ∧ t ≠ q.getVert 1 := by
      by_contra! no
      have sub : G.neighborFinset z ⊆ {q.getVert 1} :=
        fun t ht => Finset.mem_singleton.mpr (no t ((G.mem_neighborFinset _ _).mp ht))
      have hc := Finset.card_le_card sub
      rw [G.card_neighborFinset_eq_degree,Finset.card_singleton] at hc
      omega
    obtain ⟨t,hzt,ht⟩ := hex
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp
      (adj_mem_support_of_longest_left G hq hmq hzt)
    have hi0 : i ≠ 0 := by rintro rfl; simp at hzt
    have hi1 : i ≠ 1 := fun eq => ht (by rw [eq])
    have pred : i-1+1 = i := by omega
    obtain ⟨r,hr,hrl,hrs⟩ := path_rotate_left G hq (by omega : i-1 < q.length)
      (by simpa [pred] using hzt)
    have hnew : q.getVert (i-1) ≠ z := by
      intro hh
      have hi' : q.getVert (i-1) = q.getVert 0 := by simpa using hh
      have := path_getVert_inj G hq (by omega : i-1 ≤ q.length) (Nat.zero_le _) hi'
      omega
    have hmr : ∀ (u v : α) (s : G.Walk u v), s.IsPath → s.length ≤ r.length :=
      fun u v s hs => hrl ▸ hmq u v s hs
    have hnr : ¬r.IsHamiltonian := fun hh => hn (hp.isHamiltonian_of_mem
      (fun v => (hsp v).mp ((hrs v).mp (hh.mem_support v))))
    have hsum := (longest_path_degree_sum_le G h hr hmr hnr).1
    have := hdeg _ hnew
    have := hdeg _ hx
    omega
  by_cases e : a = z
  · subst z
    exact rotate p hp rfl (fun _ => Iff.rfl) hab.symm ha
  by_cases f : b = z
  · subst z
    exact rotate p.reverse hp.reverse (by simp) (fun _ => by simp) hab hb
  have := (longest_path_degree_sum_le G h hp hm hn).1
  have := hdeg a e
  have := hdeg b f
  omega

end WrittenOnTheWallII.GraphConjecture189
