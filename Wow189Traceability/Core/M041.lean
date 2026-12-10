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

@[expose] public section

namespace Wow189Traceability.Core.M041

/-! Exchange restrictions at the contacts of a uniquely omitted vertex. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M007.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- For two contacts of the unique omission, a first successor cannot join
the other contact's second successor, in either order. Such a chord replaces
one skipped successor by the omission and reverses the intervening segment. -/
theorem no_mixed_successor_chord_of_unique_omission
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support)
    {i j : ℕ} (gap : i + 2 ≤ j) (margin : j + 2 ≤ p.length)
    (ci : G.Adj z (p.getVert i)) (cj : G.Adj z (p.getVert j))
    (e : ℕ) (he : e ≤ 1) :
    ¬ G.Adj (p.getVert (i + 1 + e)) (p.getVert (j + 2 - e)) := by
  intro chord
  let stop := j + 1 - e
  let idx (k : ℕ) := if k ≤ i then k else if k ≤ stop then j + i + 2 - k else k
  let f (k : Fin (p.length + 1)) := if k.val = i + 1 then z else p.getVert (idx k.val)
  have hs : i + 2 ≤ stop := by dsimp [stop]; omega
  have bound {k : ℕ} (hk : k ≤ p.length) (skip : k ≠ i + 1) : idx k ≤ p.length := by
    dsimp [idx]; split <;> (try split) <;> omega
  have inj : Function.Injective f := by
    intro v w eq
    have avoid (k : ℕ) : z ≠ p.getVert k := fun eq => hz (eq ▸ p.getVert_mem_support k)
    dsimp only [f] at eq
    by_cases hv : v.val = i + 1 <;> by_cases hw : w.val = i + 1
    · exact Fin.ext (hv.trans hw.symm)
    · simp only [hv, if_neg hw] at eq
      exact (avoid _ eq).elim
    · simp only [hw, if_neg hv] at eq
      exact (avoid _ eq.symm).elim
    simp only [if_neg hv, if_neg hw] at eq
    have eqidx := path_getVert_inj G hp (bound (by omega) hv) (bound (by omega) hw) eq
    apply Fin.ext
    dsimp only [idx] at eqidx
    split at eqidx <;> split at eqidx <;> (try split at eqidx) <;>
      (try split at eqidx) <;> dsimp [stop] at * <;> omega
  let L := List.ofFn f
  have chain : L.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    have hk' : k < p.length := by simpa [L] using hk
    simp only [L, List.getElem_ofFn, f, idx]
    by_cases h1 : k < i
    · simpa [show k ≠ i by omega, show k ≠ i + 1 by omega, show k+1 ≠ i+1 by omega,
        show k ≤ i by omega, show k+1 ≤ i by omega] using p.adj_getVert_succ hk'
    by_cases h2 : k = i
    · subst k
      simpa using ci.symm
    by_cases h3 : k = i + 1
    · subst k
      simpa [show ¬ i+1+1 ≤ i by omega, hs, show i+1+1 ≤ stop by omega,
        show j+i+2-(i+1+1) = j by omega] using cj
    by_cases mid : k < stop
    · have step := (p.adj_getVert_succ (show j+i+2-(k+1) < p.length by omega)).symm
      have eq : j+i+2-(k+1)+1 = j+i+2-k := by dsimp [stop] at mid; omega
      rw [eq] at step
      simpa [show k ≠ i by omega,show k ≠ i+1 by omega,show k+1 ≠ i+1 by omega,
        show ¬ k ≤ i by omega,show ¬ k+1 ≤ i by omega,
        show k ≤ stop by omega,show k+1 ≤ stop by omega,eq] using step
    by_cases last : k = stop
    · have eq₁ : j+i+2-k = i+1+e := by dsimp [stop] at last; omega
      have eq₂ : k+1 = j+2-e := by dsimp [stop] at last; omega
      simp only [if_neg (show k ≠ i+1 by omega),if_neg (show k+1 ≠ i+1 by omega),
        if_neg (show ¬ k ≤ i by omega),if_neg (show ¬ k+1 ≤ i by omega),
        if_pos (show k ≤ stop by omega),if_neg (show ¬ k+1 ≤ stop by omega)]
      rwa [eq₁,eq₂]
    simpa [show k ≠ i by omega,show k ≠ i+1 by omega,show k+1 ≠ i+1 by omega,
      show ¬ k ≤ i by omega,show ¬ k+1 ≤ i by omega,
      show ¬ k ≤ stop by omega,show ¬ k+1 ≤ stop by omega] using p.adj_getVert_succ hk'
  have hlen : L.length = p.length + 1 := by simp [L]
  have hne : L ≠ [] := by intro eq; simp [eq] at hlen
  let q := Walk.ofSupport L hne chain
  have hq : q.IsPath := by
    rw [Walk.isPath_def, Walk.support_ofSupport]
    exact List.nodup_ofFn.mpr inj
  have zq : z ∈ q.support := by
    rw [Walk.support_ofSupport, List.mem_ofFn]
    exact ⟨⟨i+1,by omega⟩,by simp [f]⟩
  have shorter := shorter_path_through_omitted G h hσ p hp hm hz hall q hq zq
  simp [q, Walk.length_ofSupport, hlen] at shorter

end WrittenOnTheWallII.GraphConjecture189
