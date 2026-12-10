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
public import Wow189Traceability.Core.M060
public import Wow189Traceability.Core.M061

@[expose] public section

namespace Wow189Traceability.Core.M062

/-! Restrictions on a chord joining different segments at exterior attachments. -/

namespace ExteriorChordDetour

open SimpleGraph
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M058.ExteriorCliquePacking

variable {α : Type*} {G : SimpleGraph α}

private def link {a b c d : α} (p : G.Walk a b) (edge : G.Adj b c) (q : G.Walk c d) :=
  p.append (.cons edge q)

private theorem link_support {a b c d : α} (p : G.Walk a b) (e : G.Adj b c) (q : G.Walk c d) :
    (link p e q).support = p.support ++ q.support := by simp [link, Walk.support_append]

private theorem link_path {a b c d : α} {p : G.Walk a b} {q : G.Walk c d} (e : G.Adj b c)
    (hp : p.IsPath) (hq : q.IsPath) (dis : ∀ v ∈ p.support, v ∉ q.support) :
    (link p e q).IsPath := by
  rw [Walk.isPath_def,link_support,List.nodup_append]
  exact ⟨hp.support_nodup,hq.support_nodup,fun v hv w hw eq => dis v hv (eq ▸ hw)⟩

/-- An exterior path can be inserted at i,j by reversing the path segment
from u to j, then using the chord from u to v. The omitted path positions
must be at least as numerous as the inserted exterior vertices. -/
theorem chord_pays_for_exterior (G : SimpleGraph α) {a b x y : α}
    (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ a b (w : G.Walk a b), w.IsPath → w.length ≤ p.length)
    (q : G.Walk x y) (hq : q.IsPath) (out : ∀ z ∈ q.support, z ∉ p.support)
    {i u j v : ℕ} (iu : i < u) (uj : u ≤ j) (jv : j < v) (vl : v ≤ p.length)
    (ei : G.Adj (p.getVert i) x) (ej : G.Adj y (p.getVert j))
    (chord : G.Adj (p.getVert u) (p.getVert v)) :
    q.length + 3 ≤ (u-i) + (v-j) := by
  let A := p.take i
  let B := ((p.drop u).take (j-u)).reverse
  let D := p.drop v
  have mid : G.Adj y ((p.drop u).getVert (j-u)) := by
    simpa [Walk.drop_getVert, Nat.add_sub_of_le uj] using ej
  have getA {z} (hz : z ∈ A.support) : ∃ n ≤ i, z = p.getVert n := by
    obtain ⟨n,rfl,le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    exact ⟨min i n,Nat.min_le_left ..,Walk.take_getVert ..⟩
  have getB {z} (hz : z ∈ B.support) : ∃ n, u ≤ n ∧ n ≤ j ∧ z = p.getVert n := by
    have mem : z ∈ ((p.drop u).take (j-u)).support := by simpa [B] using hz
    obtain ⟨n,rfl,le⟩ := Walk.mem_support_iff_exists_getVert.mp mem
    exact ⟨u + min (j-u) n, by omega, by omega, by simp [Walk.take_getVert,Walk.drop_getVert]⟩
  have getD {z} (hz : z ∈ D.support) : ∃ n, v ≤ n ∧ n ≤ p.length ∧ z = p.getVert n := by
    obtain ⟨n,rfl,le⟩ := Walk.mem_support_iff_exists_getVert.mp hz
    simp only [D,Walk.drop_length] at le
    exact ⟨v+n,by omega,by omega,Walk.drop_getVert ..⟩
  have Bp : B.IsPath := ((hp.drop u).take (j-u)).reverse
  have BD := link_path chord Bp (hp.drop v) (by
    intro z hz hd
    obtain ⟨m,_,hm,eq⟩ := getB hz
    obtain ⟨n,hn,bn,eq'⟩ := getD hd
    have := path_getVert_inj G hp (by omega : m ≤ p.length) bn (eq.symm.trans eq')
    omega)
  have QBD := link_path mid hq BD (by
    intro z hz h
    rw [link_support] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨n,_,_,rfl⟩ := getB h
      exact out _ hz (p.getVert_mem_support n)
    · obtain ⟨n,_,_,rfl⟩ := getD h
      exact out _ hz (p.getVert_mem_support n))
  have full := link_path ei (hp.take i) QBD (by
    intro z hz h
    obtain ⟨n,hn,eq⟩ := getA hz
    rw [link_support,link_support] at h
    rcases List.mem_append.mp h with h | h
    · exact out z h (eq ▸ p.getVert_mem_support n)
    rcases List.mem_append.mp h with h | h
    · obtain ⟨m,bm,hm,eq'⟩ := getB h
      have := path_getVert_inj G hp (by omega : n ≤ p.length) (by omega : m ≤ p.length)
        (eq.symm.trans eq')
      omega
    · obtain ⟨m,bm,hm,eq'⟩ := getD h
      have := path_getVert_inj G hp (by omega : n ≤ p.length) hm (eq.symm.trans eq')
      omega)
  have len := longest _ _ _ full
  simp only [link,Walk.length_append,Walk.length_cons,A,B,D,Walk.length_reverse,
    Walk.take_length,Walk.drop_length] at len
  omega

/-- For two contacts of a spanning exterior clique path, a chord linking their
following segments must skip at least the whole clique in total. -/
theorem clique_chord_offsets (G : SimpleGraph α) [Fintype α] [DecidableEq α]
    {a b x y : α} (p : G.Walk a b) (hp : p.IsPath)
    (longest : ∀ a b (w : G.Walk a b), w.IsPath → w.length ≤ p.length)
    (C : Finset α) (out : ∀ z ∈ C, z ∉ p.support)
    (clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y)
    {i u j v : ℕ} (iu : i < u) (uj : u ≤ j) (jv : j < v) (vl : v ≤ p.length)
    (ei : G.Adj (p.getVert i) x) (ej : G.Adj y (p.getVert j))
    (chord : G.Adj (p.getVert u) (p.getVert v)) :
    C.card + 2 ≤ (u-i) + (v-j) := by
  obtain ⟨q,path,inside,size⟩ := clique_traversal G C clique hx hy ne
  have := chord_pays_for_exterior G p hp longest q path (fun z hz => out z (inside z hz))
    iu uj jv vl ei ej chord
  omega

end ExteriorChordDetour

#print axioms ExteriorChordDetour.clique_chord_offsets
