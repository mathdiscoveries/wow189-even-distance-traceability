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
public import Wow189Traceability.Core.M062
public import Wow189Traceability.Core.M063
public import Wow189Traceability.Core.M064
public import Wow189Traceability.Core.M065
public import Wow189Traceability.Core.M066
public import Wow189Traceability.Core.M067

@[expose] public section

namespace Wow189Traceability.Core.M068

/-! Independent sets from the attachments of a longest path. -/

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M020.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M044.ComponentFlanks
open _root_.Wow189Traceability.Core.M062.ExteriorChordDetour

namespace ExteriorIndependence

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The start of a longest path and the successors of the attachments of a
connected exterior set extend every independent subset of that exterior set. -/
theorem extend_across_contacts (G : SimpleGraph α) {a b z : α}
    (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ x y (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (C : Finset α) (outside : ∀ x ∈ C, x ∉ p.support)
    (conn : ∀ x ∈ C, ∃ q : G.Walk z x, ∀ v ∈ q.support, v ∈ C)
    (I : Finset ℕ) (contact : ∀ i ∈ I, i < p.length ∧ ∃ x ∈ C, G.Adj x (p.getVert i))
    (T : Finset α) (inside : T ⊆ C) (ind : G.IsIndepSet (T : Set α)) :
    ∃ S : Finset α, T ⊆ S ∧ G.IsIndepSet (S : Set α) ∧ S.card = T.card + I.card + 1 := by
  classical
  let f := fun i => p.getVert (i+1)
  let F := I.image f
  have sep {i j : ℕ} (hi : i ∈ I) (hj : j ∈ I) (lt : i < j) : ¬ G.Adj (f i) (f j) := by
    obtain ⟨bi,x,hx,xi⟩ := contact i hi
    obtain ⟨bj,y,hy,yj⟩ := contact j hj
    obtain ⟨q,path,st⟩ := exists_path_in_component G C conn hx hy
    intro edge
    have n := chord_pays_for_exterior G p hp hm q path (fun v hv => outside v (st v hv))
      (Nat.lt_succ_self i) lt (Nat.lt_succ_self j) bj xi.symm yj edge
    omega
  have noF {u v : α} (hu : u ∈ F) (hv : v ∈ F) : ¬ G.Adj u v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    rcases lt_trichotomy i j with lt | rfl | lt
    · exact sep hi hj lt
    · exact G.loopless.irrefl _
    · exact fun e => sep hj hi lt e.symm
  have fromStart {v} (hv : v ∈ F) : ¬ G.Adj a v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨bi,x,hx,xi⟩ := contact i hi
    intro e
    obtain ⟨q,hq,len,supp⟩ := path_rotate_left G hp bi e
    exact outside x hx ((supp x).mp (adj_mem_support_of_longest_left G hq
      (fun u v w hw => len ▸ hm u v w hw) xi.symm))
  have fromC {u v} (hu : u ∈ C) (hv : v ∈ F) : ¬ G.Adj u v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨bi,x,hx,xi⟩ := contact i hi
    exact no_adj_succ_of_component_contact G p C conn
      (fun _ _ q path st _ _ lt bj => exterior_path_length_le_contact_gap G p hp hm q path
        (fun v hv => outside v (st v hv)) lt bj) hx hu bi xi
  have fromA {u} (hu : u ∈ C) : ¬ G.Adj a u := fun e =>
    outside u hu (adj_mem_support_of_longest_left G hp hm e)
  have dis : Disjoint T F := Finset.disjoint_left.mpr (by
    intro v hv hF
    obtain ⟨i,_,rfl⟩ := mem_image.mp hF
    exact outside _ (inside hv) (p.getVert_mem_support _))
  have fresh : a ∉ T ∪ F := by
    intro ha
    rcases mem_union.mp ha with ht | hf
    · exact outside _ (inside ht) p.start_mem_support
    obtain ⟨i,hi,e⟩ := mem_image.mp hf
    have eq : p.getVert (i+1) = p.getVert 0 := by simpa [f] using e
    have n := path_getVert_inj G hp (contact i hi).1 (Nat.zero_le _) eq
    omega
  have count : F.card = I.card := card_image_of_injOn (by
    intro i hi j hj eq
    have n := path_getVert_inj G hp (contact i hi).1 (contact j hj).1 eq
    omega)
  refine ⟨insert a (T ∪ F), fun v hv => mem_insert_of_mem (mem_union_left _ hv), ?_, ?_⟩
  · intro u hu v hv ne
    change u ∈ insert a (T ∪ F) at hu
    change v ∈ insert a (T ∪ F) at hv
    simp only [mem_insert,mem_union] at hu hv
    rcases hu with rfl | hu | hu <;> rcases hv with rfl | hv | hv
    · exact (ne rfl).elim
    · exact fromA (inside hv)
    · exact fromStart hv
    · exact fun e => fromA (inside hu) e.symm
    · exact ind hu hv ne
    · exact fromC (inside hu) hv
    · exact fun e => fromStart hu e.symm
    · exact fun e => fromC (inside hv) hu e.symm
    · exact noF hu hv
  · rw [card_insert_of_notMem fresh,card_union_of_disjoint dis,count]

end ExteriorIndependence

#print axioms ExteriorIndependence.extend_across_contacts
