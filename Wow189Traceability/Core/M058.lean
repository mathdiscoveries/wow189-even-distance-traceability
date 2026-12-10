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

@[expose] public section

namespace Wow189Traceability.Core.M058

/-! Contact spacing imposed by detours through an exterior clique. -/

namespace ExteriorCliquePacking
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M052.ExteriorDepth

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Traverse the entire exterior clique between two prescribed distinct contacts. -/
theorem clique_traversal (G : SimpleGraph α) (C : Finset α)
    (clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    {x y : α} (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y) :
    ∃ q : G.Walk x y, q.IsPath ∧ (∀ v ∈ q.support, v ∈ C) ∧ q.length + 1 = C.card := by
  classical
  let M := (C.erase x).erase y
  let L := x :: (M.toList ++ [y])
  have inside : ∀ v ∈ L, v ∈ C := by
    intro v hv
    simp only [L,List.mem_cons,List.mem_append,Finset.mem_toList,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | hv | rfl
    · exact hx
    · exact mem_of_mem_erase (mem_of_mem_erase hv)
    · exact hy
  have nodup : L.Nodup := by
    simp [L,M,List.nodup_append,ne,Finset.nodup_toList]
    exact fun _ h _ _ => h
  have chain : L.IsChain G.Adj := by
    apply List.isChain_iff_getElem.mpr
    intro i hi
    apply clique _ (inside _ (List.getElem_mem _)) _ (inside _ (List.getElem_mem _))
    intro eq
    have := (List.nodup_iff_injective_getElem.mp nodup)
      (a₁ := ⟨i,by omega⟩) (a₂ := ⟨i+1,by omega⟩) eq
    have : i = i + 1 := congrArg Fin.val this
    omega
  let q := Walk.ofSupport L (by simp [L]) chain
  have first : L.head (by simp [L]) = x := rfl
  have last : L.getLast (by simp [L]) = y := by simp [L]
  have path : q.IsPath := by simpa [q,Walk.isPath_def] using nodup
  have stay : ∀ v ∈ q.support, v ∈ C := by simpa [q] using inside
  have order : q.length + 1 = C.card := by
    have ymem : y ∈ C.erase x := mem_erase.mpr ⟨ne.symm,hy⟩
    have pos := card_pos.mpr (show C.Nonempty from ⟨x,hx⟩)
    have pos' := card_pos.mpr (show (C.erase x).Nonempty from ⟨y,ymem⟩)
    simp only [q,Walk.length_ofSupport,L,List.length_cons,List.length_append,
      List.length_nil,Finset.length_toList,M,card_erase_of_mem ymem,card_erase_of_mem hx]
    rw [card_erase_of_mem hx] at pos'
    omega
  rw [← last]
  exact ⟨q,path,stay,order⟩

/-- An ordered family of contacts shared by both ends of a spanning exterior
detour requires one full clique length on each end and between consecutive contacts. -/
theorem packed_contacts (G : SimpleGraph α) {a b x y : α} (p : G.Walk a b)
    (hp : p.IsPath) (hm : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (C : Finset α) (out : ∀ v ∈ C, v ∉ p.support)
    (clique : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → G.Adj u v)
    (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y)
    (gap : ∀ (u v : α) (q : G.Walk u v), q.IsPath → (∀ t ∈ q.support, t ∈ C) →
      ∀ {i j : ℕ}, i < j → j ≤ p.length → G.Adj (p.getVert i) u → G.Adj v (p.getVert j) →
      i + q.length + 2 ≤ j)
    {m : ℕ} (s : Fin (m+1) → ℕ) (inc : StrictMono s)
    (onpath : ∀ i, s i ≤ p.length)
    (contacts : ∀ i, G.Adj x (p.getVert (s i)) ∧ G.Adj y (p.getVert (s i))) :
    2*C.card + m*(C.card+1) ≤ p.length := by
  obtain ⟨q,path,stay,order⟩ := clique_traversal G C clique hx hy ne
  have margin (i) := rooted_exterior_path_margins G p hp hm q path
    (fun v hv => out v (stay v hv)) (onpath i) (contacts i).1
  have pack (k : ℕ) (hk : k ≤ m) : C.card + k*(C.card+1) ≤ s ⟨k,by omega⟩ := by
    induction k with
    | zero => simpa [← order] using (margin ⟨0,by omega⟩).1
    | succ k ih =>
      let i : Fin (m+1) := ⟨k,by omega⟩
      let j : Fin (m+1) := ⟨k+1,by omega⟩
      have step := gap x y q path stay (inc (show i < j from Nat.lt_succ_self k))
        (onpath j) (contacts i).1.symm (contacts j).2
      have prev := ih (by omega)
      dsimp [i,j] at step
      rw [Nat.succ_mul]
      omega
  have left := pack m le_rfl
  have right := (margin ⟨m,by omega⟩).2
  omega

end ExteriorCliquePacking
