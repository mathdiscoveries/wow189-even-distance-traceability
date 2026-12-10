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

@[expose] public section

namespace Wow189Traceability.Core.M051

/-! Connectivity outside the closed neighborhood of a degree-two omission. -/

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M034.WrittenOnTheWallII.GraphConjecture189

namespace OmissionConnectivity

/-- If a longest path omits a single vertex of degree two, deleting that vertex
and both its contacts leaves a connected graph. -/
theorem connected_away_from_degree_two_omission
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support) (deg : G.degree z = 2) :
    (G.induce {v | v ≠ z ∧ ¬ G.Adj z v}).Connected := by
  classical
  obtain ⟨x,y,xy,ns⟩ := card_eq_two.mp ((G.card_neighborFinset_eq_degree z).trans deg)
  have pair (v) : G.Adj z v ↔ v = x ∨ v = y := by
    rw [← G.mem_neighborFinset,ns]
    simp
  have zx := (pair x).mpr (Or.inl rfl)
  have zy := (pair y).mpr (Or.inr rfl)
  have only := fun v => (pair v).mp
  let S : Set α := {v | v ≠ z ∧ ¬ G.Adj z v}
  let H := G.induce S
  have privateNbr {u v} (zu : G.Adj z u) (two : ∀ w, G.Adj z w → w = u ∨ w = v) :
      ∃ w ∈ S, G.Adj v w := by
    obtain ⟨k,w,zk,kw,wz,zw,uw⟩ := exists_missed_second_neighbor_of_unique_omission
      G h hσ p hp hm hz hall zu
    rcases two k zk with rfl | rfl
    · exact (uw kw).elim
    · exact ⟨w,⟨wz,zw⟩,kw⟩
  obtain ⟨r,rs,xr⟩ := privateNbr zy (fun v hv => (only v hv).symm)
  obtain ⟨s,ss,ys⟩ := privateNbr zx only
  have sn : Nonempty S := ⟨⟨r,rs⟩⟩
  change H.Connected
  constructor
  intro u v
  by_contra unreachable
  let C := univ.filter fun t => ∃ ht : t ∈ S, H.Reachable u ⟨t,ht⟩
  let D := (univ.filter fun t => t ∈ S) \ C
  have cmem {t} : t ∈ C ↔ ∃ ht : t ∈ S, H.Reachable u ⟨t,ht⟩ := by simp [C]
  have dmem {t} : t ∈ D ↔ t ∈ S ∧ t ∉ C := by simp [D]
  have part {w} (hw : w ∈ S) : w ∈ C ∨ w ∈ D := by
    by_cases wC : w ∈ C
    · exact Or.inl wC
    · exact Or.inr (dmem.mpr ⟨hw,wC⟩)
  have split : Disjoint C D := disjoint_left.mpr fun w wc wd => (dmem.mp wd).2 wc
  have away {w} (hw : w ∈ C ∪ D) : w ∈ S := by
    rcases mem_union.mp hw with wc | wd
    · obtain ⟨hS,_⟩ := cmem.mp wc
      exact hS
    · exact (dmem.mp wd).1
  have cross w (wc : w ∈ C) t (td : t ∈ D) (wt : G.Adj w t) : False := by
    obtain ⟨hw,uw⟩ := cmem.mp wc
    obtain ⟨ht,out⟩ := dmem.mp td
    have edge : H.Adj ⟨w,hw⟩ ⟨t,ht⟩ := wt
    exact out (cmem.mpr ⟨ht,uw.trans edge.reachable⟩)
  have cov w : w = z ∨ w = x ∨ w = y ∨ w ∈ C ∨ w ∈ D := by
    by_cases wz : w = z
    · exact Or.inl wz
    by_cases zw : G.Adj z w
    · rcases only w zw with rfl | rfl <;> simp
    exact Or.inr (Or.inr (Or.inr (part ⟨wz,zw⟩)))
  let hits (T : Finset α) (t : α) := ∃ v ∈ T, G.Adj t v
  have meets {T U : Finset α} (non : T.Nonempty) (inside : ∀ w ∈ T, w ∈ S)
      (outside : ∀ w ∈ S, w ∉ T → w ∈ U)
      (noEdge : ∀ w ∈ T, ∀ t ∈ U, ¬ G.Adj w t) : hits T x ∨ hits T y := by
    obtain ⟨w,hw⟩ := non
    have zn : z ∉ T := fun hz => (inside z hz).1 rfl
    obtain ⟨i,j,hi,hj,ij⟩ := exists_adj_mem_notMem_of_connected G h T.toList
      (Finset.mem_toList.mpr hw) (by simpa using zn)
    have it := Finset.mem_toList.mp hi
    have jt : j ∉ T := fun he => hj (Finset.mem_toList.mpr he)
    by_cases zj : G.Adj z j
    · rcases only j zj with rfl | rfl
      · exact Or.inl ⟨i,it,ij.symm⟩
      · exact Or.inr ⟨i,it,ij.symm⟩
    have jz : j ≠ z := fun eq => (inside i it).2 (eq ▸ ij.symm)
    exact (noEdge i it j (outside j ⟨jz,zj⟩ jt) ij).elim
  have uc : u.val ∈ C := cmem.mpr ⟨u.property,.rfl⟩
  have vd : v.val ∈ D := dmem.mpr ⟨v.property,fun hc => by
    obtain ⟨_,reach⟩ := cmem.mp hc
    exact unreachable reach⟩
  have cHits := meets ⟨u.val,uc⟩ (fun w hw => away (mem_union_left D hw))
    (fun w ws wc => (part ws).resolve_left wc) cross
  have dHits := meets ⟨v.val,vd⟩ (fun w hw => away (mem_union_right C hw))
    (fun w ws wd => (part ws).resolve_right wd) (fun w hw t ht e => cross t ht w hw e.symm)
  have xHits : hits C x ∨ hits D x := (part rs).imp (fun hr => ⟨r,hr,xr⟩) (fun hr => ⟨r,hr,xr⟩)
  have yHits : hits C y ∨ hits D y := (part ss).imp (fun hs => ⟨s,hs,ys⟩) (fun hs => ⟨s,hs,ys⟩)
  have matchSides : (hits C x ∧ hits D y) ∨ (hits C y ∧ hits D x)  := by
    by_cases cx : hits C x
    · by_cases dy : hits D y
      · exact Or.inl ⟨cx,dy⟩
      · exact Or.inr ⟨yHits.resolve_right dy,dHits.resolve_right dy⟩
    · exact Or.inr ⟨cHits.resolve_left cx,xHits.resolve_left cx⟩
  rcases matchSides with ⟨cx,dy⟩ | ⟨cy,dx⟩
  · exact _root_.Wow189Traceability.Core.M049.TwoContactPaths.no_separated_sides_of_degree_two_omission G h hσ p hp hm hz hall xy zx zy only C D split cov (fun _ => away) cross cx dy
  · exact _root_.Wow189Traceability.Core.M049.TwoContactPaths.no_separated_sides_of_degree_two_omission G h hσ p hp hm hz hall xy.symm zy zx (fun w hw => (only w hw).symm)
      C D split (fun w => (cov w).imp_right fun e => by
        rcases e with eq | eq | tail
        · exact Or.inr (Or.inl eq)
        · exact Or.inl eq
        · exact Or.inr (Or.inr tail)) (fun _ => away) cross cy dx

end OmissionConnectivity
