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

@[expose] public section

namespace Wow189Traceability.Core.M053

/-! Additional even-distance witnesses supplied by the contacts of an exterior neighbor. -/

namespace ExteriorContactBudget

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For a spaced exterior root, count both flanks of every contact, and also every
path contact reached through one exterior neighbor but not adjacent to the root. -/
theorem flank_and_new_contacts (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b r : α} (p : G.Walk a b) (hp : p.IsPath) (C : Finset α)
    (hr : r ∈ C) (out : r ∉ p.support)
    (interior : ∀ i ≤ p.length, G.Adj r (p.getVert i) → 1 ≤ i ∧ i < p.length)
    (gap : ∀ i, i+2 ≤ p.length → G.Adj r (p.getVert i) → ¬ G.Adj r (p.getVert (i+2)))
    (succ : ∀ y ∈ C, ∀ {i}, i+1 ≤ p.length → G.Adj r (p.getVert i) →
      ¬ G.Adj y (p.getVert (i+1)))
    (pred : ∀ y ∈ C, ∀ {i}, 1 ≤ i → i ≤ p.length → G.Adj r (p.getVert i) →
      ¬ G.Adj y (p.getVert (i-1))) :
    2 * ((G.neighborFinset r).filter (· ∈ p.support)).card + 1 +
      (p.support.toFinset.filter fun t => ¬ G.Adj r t ∧ ∃ y ∈ C, G.Adj r y ∧ G.Adj y t).card
      ≤ G.distEven r := by
  classical
  let I := (range (p.length+1)).filter fun i => G.Adj r (p.getVert i)
  let F (b : Bool) (i : ℕ) := if b then i+1 else i-1
  let flank := fun z : Bool × ℕ => p.getVert (F z.1 z.2)
  let L := (univ ×ˢ I).image flank
  let T := p.support.toFinset.filter fun t => ¬ G.Adj r t ∧ ∃ y ∈ C, G.Adj r y ∧ G.Adj y t
  have idx {i} (hi : i ∈ I) : 1 ≤ i ∧ i < p.length ∧ G.Adj r (p.getVert i) := by
    obtain ⟨le,adj⟩ := mem_filter.mp hi
    have h := interior i (by have := mem_range.mp le; omega) adj
    exact ⟨h.1,h.2,adj⟩
  have ic : I.card = ((G.neighborFinset r).filter (· ∈ p.support)).card := by
    apply card_bij (fun i _ => p.getVert i)
    · exact fun i hi => mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr (idx hi).2.2,p.getVert_mem_support _⟩
    · exact fun i hi j hj eq => path_getVert_inj G hp (idx hi).2.1.le (idx hj).2.1.le eq
    · intro t ht
      obtain ⟨adj,mem⟩ := mem_filter.mp ht
      obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp mem
      exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),(G.mem_neighborFinset _ _).mp adj⟩,rfl⟩
  have fin (b : Bool) {i} (hi : i ∈ I) : F b i ≤ p.length := by
    have := idx hi
    cases b <;> simp [F] <;> omega
  have lc : L.card = 2 * I.card := by
    change ((univ ×ˢ I).image flank).card = _
    rw [card_image_of_injOn,card_product]
    · simp
    · rintro ⟨b,i⟩ hi ⟨c,j⟩ hj eq
      have mi := (mem_product.mp hi).2
      have mj := (mem_product.mp hj).2
      have ei := idx mi
      have ej := idx mj
      have same := path_getVert_inj G hp (fin b mi) (fin c mj) eq
      have noij : j ≠ i+2 := by rintro rfl; exact gap i (by omega) ei.2.2 ej.2.2
      have noji : i ≠ j+2 := by rintro rfl; exact gap j (by omega) ej.2.2 ei.2.2
      have pi := ei.1
      have pj := ej.1
      cases b <;> cases c <;> simp only [F,Bool.false_eq_true,if_false,if_true] at same
      · exact Prod.ext rfl (by omega)
      · exfalso; apply noji; omega
      · exfalso; apply noij; omega
      · exact Prod.ext rfl (by omega)
  have flank_data {t} (ht : t ∈ L) :
      t ∈ p.support ∧ Even (G.dist r t) ∧ ∀ y ∈ C, ¬G.Adj y t := by
    obtain ⟨⟨b,i⟩,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨pos,lt,adj⟩ := idx (mem_product.mp hi).2
    have nn : ∀ y ∈ C, ¬G.Adj y (p.getVert (F b i)) := by
      cases b
      · exact fun y hy => pred y hy pos lt.le adj
      · exact fun y hy => succ y hy lt adj
    have step : G.Adj (p.getVert i) (p.getVert (F b i)) := by
      cases b
      · have e : i-1+1=i := by omega
        simpa [F,e] using (p.adj_getVert_succ (show i-1<p.length by omega)).symm
      · exact p.adj_getVert_succ lt
    have mem := p.getVert_mem_support (F b i)
    exact ⟨mem,even_of_two_step_nonedge G adj step (fun e => out (e ▸ mem)) (nn r hr),nn⟩
  have dis : Disjoint L T := by
    refine disjoint_left.mpr ?_
    intro t ht hs
    obtain ⟨y,hy,_,yt⟩ := (mem_filter.mp hs).2.2
    exact (flank_data ht).2.2 y hy yt
  have fresh : r ∉ L ∪ T := by
    intro h
    rcases mem_union.mp h with h | h
    · exact out (flank_data h).1
    · exact out (List.mem_toFinset.mp (mem_filter.mp h).1)
  have sub : insert r (L ∪ T) ⊆ univ.filter (fun t => Even (G.dist r t)) := by
    intro t ht
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp ht with rfl | ht
    · simp
    rcases mem_union.mp ht with h | h
    · exact (flank_data h).2.1
    obtain ⟨mem,na,⟨y,_,ry,yt⟩⟩ := mem_filter.mp h
    exact even_of_two_step_nonedge G ry yt (fun e => out (e ▸ List.mem_toFinset.mp mem)) na
  have count := card_le_card sub
  rw [card_insert_of_notMem fresh,card_union_of_disjoint dis,lc,ic] at count
  change _ ≤ (univ.filter (fun t => Even (G.dist r t))).card
  dsimp only [T] at count
  omega


/-- At saturation, all contacts belonging to a neighbor of the root in the
exterior component also belong to the root. -/
theorem inherits_contacts_at_saturation (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b r : α} (p : G.Walk a b) (hp : p.IsPath) (C : Finset α)
    (hr : r ∈ C) (out : r ∉ p.support)
    (interior : ∀ i ≤ p.length, G.Adj r (p.getVert i) → 1 ≤ i ∧ i < p.length)
    (gap : ∀ i, i+2 ≤ p.length → G.Adj r (p.getVert i) → ¬ G.Adj r (p.getVert (i+2)))
    (succ : ∀ y ∈ C, ∀ {i}, i+1 ≤ p.length → G.Adj r (p.getVert i) →
      ¬ G.Adj y (p.getVert (i+1)))
    (pred : ∀ y ∈ C, ∀ {i}, 1 ≤ i → i ≤ p.length → G.Adj r (p.getVert i) →
      ¬ G.Adj y (p.getVert (i-1)))
    (limit : G.distEven r ≤ 1 + 2 * ((G.neighborFinset r).filter (· ∈ p.support)).card)
    {y t : α} (hy : y ∈ C) (ry : G.Adj r y) (ht : t ∈ p.support) (yt : G.Adj y t) :
    G.Adj r t := by
  classical
  by_contra nonedge
  have lower := flank_and_new_contacts G p hp C hr out interior gap succ pred
  let T := p.support.toFinset.filter fun t => ¬ G.Adj r t ∧ ∃ y ∈ C, G.Adj r y ∧ G.Adj y t
  have here : t ∈ T := mem_filter.mpr ⟨List.mem_toFinset.mpr ht,nonedge,y,hy,ry,yt⟩
  have pos := card_pos.mpr (show T.Nonempty from ⟨t,here⟩)
  dsimp only [T] at pos
  omega

end ExteriorContactBudget
