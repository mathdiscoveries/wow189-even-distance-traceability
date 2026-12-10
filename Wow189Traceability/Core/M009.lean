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

@[expose] public section

namespace Wow189Traceability.Core.M009

/-! Counting the exterior even-distance vertices at an attachment to a longest path. -/
namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Nontrivial α] in
/-- At an outside vertex attached to a longest path, all evenly distant exterior vertices
can be counted in addition to the on-path neighbors and one further path vertex. -/
theorem exterior_even_and_contacts_le
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hattach : ∃ v ∈ p.support, G.Adj z v) :
    ((G.neighborFinset z).filter (· ∈ p.support)).card + 1 +
      (Finset.univ.filter (fun w => w ∉ p.support ∧ Even (G.dist z w))).card ≤ distEven G z := by
  classical
  have hinj := fun j k => @path_getVert_inj _ G _ _ p hp j k
  have hno_consec := fun i (hi : i < p.length) => no_consecutive_contacts G p hp hmax hz hi
  let I : Finset ℕ := (Finset.range (p.length + 1)).filter (fun i => G.Adj z (p.getVert i))
  have hI_card : I.card = ((G.neighborFinset z).filter (· ∈ p.support)).card := by
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset z _).mpr (Finset.mem_filter.mp hi).2, p.getVert_mem_support i⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1)
      have h2 : i₂ ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1)
      exact hinj i₁ i₂ h1 h2 heq
    · intro w hw
      have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp (Finset.mem_filter.mp hw).1
      have hwp : w ∈ p.support := (Finset.mem_filter.mp hw).2
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hwp
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hzw⟩, rfl⟩
  have hI_interior : ∀ i ∈ I, 1 ≤ i ∧ i < p.length := by
    intro i hi
    have hle : i ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
    have hadj : G.Adj z (p.getVert i) := (Finset.mem_filter.mp hi).2
    have hi0 : i ≠ 0 := by
      intro h0; subst h0
      rw [Walk.getVert_zero] at hadj
      exact hz (adj_mem_support_of_longest_left G hp hmax hadj.symm)
    have hil : i ≠ p.length := by
      intro hl; subst hl
      rw [Walk.getVert_length] at hadj
      exact hz (adj_mem_support_of_longest_right G hp hmax hadj.symm)
    omega
  have hdist2_succ : ∀ i ∈ I, G.dist z (p.getVert (i + 1)) = 2 := by
    intro i hi
    have hadj_zi : G.Adj z (p.getVert i) := (Finset.mem_filter.mp hi).2
    have ⟨_, hilt⟩ := hI_interior i hi
    have hadj_step : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hilt
    have hnot_adj : ¬ G.Adj z (p.getVert (i + 1)) := fun h2 => hno_consec i hilt ⟨hadj_zi, h2⟩
    have hne : z ≠ p.getVert (i + 1) := fun heq => hz (heq ▸ Walk.getVert_mem_support p (i + 1))
    have hle2 : G.dist z (p.getVert (i + 1)) ≤ 2 := by
      let w2 : G.Walk z (p.getVert (i + 1)) := Walk.cons hadj_zi (Walk.cons hadj_step Walk.nil)
      simpa [w2] using G.dist_le w2
    have hne0 : G.dist z (p.getVert (i + 1)) ≠ 0 := by
      intro hd0
      exact hne ((G.dist_eq_zero_iff_eq_or_not_reachable).mp hd0 |>.resolve_right (not_not.mpr (h z _)))
    have hne1 : G.dist z (p.getVert (i + 1)) ≠ 1 := fun hd1 =>
      hnot_adj (G.dist_eq_one_iff_adj.mp hd1)
    omega
  have hdist2_pred : ∀ i ∈ I, G.dist z (p.getVert (i - 1)) = 2 := by
    intro i hi
    have hadj_zi : G.Adj z (p.getVert i) := (Finset.mem_filter.mp hi).2
    have ⟨hige1, hilt⟩ := hI_interior i hi
    have hstep_lt : i - 1 < p.length := by omega
    have hstep_eq : i - 1 + 1 = i := by omega
    have hadj_step : G.Adj (p.getVert (i - 1)) (p.getVert i) := by
      simpa [hstep_eq] using p.adj_getVert_succ hstep_lt
    have hnot_adj : ¬ G.Adj z (p.getVert (i - 1)) := fun h1 =>
      hno_consec (i - 1) hstep_lt ⟨h1, by simpa [hstep_eq] using hadj_zi⟩
    have hne : z ≠ p.getVert (i - 1) := fun heq => hz (heq ▸ Walk.getVert_mem_support p (i - 1))
    have hle2 : G.dist z (p.getVert (i - 1)) ≤ 2 := by
      let w2 : G.Walk z (p.getVert (i - 1)) := Walk.cons hadj_zi (Walk.cons hadj_step.symm Walk.nil)
      simpa [w2] using G.dist_le w2
    have hne0 : G.dist z (p.getVert (i - 1)) ≠ 0 := by
      intro hd0
      exact hne ((G.dist_eq_zero_iff_eq_or_not_reachable).mp hd0 |>.resolve_right (not_not.mpr (h z _)))
    have hne1 : G.dist z (p.getVert (i - 1)) ≠ 1 := fun hd1 =>
      hnot_adj (G.dist_eq_one_iff_adj.mp hd1)
    omega
  have hI_ne : I.Nonempty := by
    obtain ⟨w,hw,hadj⟩ := hattach
    obtain ⟨i,rfl,hi⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hadj⟩⟩
  let i₀ := I.min' hI_ne
  have hi₀_mem : i₀ ∈ I := Finset.min'_mem I hI_ne
  have hi₀_int := hI_interior i₀ hi₀_mem
  let Aplus : Finset α := I.image (fun i => p.getVert (i + 1))
  have hAplus_card : Aplus.card = I.card := by
    apply Finset.card_image_of_injOn
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 := (hI_interior i₁ hi₁).2
    have h2 := (hI_interior i₂ hi₂).2
    have := hinj (i₁ + 1) (i₂ + 1) (by omega) (by omega) heq
    omega
  have hpred_not_Aplus : p.getVert (i₀ - 1) ∉ Aplus := by
    intro hmem
    obtain ⟨j, hjI, hjeq⟩ := Finset.mem_image.mp hmem
    have hj_int := hI_interior j hjI
    have hj_ge : i₀ ≤ j := Finset.min'_le I j hjI
    have := hinj (j + 1) (i₀ - 1) (by omega) (by omega) hjeq
    omega
  let F := insert (p.getVert (i₀-1)) Aplus
  let E := Finset.univ.filter fun w => w ∉ p.support ∧ Even (G.dist z w)
  have hF : ∀ w ∈ F, w ∈ p.support ∧ G.dist z w = 2 := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨p.getVert_mem_support _, hdist2_pred i₀ hi₀_mem⟩
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨p.getVert_mem_support _, hdist2_succ i hi⟩
  have hd : Disjoint F E := Finset.disjoint_left.mpr (fun w hw he =>
    (Finset.mem_filter.mp he).2.1 (hF w hw).1)
  have hsub : F ∪ E ⊆ Finset.univ.filter (fun w => Even (G.dist z w)) := by
    intro w hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hw with hw | hw
    · rw [(hF w hw).2]; exact ⟨1,rfl⟩
    · exact (Finset.mem_filter.mp hw).2.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd, show F.card = Aplus.card + 1 from
    Finset.card_insert_of_notMem hpred_not_Aplus, hAplus_card, hI_card] at hc
  exact hc

/-- At a nonexceptional attachment there are at least as many exterior neighbors as
evenly distant exterior vertices, including the attachment itself. -/
theorem exterior_even_le_exterior_neighbors
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hattach : ∃ v ∈ p.support, G.Adj z v)
    (hdeg : secondSmallestDegree G ≤ G.degree z) :
    (Finset.univ.filter (fun w => w ∉ p.support ∧ Even (G.dist z w))).card ≤
      ((G.neighborFinset z).filter (· ∉ p.support)).card := by
  have hc := exterior_even_and_contacts_le G h p hp hmax hz hattach
  have he := hσ z
  have hn := Finset.card_filter_add_card_filter_not (s := G.neighborFinset z)
    (p := fun w => w ∈ p.support)
  rw [G.card_neighborFinset_eq_degree] at hn
  omega

end WrittenOnTheWallII.GraphConjecture189
