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

@[expose] public section

namespace Wow189Traceability.Core.M011

/-! Degree constraints when a longest path omits two vertices. -/
namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

open _root_.Wow189Traceability.Core.M010.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
omit [Nontrivial α] in
/-- When contacts are never two path edges apart, they have two distinct flanks apiece. -/
theorem twice_contacts_add_one_le_distEven
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support)
    (hgap : ∀ {i : ℕ}, i+2 ≤ p.length → G.Adj z (p.getVert i) →
      G.Adj z (p.getVert (i+2)) → False) :
    2 * ((G.neighborFinset z).filter (· ∈ p.support)).card + 1 ≤ distEven G z := by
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
  let P := I.image (fun i => p.getVert (i+1))
  let M := I.image (fun i => p.getVert (i-1))
  have hPc : P.card = I.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    have := (hI_interior i hi).2
    have := (hI_interior j hj).2
    have := hinj (i+1) (j+1) (by omega) (by omega) eq
    omega
  have hMc : M.card = I.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj eq
    obtain ⟨_, _⟩ := hI_interior i hi
    obtain ⟨_, _⟩ := hI_interior j hj
    have := hinj (i-1) (j-1) (by omega) (by omega) eq
    omega
  have hPM : Disjoint P M := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hw
    obtain ⟨_,hiL⟩ := hI_interior i hi
    obtain ⟨hj0,hjL⟩ := hI_interior j hj
    have hij := hinj (j-1) (i+1) (by omega) (by omega) eq
    have hji : j = i+2 := by omega
    subst j
    exact hgap (by omega)
      (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have htwo : ∀ v ∈ P ∪ M, G.dist z v = 2 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact hdist2_succ i hi
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      exact hdist2_pred i hi
  have hnot : z ∉ P ∪ M := fun hz' => by simpa using htwo z hz'
  have sub : insert z (P ∪ M) ⊆ Finset.univ.filter (fun v => Even (G.dist z v)) := by
    intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hv with rfl | hv
    · simp
    · rw [htwo v hv]; exact ⟨1,rfl⟩
  have hc := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hPM,
    hPc,hMc,hI_card] at hc
  unfold distEven
  omega

/-- A longest path omitting only the ends of an edge forces twice the exterior
endpoint degree to be at most the second-smallest degree plus two. -/
theorem twice_degree_le_second_add_two_of_pair
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    (hall : ∀ v, v ≠ z → v ≠ w → v ∈ p.support) :
    2 * G.degree z ≤ secondSmallestDegree G + 2 := by
  classical
  have hcnt := twice_contacts_add_one_le_distEven G h p hp hm hz
    (fun hi hx hy => no_two_step_contacts_of_two_omissions G h hσ p hp hm hz hw hzw hall hi hx hy)
  have hout : (G.neighborFinset z).filter (· ∉ p.support) = {w} := by
    ext v
    simp only [Finset.mem_filter,SimpleGraph.mem_neighborFinset,Finset.mem_singleton]
    constructor
    · rintro ⟨hv,hvp⟩
      exact Classical.byContradiction (fun hn => hvp (hall v hv.ne.symm hn))
    · rintro rfl
      exact ⟨hzw,hw⟩
  have hn := Finset.card_filter_add_card_filter_not (s := G.neighborFinset z)
    (p := fun v => v ∈ p.support)
  rw [hout,Finset.card_singleton,G.card_neighborFinset_eq_degree] at hn
  have hu := hσ z
  omega

/-- If a longest path omits exactly two vertices, the second-smallest degree is at most two. -/
theorem second_le_two_of_two_omissions
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hne : z ≠ w)
    (hall : ∀ v, v ≠ z → v ≠ w → v ∈ p.support) :
    secondSmallestDegree G ≤ 2 := by
  have hmaxdeg := secondSmallestDegree_le_max_degree G hne
  by_cases hadj : G.Adj z w
  · have hz' := twice_degree_le_second_add_two_of_pair G h hσ p hp hm hz hw hadj hall
    have hw' := twice_degree_le_second_add_two_of_pair G h hσ p hp hm hw hz hadj.symm
      (fun v hvw hvz => hall v hvz hvw)
    omega
  · have h₁ := _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189.distEven_ge_degree_add_two_of_isolated_outside_longest_path G h p hp hm z hz
      (fun v hv => hall v hv.ne.symm (fun e => hadj (e ▸ hv)))
    have h₂ := _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189.distEven_ge_degree_add_two_of_isolated_outside_longest_path G h p hp hm w hw
      (fun v hv => hall v (fun e => hadj (e ▸ hv.symm)) hv.ne.symm)
    have := hσ z
    have := hσ w
    omega

end WrittenOnTheWallII.GraphConjecture189
