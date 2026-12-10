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

@[expose] public section

namespace Wow189Traceability.Core.M008

/-! The two path flanks at each contact of a uniquely omitted vertex. -/
namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M007.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- Inserting an unused common neighbor of consecutive path vertices extends the path. -/
theorem no_consecutive_contacts (G : SimpleGraph α) {a b z : α} (p : G.Walk a b)
    (hp : p.IsPath) (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) {i : ℕ} (hi : i < p.length) :
    ¬ (G.Adj z (p.getVert i) ∧ G.Adj z (p.getVert (i+1))) := by
  rintro ⟨hx,hy⟩
  let l := p.support.take i
  let r := p.support.drop (i+2)
  let x := p.getVert i
  let y := p.getVert (i+1)
  have h₁ : i < p.support.length := by rw [p.length_support]; omega
  have h₂ : i+1 < p.support.length := by rw [p.length_support]; omega
  have he : l ++ x :: y :: r = p.support := by
    simp only [l,r,x,y, Walk.getVert_eq_support_getElem p (le_of_lt hi),
      Walk.getVert_eq_support_getElem p (Nat.succ_le_of_lt hi)]
    rw [List.getElem_cons_drop h₂, List.getElem_cons_drop h₁, List.take_append_drop]
  have hc := p.isChain_adj_support
  have hn := hp.support_nodup
  rw [← he] at hc hn hz
  let t := l ++ x :: z :: y :: r
  have ht : t.IsChain G.Adj := by
    simp only [List.isChain_append_cons_cons] at hc
    exact List.isChain_append_cons_cons.mpr ⟨hc.1,hx.symm,List.isChain_cons_cons.mpr ⟨hy,hc.2.2⟩⟩
  have htne : t ≠ [] := by simp [t]
  let q := Walk.ofSupport t htne ht
  have hpath : q.IsPath := by
    rw [Walk.isPath_def,Walk.support_ofSupport]
    simp only [t,List.nodup_append,List.nodup_cons,List.mem_cons,List.mem_append] at hn hz ⊢
    grind
  have hlen := congrArg List.length he
  have hmax := hm _ _ q hpath
  simp only [Walk.length_ofSupport,q,t,List.length_append,List.length_cons,Walk.length_support] at hlen hmax
  omega

/-- A vertex omitted alone by a longest path has at least twice its degree
in distinct distance-two vertices. The two flanks of distinct contacts cannot coincide. -/
theorem twice_degree_le_second_of_unique_omission
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support) :
    2 * G.degree z ≤ secondSmallestDegree G := by
  classical
  have hinj := fun j k => @path_getVert_inj _ G _ _ p hp j k
  have hiso := fun w (hw : G.Adj z w) => hall w hw.ne.symm
  have hno_consec := fun i (hi : i < p.length) => no_consecutive_contacts G p hp hmax hz hi
  let I : Finset ℕ := (Finset.range (p.length + 1)).filter (fun i => G.Adj z (p.getVert i))
  have hI_card : I.card = G.degree z := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun i _ => p.getVert i) ?_ ?_ ?_
    · intro i hi
      exact (G.mem_neighborFinset z _).mpr (Finset.mem_filter.mp hi).2
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1)
      have h2 : i₂ ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1)
      exact hinj i₁ i₂ h1 h2 heq
    · intro w hw
      have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp hw
      have hwp : w ∈ p.support := hiso w hzw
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
    exact no_two_step_contacts G h hσ p hp hmax hz hall (by omega)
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
  have hu := hσ z
  unfold distEven at hu
  omega

end WrittenOnTheWallII.GraphConjecture189
