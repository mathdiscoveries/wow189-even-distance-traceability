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

@[expose] public section

namespace Wow189Traceability.Core.M014

/-! The attachment of an isolated exterior edge to a longest path. -/
namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M010.WrittenOnTheWallII.GraphConjecture189
omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- An exterior edge cannot bridge a two-edge subpath either. -/
theorem no_exterior_edge_skip (G : SimpleGraph α) {a b z w : α} (p : G.Walk a b)
    (hp : p.IsPath) (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    {i : ℕ} (hi : i+2 ≤ p.length)
    (hx : G.Adj z (p.getVert i)) (hy : G.Adj w (p.getVert (i+2))) : False := by
  classical
  let l := p.support.take i
  let r := p.support.drop (i+3)
  let x := p.getVert i
  let v := p.getVert (i+1)
  let y := p.getVert (i+2)
  have h₁ : i < p.support.length := by rw [p.length_support]; omega
  have h₂ : i+1 < p.support.length := by rw [p.length_support]; omega
  have h₃ : i+2 < p.support.length := by rw [p.length_support]; omega
  have he : l ++ x :: v :: y :: r = p.support := by
    simp only [l,r,x,v,y, Walk.getVert_eq_support_getElem p (by omega : i ≤ p.length),
      Walk.getVert_eq_support_getElem p (by omega : i+1 ≤ p.length),
      Walk.getVert_eq_support_getElem p hi]
    rw [List.getElem_cons_drop h₃,List.getElem_cons_drop h₂,List.getElem_cons_drop h₁,
      List.take_append_drop]
  have hc := p.isChain_adj_support
  have hn := hp.support_nodup
  rw [← he] at hc hn hz hw
  let t := l ++ x :: z :: w :: y :: r
  have ht : t.IsChain G.Adj := by
    simp only [List.isChain_append_cons_cons,List.isChain_cons_cons] at hc
    exact List.isChain_append_cons_cons.mpr
      ⟨hc.1,hx.symm,List.isChain_cons_cons.mpr ⟨hzw,List.isChain_cons_cons.mpr ⟨hy,hc.2.2.2⟩⟩⟩
  have htne : t ≠ [] := by simp [t]
  let q := Walk.ofSupport t htne ht
  have hn' : t.Nodup := by
    simp only [t,List.nodup_append,List.nodup_cons,List.mem_cons,List.mem_append] at hn hz hw ⊢
    have := hzw.ne
    grind
  have hq : q.IsPath := by rw [Walk.isPath_def,Walk.support_ofSupport]; exact hn'
  have hlen := congrArg List.length he
  have H := hm _ _ q hq
  simp only [q,Walk.length_ofSupport,t,List.length_append,List.length_cons,
    Walk.length_support] at hlen H
  omega

omit [Nontrivial α] in
/-- Distinct contacts of the endpoints of an omitted edge give a second extra
even-distance witness beyond the successors at the first endpoint. -/
theorem contacts_and_exterior_even_le_of_ordered_edge
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hzi : G.Adj z (p.getVert i)) (hwj : G.Adj w (p.getVert j)) :
    ((G.neighborFinset z).filter (· ∈ p.support)).card + 2 +
      (Finset.univ.filter (fun v => v ∉ p.support ∧ Even (G.dist z v))).card ≤ distEven G z := by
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
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hzi⟩⟩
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
  have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hzi⟩
  have hmin : i₀ ≤ i := Finset.min'_le I i hiI
  let F := insert (p.getVert (i₀-1)) Aplus
  have hFlank : ∀ t ∈ F, t ∈ p.support ∧ G.dist z t = 2 := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨p.getVert_mem_support _,hdist2_pred _ hi₀_mem⟩
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ht
      exact ⟨p.getVert_mem_support _, hdist2_succ k hk⟩
  have extra : ∃ t ∈ p.support, t ∉ F ∧ Even (G.dist z t) := by
    by_cases hcontact : G.Adj z (p.getVert j)
    · have hjI : j ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hcontact⟩
      refine ⟨p.getVert (j-1),p.getVert_mem_support _,?_,by rw [hdist2_pred _ hjI]; exact ⟨1,rfl⟩⟩
      intro ht
      rcases Finset.mem_insert.mp ht with e | ht
      · have := hinj (j-1) (i₀-1) (by omega) (by omega) e
        omega
      · obtain ⟨k,hk,e⟩ := Finset.mem_image.mp ht
        obtain ⟨_,hkL⟩ := hI_interior k hk
        have he := hinj (k+1) (j-1) (by omega) (by omega) e
        have hjk : j = k+2 := by omega
        subst j
        exact no_exterior_edge_skip G p hp hmax hz hw hzw hj (Finset.mem_filter.mp hk).2 hwj
    · refine ⟨p.getVert j,p.getVert_mem_support _,?_,?_⟩
      · intro ht
        rcases Finset.mem_insert.mp ht with e | ht
        · have := hinj j (i₀-1) hj (by omega) e
          omega
        · obtain ⟨k,hk,e⟩ := Finset.mem_image.mp ht
          have hkL := (hI_interior k hk).2
          have he := hinj (k+1) j (by omega) hj e
          subst j
          exact no_exterior_edge_bridge G p hp hmax hz hw hzw hkL
            ⟨(Finset.mem_filter.mp hk).2,hwj⟩
      · exact _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189.even_of_two_step_nonedge
          G hzw hwj (fun e => hz (e ▸ p.getVert_mem_support j)) hcontact
  obtain ⟨t,htp,ht,hev⟩ := extra
  let D := Finset.univ.filter (fun v => v ∉ p.support ∧ Even (G.dist z v))
  have hd : Disjoint (insert t F) D := by
    rw [Finset.disjoint_left]
    intro v hv hD
    have hn := (Finset.mem_filter.mp hD).2.1
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hn htp
    · exact hn (hFlank _ hv).1
  have hsub : (insert t F) ∪ D ⊆ Finset.univ.filter (fun q => Even (G.dist z q)) := by
    intro q hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hq with hq | hq
    · rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hev
      · rw [(hFlank q hq).2]; exact ⟨1,rfl⟩
    · exact (Finset.mem_filter.mp hq).2.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,Finset.card_insert_of_notMem ht,
    show F.card = Aplus.card + 1 from Finset.card_insert_of_notMem hpred_not_Aplus,
    hAplus_card,hI_card] at hc
  exact hc

omit [Nontrivial α] in
/-- Distinct contacts of the endpoints of an omitted edge give a second extra
even-distance witness beyond the successors at the first endpoint. -/
theorem contacts_add_three_le_distEven_of_ordered_edge
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hzi : G.Adj z (p.getVert i)) (hwj : G.Adj w (p.getVert j)) :
    ((G.neighborFinset z).filter (· ∈ p.support)).card + 3 ≤ distEven G z := by
  have H := contacts_and_exterior_even_le_of_ordered_edge G h p hp hmax hz hw hzw hij hj hzi hwj
  have pos : 0 < (Finset.univ.filter (fun v => v ∉ p.support ∧ Even (G.dist z v))).card :=
    Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz,by simp⟩⟩
  omega

/-- An isolated edge of the exterior cannot attach to two distinct path vertices
through its two endpoints. Other exterior components are arbitrary. -/
theorem no_two_attachments_of_isolated_edge
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    {a b z w : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hw : w ∉ p.support) (hzw : G.Adj z w)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hzi : G.Adj z (p.getVert i)) (hwj : G.Adj w (p.getVert j))
    (hzout : ∀ t, G.Adj z t → t ∉ p.support → t = w)
    (hwout : ∀ t, G.Adj w t → t ∉ p.support → t = z) : False := by
  classical
  have hlow : ∀ {u t : α}, (∀ v, G.Adj u v → v ∉ p.support → v = t) →
      ((G.neighborFinset u).filter (· ∈ p.support)).card + 3 ≤ distEven G u →
      G.degree u < secondSmallestDegree G := by
    intro u t hout HE
    have sub : (G.neighborFinset u).filter (· ∉ p.support) ⊆ {t} := by
      intro v hv
      exact Finset.mem_singleton.mpr (hout _ ((G.mem_neighborFinset _ _).mp
        (Finset.mem_filter.mp hv).1) (Finset.mem_filter.mp hv).2)
    have hc := Finset.card_le_card sub
    rw [Finset.card_singleton] at hc
    have H := Finset.card_filter_add_card_filter_not (s := G.neighborFinset u)
      (p := fun v => v ∈ p.support)
    rw [G.card_neighborFinset_eq_degree] at H
    have := hσ u
    omega
  have hzdeg := hlow hzout (contacts_add_three_le_distEven_of_ordered_edge
    G h p hp hm hz hw hzw hij hj hzi hwj)
  have hrm : ∀ (c d : α) (q : G.Walk c d), q.IsPath → q.length ≤ p.reverse.length :=
    fun c d q hq => by simpa using hm c d q hq
  have hri : G.Adj w (p.reverse.getVert (p.length-j)) := by
    rw [Walk.getVert_reverse, show p.length-(p.length-j)=j by omega]; exact hwj
  have hrj : G.Adj z (p.reverse.getVert (p.length-i)) := by
    rw [Walk.getVert_reverse, show p.length-(p.length-i)=i by omega]; exact hzi
  have hwr := contacts_add_three_le_distEven_of_ordered_edge G h p.reverse hp.reverse hrm
    (by simpa using hw) (by simpa using hz) hzw.symm
    (show p.length-j < p.length-i by omega) (by simp) hri hrj
  have hwdeg := hlow hwout (by simpa using hwr)
  have := secondSmallestDegree_le_max_degree G hzw.ne
  omega

/-- No two-vertex off-path component can attach to two distinct vertices of a longest path. -/
theorem no_two_attached_off_path_component_of_card_two
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (C : Finset α) (hcard : C.card = 2)
    (hout : ∀ x ∈ C, x ∉ p.support)
    (hclosed : ∀ x ∈ C, ∀ y : α, G.Adj x y → y ∉ p.support → y ∈ C)
    {z w : α} (hz : z ∈ C) (hw : w ∈ C) (hne : z ≠ w)
    (hreach : (G.induce {v : α | v ∉ p.support}).Reachable
        ⟨z,hout z hz⟩ ⟨w,hout w hw⟩)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hzi : G.Adj z (p.getVert i)) (hwj : G.Adj w (p.getVert j)) : False := by
  classical
  have hc : C = {z,w} := by
    symm
    apply Finset.eq_of_subset_of_card_le _ (by simp [hcard,hne])
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hz
    · simpa only [Finset.mem_singleton.mp hy] using hw
  have hon : ∀ {u v}, u ∈ C → G.Adj u v → v ∉ p.support → v ∈ ({z,w} : Finset α) :=
    fun hu huv hv => hc ▸ hclosed _ hu _ huv hv
  have hzc : ∀ t, G.Adj z t → t ∉ p.support → t = w := by
    intro t ht ht'
    have H := hon hz ht ht'
    simpa [ht.ne.symm] using H
  have hwc : ∀ t, G.Adj w t → t ∉ p.support → t = z := by
    intro t ht ht'
    have H := hon hw ht ht'
    simpa [ht.ne.symm] using H
  obtain ⟨q⟩ := hreach
  have first : ∀ {c d : {v : α // v ∉ p.support}},
      (G.induce {v : α | v ∉ p.support}).Walk c d → c ≠ d →
      ∃ t : {v : α // v ∉ p.support}, G.Adj c.val t.val := by
    intro c d r hn
    cases r with
    | nil => exact (hn rfl).elim
    | @cons _ t _ hct _ => exact ⟨t,hct⟩
  obtain ⟨t,ht⟩ := first q (fun e => hne (congrArg Subtype.val e))
  have hzw : G.Adj z w := (hzc t ht t.property) ▸ ht
  exact no_two_attachments_of_isolated_edge G h (distEven_le_of_max_le G hσ)
    p hp hm (hout z hz) (hout w hw) hzw hij hj hzi hwj hzc hwc

end WrittenOnTheWallII.GraphConjecture189
