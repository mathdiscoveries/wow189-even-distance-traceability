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

@[expose] public section

namespace Wow189Traceability.Core.M017

/-! Excluding any single-attachment off-path component of a longest path. -/
namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M002.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma not_reachable_across_single_attachment
    (G : SimpleGraph α) (C : Finset α) (s : α)
    (hsep : ∀ x ∈ C, ∀ y : α, G.Adj x y → y ∈ C ∨ y = s)
    {x w : α} (hx : x ∈ C) (hw_not_C : w ∉ C) (hxs : x ≠ s) (hws : w ≠ s) :
    ¬ (G.induce {v : α | v ≠ s}).Reachable ⟨x, hxs⟩ ⟨w, hws⟩ := by
  intro ⟨q⟩
  have hstay : ∀ {u v : {v : α // v ≠ s}} (q : (G.induce {v : α | v ≠ s}).Walk u v),
      u.1 ∈ C → v.1 ∈ C := by
    intro u v q
    induction q with
    | nil => exact id
    | @cons a b c hab _ ih =>
      intro ha
      have hbc : b.1 ∈ C ∨ b.1 = s := hsep a.1 ha b.1 hab
      exact ih (hbc.resolve_right b.2)
  exact hw_not_C (hstay q hx)

private lemma exists_longest_path_in_set
    (G : SimpleGraph α) (C : Finset α) (z : α) (hz : z ∈ C) :
    ∃ (w : α) (r : G.Walk z w),
      r.IsPath ∧ (∀ v ∈ r.support, v ∈ C) ∧
      ∀ (x : α), x ∈ C → G.Adj w x → x ∈ r.support := by
  classical
  let P : ℕ → Prop := fun k =>
    ∃ (w : α) (r : G.Walk z w), r.IsPath ∧ (∀ v ∈ r.support, v ∈ C) ∧ r.length = k
  let S : Finset ℕ := (Finset.range (Fintype.card α)).filter P
  have h0 : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr Fintype.card_pos, ?_⟩
    refine ⟨z, Walk.nil, Walk.IsPath.nil, ?_, rfl⟩
    intro v hv
    simp only [Walk.support_nil, List.mem_singleton] at hv
    exact hv ▸ hz
  obtain ⟨k, hkS, hkmax⟩ := S.exists_max_image id ⟨0, h0⟩
  obtain ⟨w, r, hr, hrC, hrlen⟩ := (Finset.mem_filter.mp hkS).2
  refine ⟨w, r, hr, hrC, ?_⟩
  intro x hxC hwx
  by_contra hx_not
  have hpath' : (r.concat hwx).IsPath := hr.concat hx_not hwx
  have hlen_lt : (r.concat hwx).length < Fintype.card α := isPath_length_lt_card G hpath'
  have hmem' : (r.concat hwx).length ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlen_lt, ?_⟩
    refine ⟨x, r.concat hwx, hpath', ?_, rfl⟩
    intro v hv
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hrC v hv
    · exact hxC
  have hle := hkmax _ hmem'
  simp only [id_eq, Walk.length_concat] at hle
  omega

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isChain_append_of_adj {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hjoin : ∀ a b, l₁.getLast? = some a → l₂.head? = some b → R a b) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons y ys =>
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
        exact ⟨hjoin x y rfl rfl, h₂⟩
    | cons x' xs' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h₁ ⊢
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      intro a b ha hb
      exact hjoin a b (by simpa using ha) hb

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma isChain_reverse_symm {R : α → α → Prop} (hsym : ∀ {u v}, R u v → R v u)
    {l : List α} (h : l.IsChain R) : l.reverse.IsChain R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.isChain_cons_cons] at h
      rw [List.reverse_cons]
      refine isChain_append_of_adj (ih h.2) (by simp) ?_
      intro a b ha hb
      have hb' : x = b := by simpa using hb
      have ha' : y = a := by
        rw [List.getLast?_reverse] at ha
        simpa using ha
      subst ha'; subst hb'
      exact hsym h.1

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private lemma exists_step_two_of_shortest (G : SimpleGraph α) (h : G.Connected)
    {u w : α} (huw : u ≠ w) (hnadj : ¬ G.Adj u w) :
    ∃ (v₁ v₂ : α) (q₁ : G.Walk v₁ w) (q₂ : G.Walk v₂ w),
      G.Adj u v₁ ∧ G.Adj v₁ v₂ ∧ G.dist u v₂ = 2 ∧
      q₁.length + 1 = G.dist u w ∧ q₂.length + 2 = G.dist u w := by
  obtain ⟨q, hqlen⟩ := (h u w).exists_walk_length_eq_dist
  cases q with
  | nil => exact absurd rfl huw
  | @cons _ v₁ _ huv₁ q₁ =>
    cases q₁ with
    | nil => exact absurd huv₁ hnadj
    | @cons _ v₂ _ hv₁v₂ q₂ =>
      refine ⟨v₁, v₂, Walk.cons hv₁v₂ q₂, q₂, huv₁, hv₁v₂, ?_, ?_, ?_⟩
      · have hle2 : G.dist u v₂ ≤ 2 := G.dist_le (Walk.cons huv₁ (Walk.cons hv₁v₂ Walk.nil))
        obtain ⟨w₁, hw₁⟩ := (h u v₂).exists_walk_length_eq_dist
        have htri : G.dist u w ≤ (w₁.append q₂).length := G.dist_le (w₁.append q₂)
        simp only [Walk.length_append, Walk.length_cons] at htri hqlen
        omega
      · simp only [Walk.length_cons] at hqlen ⊢; omega
      · simp only [Walk.length_cons] at hqlen ⊢; omega

/-- No nonempty off-path component (or closed union of components) of a longest path `p`
can attach to `p` at only a single vertex `s`. -/
theorem no_single_attachment_off_path_component
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (C : Finset α) (hC_ne : C.Nonempty)
    (hout : ∀ x ∈ C, x ∉ p.support)
    (hclosed : ∀ x ∈ C, ∀ y : α, G.Adj x y → y ∉ p.support → y ∈ C)
    (s : α) (hs_in : s ∈ p.support)
    (hattach_only : ∀ x ∈ C, ∀ y ∈ p.support, G.Adj x y → y = s) : False := by
  classical
  let σ := secondSmallestDegree G
  have hs_not_C : s ∉ C := fun hsC => hout s hsC hs_in
  have hsep : ∀ x ∈ C, ∀ y : α, G.Adj x y → y ∈ C ∨ y = s := by
    intro x hx y hxy
    by_cases hyp : y ∈ p.support
    · exact Or.inr (hattach_only x hx y hyp hxy)
    · exact Or.inl (hclosed x hx y hxy hyp)
  -- Find a vertex `z ∈ C` adjacent to `s`.
  obtain ⟨z₀, hz₀C⟩ := hC_ne
  obtain ⟨z, y₀, hzC, hy₀_not_C, hzy₀⟩ :=
    exists_adj_mem_notMem_of_connected G h C.toList (Finset.mem_toList.mpr hz₀C)
      (by simpa [Finset.mem_toList] using hs_not_C)
  have hzC' : z ∈ C := Finset.mem_toList.mp hzC
  have hy₀_not_C' : y₀ ∉ C := by simpa [Finset.mem_toList] using hy₀_not_C
  have hy₀_eq_s : y₀ = s := (hsep z hzC' y₀ hzy₀).resolve_left hy₀_not_C'
  have hsz : G.Adj s z := (hy₀_eq_s ▸ hzy₀).symm
  have hz_out : z ∉ p.support := hout z hzC'
  have hzs_ne : z ≠ s := (G.ne_of_adj hsz).symm
  -- Partition `V \ (C ∪ {s})` into `B`, with even/odd sets relative to `s`.
  let B : Finset α := (Finset.univ \ C).erase s
  let E_B : Finset α := B.filter fun w => Even (G.dist s w)
  let O_B : Finset α := B.filter fun w => ¬ Even (G.dist s w)
  let E_C : Finset α := C.filter fun w => Even (G.dist s w)
  have hEB_OB : E_B.card + O_B.card = B.card :=
    Finset.card_filter_add_card_filter_not (s := B) (p := fun w => Even (G.dist s w))
  have hmem_B : ∀ {w : α}, w ∈ B ↔ w ∉ C ∧ w ≠ s := by
    intro w
    simp only [B, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  -- Upper bound `E_B.card + E_C.card ≤ σ` from `distEven G s ≤ 1 + σ`.
  have hEB_EC_le : E_B.card + E_C.card ≤ σ := by
    have hds := hσ s
    unfold distEven at hds
    have hdisj : Disjoint E_B E_C := by
      rw [Finset.disjoint_left]
      intro w hwB hwC
      exact (hmem_B.mp (Finset.mem_filter.mp hwB).1).1 (Finset.mem_filter.mp hwC).1
    have hs_not : s ∉ E_B ∪ E_C := by
      intro hm
      rcases Finset.mem_union.mp hm with hmB | hmC
      · exact (hmem_B.mp (Finset.mem_filter.mp hmB).1).2 rfl
      · exact hs_not_C (Finset.mem_filter.mp hmC).1
    have hsub : insert s (E_B ∪ E_C) ⊆ Finset.univ.filter (fun w => Even (G.dist s w)) := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hwU
      · exact ⟨0, by simp [SimpleGraph.dist_self]⟩
      · rcases Finset.mem_union.mp hwU with hwB | hwC
        · exact (Finset.mem_filter.mp hwB).2
        · exact (Finset.mem_filter.mp hwC).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hs_not, Finset.card_union_of_disjoint hdisj] at hle
    omega
  -- Upper bound `O_B.card ≤ σ` from `distEven G z ≤ 1 + σ`.
  have hOB_le : O_B.card ≤ σ := by
    have hdz := hσ z
    unfold distEven at hdz
    have hz_not : z ∉ O_B := fun hm => (hmem_B.mp (Finset.mem_filter.mp hm).1).1 hzC'
    have hsub : insert z O_B ⊆ Finset.univ.filter (fun w => Even (G.dist z w)) := by
      intro w hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hwO
      · exact ⟨0, by simp [SimpleGraph.dist_self]⟩
      · have hwB := hmem_B.mp (Finset.mem_filter.mp hwO).1
        have hw_odd := (Finset.mem_filter.mp hwO).2
        have hnr := not_reachable_across_single_attachment G C s hsep
          hzC' hwB.1 hzs_ne hwB.2
        rw [dist_eq_one_add_dist_across_cut G h s hzs_ne hwB.2 hsz hnr]
        rw [Nat.not_even_iff_odd] at hw_odd
        obtain ⟨k, hk⟩ := hw_odd
        exact ⟨k + 1, by omega⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hz_not] at hle
    omega
  -- Hence `B.card + E_C.card ≤ 2 * σ`.
  have hB_le : B.card + E_C.card ≤ 2 * σ := by omega
  -- Also `p.support ⊆ insert s B`, so `p.length ≤ B.card`.
  have hp_sub : p.support.toFinset ⊆ insert s B := by
    intro v hv
    have hvp : v ∈ p.support := List.mem_toFinset.mp hv
    by_cases hvs : v = s
    · exact hvs ▸ Finset.mem_insert_self s B
    · refine Finset.mem_insert_of_mem (hmem_B.mpr ⟨?_, hvs⟩)
      exact fun hvC => hout v hvC hvp
  have hs_not_B : s ∉ B := fun hm => (hmem_B.mp hm).2 rfl
  have hplen_le_B : p.length ≤ B.card := by
    have h1 := Finset.card_le_card hp_sub
    rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support,
      Finset.card_insert_of_notMem hs_not_B] at h1
    omega
  -- `s` is an interior vertex of `p`: `s = p.getVert m` with `1 ≤ m < p.length`.
  obtain ⟨m, hpm, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hs_in
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    rw [Walk.getVert_zero] at hpm
    have hext : (Walk.cons (hpm.symm ▸ hsz.symm) p).IsPath := Walk.IsPath.cons hp hz_out
    have hle := hmax z b _ hext
    simp at hle
  have hm_lt : m < p.length := by
    by_contra hge
    have hmL : m = p.length := by omega
    subst hmL
    rw [Walk.getVert_length] at hpm
    have hext : (p.concat (hpm.symm ▸ hsz)).IsPath := hp.concat hz_out _
    have hle := hmax a z _ hext
    simp at hle
  -- `σ ≥ 1` because `G` is connected and nontrivial.
  obtain ⟨u₀, _, hu₀_min, ⟨v₀, _, hv₀_deg⟩⟩ := exists_min_vertex_and_secondSmallestDegree G
  have hσ_pos : 1 ≤ σ := by
    obtain ⟨w, hw⟩ := exists_ne v₀
    obtain ⟨q⟩ := h v₀ w
    cases q with
    | nil => exact absurd rfl hw
    | @cons _ x _ hvx _ =>
      have hpos : 1 ≤ G.degree v₀ := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨x, (G.mem_neighborFinset v₀ x).mpr hvx⟩
      omega
  -- Split on whether the unique minimum-degree vertex `u₀` lies in `C`.
  by_cases hu₀_in_C : u₀ ∈ C
  · -- **Case A (`u₀ ∈ C`):** every vertex of `B` has degree ≥ `σ`, forcing `|B| = 2σ`, `V(p) = B ∪ {s}`,
    -- `|O_B| = σ`, and then the path-rotation argument gives `σ + 1 ≤ |O_B| = σ`.
    have hnot_ham : ¬ p.IsHamiltonian := by
      intro hham
      have hc := hham z
      have h0 : p.support.count z = 0 := List.count_eq_zero.mpr hz_out
      omega
    have ⟨hsum_ab, _⟩ := longest_path_degree_sum_le G h hp hmax hnot_ham
    have ha_ne_u₀ : a ≠ u₀ := fun h_eq => hout u₀ hu₀_in_C (h_eq ▸ Walk.start_mem_support p)
    have hb_ne_u₀ : b ≠ u₀ := fun h_eq => hout u₀ hu₀_in_C (h_eq ▸ Walk.end_mem_support p)
    have ha_ge : σ ≤ G.degree a := hu₀_min a ha_ne_u₀
    have hb_ge : σ ≤ G.degree b := hu₀_min b hb_ne_u₀
    have hB_eq : B.card = 2 * σ := by omega
    have hplen_eq : p.length = 2 * σ := by omega
    have hOB_eq : O_B.card = σ := by omega
    have ha_deg : G.degree a = σ := by omega
    have hb_deg : G.degree b = σ := by omega
    have hp_eq_ins : p.support.toFinset = insert s B := by
      apply Finset.eq_of_subset_of_card_le hp_sub
      rw [List.toFinset_card_of_nodup hp.support_nodup, p.length_support,
        Finset.card_insert_of_notMem hs_not_B]
      omega
    -- Every longest path `q` on `V(p)` has both endpoints adjacent to `s`.
    have hend_adj_s : ∀ {x y : α} (q : G.Walk x y),
        q.IsPath → q.length = p.length → (∀ v, v ∈ q.support ↔ v ∈ p.support) →
        G.Adj x s ∧ G.Adj y s := by
      intro x y q hq hqlen hqsupp
      have hqmax : ∀ (u v : α) (w : G.Walk u v), w.IsPath → w.length ≤ q.length :=
        fun u v w hw => by rw [hqlen]; exact hmax u v w hw
      have hz_q : z ∉ q.support := fun hm => hz_out ((hqsupp z).mp hm)
      have hx_ne_s : x ≠ s := by
        intro hxs; subst hxs
        have hext : (Walk.cons hsz.symm q).IsPath := Walk.IsPath.cons hq hz_q
        have hle := hqmax z y _ hext
        simp at hle
      have hy_ne_s : y ≠ s := by
        intro hys; subst hys
        have hext : (q.concat hsz).IsPath := hq.concat hz_q hsz
        have hle := hqmax x z _ hext
        simp at hle
      have hx_ne_u₀ : x ≠ u₀ := fun hxu =>
        hout u₀ hu₀_in_C ((hqsupp u₀).mp (hxu ▸ Walk.start_mem_support q))
      have hy_ne_u₀ : y ≠ u₀ := fun hyu =>
        hout u₀ hu₀_in_C ((hqsupp u₀).mp (hyu ▸ Walk.end_mem_support q))
      have hnot_ham_q : ¬ q.IsHamiltonian := by
        intro hham
        have hc := hham z
        have h0 : q.support.count z = 0 := List.count_eq_zero.mpr hz_q
        omega
      have ⟨hsum_xy, _⟩ := longest_path_degree_sum_le G h hq hqmax hnot_ham_q
      have hdeg_x_ge : σ ≤ G.degree x := hu₀_min x hx_ne_u₀
      have hdeg_y_ge : σ ≤ G.degree y := hu₀_min y hy_ne_u₀
      have hdeg_x_eq : G.degree x = σ := by omega
      have hdeg_y_eq : G.degree y = σ := by omega
      have hs_in_q : s ∈ q.support := (hqsupp s).mpr hs_in
      obtain ⟨mq, hqm, hmq_le⟩ := Walk.mem_support_iff_exists_getVert.mp hs_in_q
      have hmq_pos : 1 ≤ mq := by
        by_contra h0
        have hm0 : mq = 0 := by omega
        subst hm0
        rw [Walk.getVert_zero] at hqm
        exact hx_ne_s hqm
      have hmq_lt : mq < q.length := by
        by_contra hge
        have hmL : mq = q.length := by omega
        subst hmL
        rw [Walk.getVert_length] at hqm
        exact hy_ne_s hqm
      have hqlen2 : 2 ≤ q.length := by omega
      let Sx : Finset (Fin q.length) := Finset.univ.filter fun i => G.Adj x (q.getVert (i.val + 1))
      let Sy : Finset (Fin q.length) := Finset.univ.filter fun i => G.Adj y (q.getVert i.val)
      have hdisj : Disjoint Sx Sy := by
        rw [Finset.disjoint_left]
        intro i hix hiy
        have hxa : G.Adj x (q.getVert (i.val + 1)) := (Finset.mem_filter.mp hix).2
        have hyb : G.Adj y (q.getVert i.val) := (Finset.mem_filter.mp hiy).2
        obtain ⟨c, hc, hclen, hcsupp⟩ := split_path_cross_cycle G hq i.isLt hqlen2 hxa hyb
        exact no_cycle_spanning_longest_path G h hqmax hz_q c hc hclen hcsupp
      have hcard_x : σ ≤ Sx.card := by
        rw [← hdeg_x_eq, ← G.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_surjOn (fun i : Fin q.length => q.getVert (i.val + 1)) ?_
        intro w hw
        have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hw
        have hwm : w ∈ q.support := adj_mem_support_of_longest_left G hq hqmax hxw
        obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwm
        have hj0 : j ≠ 0 := by intro h0; subst h0; simp at hxw
        refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_coe, Sx, Finset.mem_filter, Finset.mem_univ, true_and]
          have : j - 1 + 1 = j := by omega
          rwa [this]
        · have : j - 1 + 1 = j := by omega
          simp [this]
      have hcard_y : σ ≤ Sy.card := by
        rw [← hdeg_y_eq, ← G.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_surjOn (fun i : Fin q.length => q.getVert i.val) ?_
        intro w hw
        have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp hw
        have hwm : w ∈ q.support := adj_mem_support_of_longest_right G hq hqmax hyw
        obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwm
        have hjl : j ≠ q.length := by intro hl; subst hl; simp [Walk.getVert_length] at hyw
        refine ⟨⟨j, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, Sy, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hyw
      have hunion_univ : Sx ∪ Sy = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin]
        have hle_tot := Finset.card_le_univ (Sx ∪ Sy)
        rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle_tot
        omega
      have hmq_not_Sx : ⟨mq, hmq_lt⟩ ∉ Sx := by
        intro hmem
        have hadj_x : G.Adj x (q.getVert (mq + 1)) := (Finset.mem_filter.mp hmem).2
        obtain ⟨l, hl_path, hl_len, hl_supp⟩ := path_rotate_left G hq hmq_lt hadj_x
        have hz_l : z ∉ l.support := fun hm => hz_q ((hl_supp z).mp hm)
        have hsz_l : G.Adj z (q.getVert mq) := hqm.symm ▸ hsz.symm
        have hext : (Walk.cons hsz_l l).IsPath := Walk.IsPath.cons hl_path hz_l
        have hle := hqmax z y _ hext
        simp [hl_len] at hle
      have hmq1_lt : mq - 1 < q.length := by omega
      have hmq1_not_Sy : ⟨mq - 1, hmq1_lt⟩ ∉ Sy := by
        intro hmem
        have hadj_y : G.Adj y (q.getVert (mq - 1)) := (Finset.mem_filter.mp hmem).2
        obtain ⟨r, hr_path, hr_len, hr_supp⟩ := path_rotate_right G hq hmq1_lt hadj_y
        have hz_r : z ∉ r.support := fun hm => hz_q ((hr_supp z).mp hm)
        have hmeq : mq - 1 + 1 = mq := by omega
        have hsz_r : G.Adj (q.getVert (mq - 1 + 1)) z := by rw [hmeq, hqm]; exact hsz
        have hext : (r.concat hsz_r).IsPath := hr_path.concat hz_r hsz_r
        have hle := hqmax x z _ hext
        simp [hr_len] at hle
      have hmq_in_Sy : ⟨mq, hmq_lt⟩ ∈ Sy := by
        have : (⟨mq, hmq_lt⟩ : Fin q.length) ∈ Sx ∪ Sy := by rw [hunion_univ]; exact Finset.mem_univ _
        exact (Finset.mem_union.mp this).resolve_left hmq_not_Sx
      have hmq1_in_Sx : ⟨mq - 1, hmq1_lt⟩ ∈ Sx := by
        have : (⟨mq - 1, hmq1_lt⟩ : Fin q.length) ∈ Sx ∪ Sy := by rw [hunion_univ]; exact Finset.mem_univ _
        exact (Finset.mem_union.mp this).resolve_right hmq1_not_Sy
      have hxs : G.Adj x s := by
        have h1 : G.Adj x (q.getVert (mq - 1 + 1)) := (Finset.mem_filter.mp hmq1_in_Sx).2
        have hmeq : mq - 1 + 1 = mq := by omega
        rwa [hmeq, hqm] at h1
      have hys : G.Adj y s := by
        have h1 : G.Adj y (q.getVert mq) := (Finset.mem_filter.mp hmq_in_Sy).2
        rwa [hqm] at h1
      exact ⟨hxs, hys⟩
    have hmem_OB_of_adj : ∀ v : α, v ∈ p.support → G.Adj v s → v ∈ O_B := by
      intro v hvp hvs
      have hvs_ne : v ≠ s := G.ne_of_adj hvs
      have hv_not_C : v ∉ C := fun hvC => hout v hvC hvp
      refine Finset.mem_filter.mpr ⟨hmem_B.mpr ⟨hv_not_C, hvs_ne⟩, ?_⟩
      rw [G.dist_eq_one_iff_adj.mpr hvs.symm]
      exact Nat.not_even_one
    have ha_adj_s : G.Adj a s := (hend_adj_s p hp rfl (fun _ => Iff.rfl)).1
    have ha_in_OB : a ∈ O_B := hmem_OB_of_adj a (Walk.start_mem_support p) ha_adj_s
    let Sb : Finset (Fin p.length) := Finset.univ.filter fun i => G.Adj b (p.getVert i.val)
    have hSb_ge : σ ≤ Sb.card := by
      rw [← hb_deg, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_surjOn (fun i : Fin p.length => p.getVert i.val) ?_
      intro w hw
      have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp hw
      have hwm : w ∈ p.support := adj_mem_support_of_longest_right G hp hmax hbw
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwm
      have hjl : j ≠ p.length := by intro hl; subst hl; simp [Walk.getVert_length] at hbw
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Sb, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hbw
    let Ub : Finset α := Sb.image (fun i : Fin p.length => p.getVert (i.val + 1))
    have hUb_card : Ub.card = Sb.card := by
      apply Finset.card_image_of_injOn
      intro i₁ _ i₂ _ heq
      have h1 := path_getVert_inj G hp (Nat.succ_le_of_lt i₁.isLt) (Nat.succ_le_of_lt i₂.isLt) heq
      exact Fin.ext (by omega)
    have ha_not_Ub : a ∉ Ub := by
      intro hmem
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      have h0 : p.getVert (i.val + 1) = p.getVert 0 := by rwa [Walk.getVert_zero]
      have := path_getVert_inj G hp (Nat.succ_le_of_lt i.isLt) (Nat.zero_le _) h0
      omega
    have hT_sub : insert a Ub ⊆ O_B := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwUb
      · exact ha_in_OB
      · obtain ⟨i, hiSb, rfl⟩ := Finset.mem_image.mp hwUb
        have hbi : G.Adj b (p.getVert i.val) := (Finset.mem_filter.mp hiSb).2
        obtain ⟨r, hr_path, hr_len, hr_supp⟩ := path_rotate_right G hp i.isLt hbi
        have hadj_s : G.Adj (p.getVert (i.val + 1)) s := (hend_adj_s r hr_path hr_len hr_supp).2
        exact hmem_OB_of_adj _ (Walk.getVert_mem_support p (i.val + 1)) hadj_s
    have hle := Finset.card_le_card hT_sub
    rw [Finset.card_insert_of_notMem ha_not_Ub, hUb_card] at hle
    omega
  · -- **Case B (`u₀ ∉ C`):** every vertex of `C` has degree ≥ `σ`, so `C` has a path from `z` of
    -- length ≥ `σ - 1`, forcing `m ≥ σ`, `p.length - m ≥ σ`, `|E_C| = 0`, `C ⊆ N(s)`, `|C| ≥ σ`,
    -- and then `y = p.getVert (m - 1)` is adjacent to `b`, yielding a path of length `p.length + 1`.
    have hdeg_C : ∀ v ∈ C, σ ≤ G.degree v := fun v hv =>
      hu₀_min v (fun heq => hu₀_in_C (heq ▸ hv))
    obtain ⟨w, r, hr, hrC, hr_max⟩ := exists_longest_path_in_set G C z hzC'
    have hwC : w ∈ C := hrC w (Walk.end_mem_support r)
    have hr_len_ge : σ ≤ r.length + 1 := by
      have hsub_r : insert w ((G.neighborFinset w).erase s) ⊆ r.support.toFinset := by
        intro x hx
        rw [List.mem_toFinset]
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Walk.end_mem_support r
        · have hx_ne_s : x ≠ s := (Finset.mem_erase.mp hx').1
          have hwx : G.Adj w x := (G.mem_neighborFinset w x).mp (Finset.mem_erase.mp hx').2
          have hxC : x ∈ C := (hsep w hwC x hwx).resolve_right hx_ne_s
          exact hr_max x hxC hwx
      have hw_not_er : w ∉ (G.neighborFinset w).erase s := fun hm =>
        G.ne_of_adj ((G.mem_neighborFinset w w).mp (Finset.mem_erase.mp hm).2) rfl
      have hcard := Finset.card_le_card hsub_r
      rw [Finset.card_insert_of_notMem hw_not_er,
        List.toFinset_card_of_nodup hr.support_nodup, r.length_support] at hcard
      have her : G.degree w - 1 ≤ ((G.neighborFinset w).erase s).card := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.pred_card_le_card_erase
      have hdw := hdeg_C w hwC
      omega
    -- Splice `p[0..m] ++ r` to get `m + (r.length + 1) ≤ p.length`.
    have hm_right : σ ≤ p.length - m := by
      let l₁ := p.support.take (m + 1)
      let t := l₁ ++ r.support
      have hl₁_len : l₁.length = m + 1 := by
        simp [l₁, p.length_support]; omega
      have hl₁_chain : l₁.IsChain G.Adj := p.isChain_adj_support.take (m + 1)
      have ht_chain : t.IsChain G.Adj := by
        refine isChain_append_of_adj hl₁_chain r.isChain_adj_support ?_
        intro u v hu hv
        have hu' : u = s := by
          have hget : l₁.getLast? = l₁[m]? := by
            rw [List.getLast?_eq_getElem?, hl₁_len]; simp
          rw [hget] at hu
          have hm_lt_supp : m < p.support.length := by rw [p.length_support]; omega
          have : l₁[m]? = some (p.getVert m) := by
            simp [l₁, Walk.getVert_eq_support_getElem p hm_le, List.getElem?_take_of_lt (by omega : m < m + 1),
              List.getElem?_eq_getElem hm_lt_supp]
          rw [this] at hu
          injection hu with hu_eq
          exact hu_eq.symm.trans hpm
        have hv' : v = z := by
          have hr_head : r.support.head? = some z := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by rw [r.length_support]; omega),
              ← Walk.getVert_eq_support_getElem r (Nat.zero_le _), Walk.getVert_zero]
          rw [hr_head] at hv
          injection hv with hv_eq
          exact hv_eq.symm
        subst hu'; subst hv'
        exact hsz
      have ht_ne : t ≠ [] := by simp [t]
      let q := Walk.ofSupport t ht_ne ht_chain
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def, Walk.support_ofSupport]
        rw [List.nodup_append]
        refine ⟨hp.support_nodup.sublist (List.take_sublist _ _), hr.support_nodup, ?_⟩
        intro u hu v hv heq
        subst heq
        exact hout u (hrC u hv) (List.mem_of_mem_take hu)
      have hle := hmax _ _ q hq_path
      have hqlen : q.length = m + r.length + 1 := by
        have hlen := Walk.length_ofSupport ht_ne ht_chain
        simp only [q, t, List.length_append, hl₁_len, r.length_support] at hlen ⊢
        omega
      omega
    -- Splice `r.reverse ++ p[m..L]` to get `σ ≤ m`.
    have hm_left : σ ≤ m := by
      let l₂ := p.support.drop m
      let t := r.reverse.support ++ l₂
      have hl₂_len : l₂.length = p.length + 1 - m := by
        simp [l₂, p.length_support]
      have hl₂_chain : l₂.IsChain G.Adj := p.isChain_adj_support.drop m
      have ht_chain : t.IsChain G.Adj := by
        refine isChain_append_of_adj r.reverse.isChain_adj_support hl₂_chain ?_
        intro u v hu hv
        have hu' : u = z := by
          have hr_last : r.reverse.support.getLast? = some z := by
            rw [Walk.support_reverse, List.getLast?_reverse, List.head?_eq_getElem?,
              List.getElem?_eq_getElem (by rw [r.length_support]; omega),
              ← Walk.getVert_eq_support_getElem r (Nat.zero_le _), Walk.getVert_zero]
          rw [hr_last] at hu
          injection hu with hu_eq
          exact hu_eq.symm
        have hv' : v = s := by
          have hm_lt_supp : m < p.support.length := by rw [p.length_support]; omega
          have : l₂.head? = some (p.getVert m) := by
            rw [List.head?_drop, List.getElem?_eq_getElem hm_lt_supp,
              Walk.getVert_eq_support_getElem p hm_le]
          rw [this] at hv
          injection hv with hv_eq
          exact hv_eq.symm.trans hpm
        subst hu'; subst hv'
        exact hsz.symm
      have ht_ne : t ≠ [] := by simp [t]
      let q := Walk.ofSupport t ht_ne ht_chain
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def, Walk.support_ofSupport]
        rw [List.nodup_append]
        refine ⟨hr.reverse.support_nodup, hp.support_nodup.sublist (List.drop_sublist _ _), ?_⟩
        intro u hu v hv heq
        subst heq
        rw [Walk.support_reverse, List.mem_reverse] at hu
        exact hout u (hrC u hu) (List.mem_of_mem_drop hv)
      have hle := hmax _ _ q hq_path
      have hqlen : q.length = r.length + 1 + (p.length - m) := by
        have hlen := Walk.length_ofSupport ht_ne ht_chain
        simp only [q, t, List.length_append, hl₂_len, Walk.length_support, Walk.length_reverse] at hlen ⊢
        omega
      omega
    -- Therefore `2 * σ ≤ p.length ≤ B.card` and `B.card + E_C.card ≤ 2 * σ`, forcing `E_C.card = 0`.
    have hEC_zero : E_C.card = 0 := by omega
    -- Every vertex of `C` is adjacent to `s`.
    have hall_C_adj_s : ∀ v ∈ C, G.Adj s v := by
      intro v hvC
      by_contra hnsv
      have hvs_ne : v ≠ s := fun heq => hs_not_C (heq ▸ hvC)
      obtain ⟨v₁, v₂, q₁, _, hsv₁, hv₁v₂, hv2_dist, hq₁_len, _⟩ :=
        exists_step_two_of_shortest G h hvs_ne.symm hnsv
      have hv1_ne_s : v₁ ≠ s := (G.ne_of_adj hsv₁).symm
      have hv1_in_C : v₁ ∈ C := by
        by_contra hv1_not_C
        have hnr := not_reachable_across_single_attachment G C s hsep
          hvC hv1_not_C hvs_ne hv1_ne_s
        have hs_mem : s ∈ q₁.support :=
          mem_support_of_not_reachable_induce G s hv1_ne_s hvs_ne (fun hr => hnr hr.symm) q₁
        have hle_drop : G.dist s v ≤ (q₁.dropUntil s hs_mem).length :=
          G.dist_le (q₁.dropUntil s hs_mem)
        have hdrop_le : (q₁.dropUntil s hs_mem).length ≤ q₁.length := by
          have := congrArg Walk.length (Walk.take_spec q₁ hs_mem)
          rw [Walk.length_append] at this; omega
        omega
      have hv2_ne_s : v₂ ≠ s := by
        intro heq; rw [heq, SimpleGraph.dist_self] at hv2_dist; omega
      have hv2_in_C : v₂ ∈ C := (hsep v₁ hv1_in_C v₂ hv₁v₂).resolve_right hv2_ne_s
      have hv2_EC : v₂ ∈ E_C := Finset.mem_filter.mpr ⟨hv2_in_C, by rw [hv2_dist]; exact ⟨1, rfl⟩⟩
      have hpos : 0 < E_C.card := Finset.card_pos.mpr ⟨_, hv2_EC⟩
      omega
    -- Therefore `σ ≤ C.card` (since `N(z) ⊆ insert s (C.erase z)`).
    have hC_ge_σ : σ ≤ C.card := by
      have hNz_sub : G.neighborFinset z ⊆ insert s (C.erase z) := by
        intro x hx
        have hzx : G.Adj z x := (G.mem_neighborFinset z x).mp hx
        rcases hsep z hzC' x hzx with hxC | hxs
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨(G.ne_of_adj hzx).symm, hxC⟩)
        · rw [hxs]; exact Finset.mem_insert_self s _
      have hs_not_er : s ∉ C.erase z := fun hm => hs_not_C (Finset.mem_of_mem_erase hm)
      have hle := Finset.card_le_card hNz_sub
      rw [G.card_neighborFinset_eq_degree, Finset.card_insert_of_notMem hs_not_er,
        Finset.card_erase_of_mem hzC'] at hle
      have hdz := hdeg_C z hzC'
      have hCpos : 1 ≤ C.card := Finset.card_pos.mpr ⟨z, hzC'⟩
      omega
    -- Let `y = p.getVert (m - 1) ∈ B`; every `v ∈ C` is at distance 2 from `y`.
    let y := p.getVert (m - 1)
    have hys : G.Adj y s := by
      have hstep : G.Adj (p.getVert (m - 1)) (p.getVert (m - 1 + 1)) := p.adj_getVert_succ (by omega)
      have hmeq : m - 1 + 1 = m := by omega
      rwa [hmeq, hpm] at hstep
    have hy_ne_s : y ≠ s := G.ne_of_adj hys
    have hy_not_C : y ∉ C := fun hyC => hout y hyC (Walk.getVert_mem_support p (m - 1))
    -- Every `v ∈ B \ {y}` has ODD `G.dist y v`!
    have hB_odd : ∀ v ∈ B, v ≠ y → ¬ Even (G.dist y v) := by
      intro v hvB hvy hev
      have hv_not_C : v ∉ C := (hmem_B.mp hvB).1
      have hsub : insert v (insert y C) ⊆ Finset.univ.filter (fun t => Even (G.dist y t)) := by
        intro t ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hev
        · rcases Finset.mem_insert.mp ht' with rfl | htC
          · exact ⟨0, by simp [SimpleGraph.dist_self]⟩
          · have hts_ne : t ≠ s := fun heq => hs_not_C (heq ▸ htC)
            have hnr := not_reachable_across_single_attachment G C s hsep
              htC hy_not_C hts_ne hy_ne_s
            have hdist_yt : G.dist y t = 1 + G.dist s t :=
              dist_eq_one_add_dist_across_cut G h s hy_ne_s hts_ne hys.symm (fun hr => hnr hr.symm)
            rw [hdist_yt, G.dist_eq_one_iff_adj.mpr (hall_C_adj_s t htC)]
            exact ⟨1, rfl⟩
      have hcard := Finset.card_le_card hsub
      have hv_not_ins : v ∉ insert y C := by
        simp [hvy, hv_not_C]
      rw [Finset.card_insert_of_notMem hv_not_ins, Finset.card_insert_of_notMem hy_not_C] at hcard
      have hdy := hσ y
      unfold distEven at hdy
      omega
    -- Show `G.Adj y b` (where `b = p.getVert p.length ∈ B \ {y}`).
    have hb_in_B : b ∈ B := by
      refine hmem_B.mpr ⟨fun hbC => hout b hbC (Walk.end_mem_support p), ?_⟩
      intro hbs
      have hmeq : p.getVert m = p.getVert p.length := by rw [hpm, Walk.getVert_length, hbs]
      have := path_getVert_inj G hp hm_le (le_refl _) hmeq
      omega
    have hb_ne_y : b ≠ y := by
      intro hby
      have hmeq : p.getVert (m - 1) = p.getVert p.length := by rw [Walk.getVert_length]; exact hby.symm
      have := path_getVert_inj G hp (by omega) (le_refl _) hmeq
      omega
    have hyb : G.Adj y b := by
      by_contra hnyb
      obtain ⟨v₁, v₂, _, q₂, hyv₁, hv₁v₂, hv2_dist, _, hq₂_len⟩ :=
        exists_step_two_of_shortest G h hb_ne_y.symm hnyb
      have hv2_ne_y : v₂ ≠ y := by
        intro heq; rw [heq, SimpleGraph.dist_self] at hv2_dist; omega
      have hv2_ne_s : v₂ ≠ s := by
        intro heq; rw [heq, G.dist_eq_one_iff_adj.mpr hys] at hv2_dist; omega
      have hv2_not_C : v₂ ∉ C := by
        intro hv2C
        have hv1_eq_s : v₁ = s := by
          rcases hsep v₂ hv2C v₁ hv₁v₂.symm with hv1C | h1s
          · exfalso
            rcases hsep v₁ hv1C y hyv₁.symm with hyC | hys'
            · exact hy_not_C hyC
            · exact hy_ne_s hys'
          · exact h1s
        have hnr := not_reachable_across_single_attachment G C s hsep
          hv2C (hmem_B.mp hb_in_B).1 hv2_ne_s (hmem_B.mp hb_in_B).2
        have hs_mem : s ∈ q₂.support :=
          mem_support_of_not_reachable_induce G s hv2_ne_s (hmem_B.mp hb_in_B).2 hnr q₂
        have hle_short : G.dist y b ≤ (Walk.cons (hv1_eq_s ▸ hyv₁) (q₂.dropUntil s hs_mem)).length :=
          G.dist_le (Walk.cons (hv1_eq_s ▸ hyv₁) (q₂.dropUntil s hs_mem))
        have hdrop_le : (q₂.dropUntil s hs_mem).length ≤ q₂.length := by
          have := congrArg Walk.length (Walk.take_spec q₂ hs_mem)
          rw [Walk.length_append] at this; omega
        simp only [Walk.length_cons] at hle_short
        omega
      exact hB_odd v₂ (hmem_B.mpr ⟨hv2_not_C, hv2_ne_s⟩) hv2_ne_y
        (by rw [hv2_dist]; exact ⟨1, rfl⟩)
    -- Construct the path `p[0..m-1] ++ (p[m..L]).reverse ++ [z]` of length `p.length + 1`!
    let l₁ := p.support.take m
    let l₂ := (p.support.drop m).reverse
    let t := l₁ ++ l₂ ++ [z]
    have hl₁_len : l₁.length = m := by simp [l₁, p.length_support]; omega
    have hl₂_len : l₂.length = p.length + 1 - m := by simp [l₂, p.length_support]
    have hl₁_chain : l₁.IsChain G.Adj := p.isChain_adj_support.take m
    have hl₂_chain : l₂.IsChain G.Adj :=
      isChain_reverse_symm (fun h => h.symm) (p.isChain_adj_support.drop m)
    have hl₁₂_chain : (l₁ ++ l₂).IsChain G.Adj := by
      refine isChain_append_of_adj hl₁_chain hl₂_chain ?_
      intro u v hu hv
      have hu' : u = y := by
        have hget : l₁.getLast? = l₁[m - 1]? := by
          rw [List.getLast?_eq_getElem?, hl₁_len]
        rw [hget] at hu
        have hm1_lt_supp : m - 1 < p.support.length := by rw [p.length_support]; omega
        have : l₁[m - 1]? = some (p.getVert (m - 1)) := by
          simp only [l₁, List.getElem?_take_of_lt (by omega : m - 1 < m),
            List.getElem?_eq_getElem hm1_lt_supp]
          congr 1
          exact (Walk.getVert_eq_support_getElem p (by omega)).symm
        rw [this] at hu
        injection hu with hu_eq
        exact hu_eq.symm
      have hv' : v = b := by
        have h1 : l₂.head? = (p.support.drop m).getLast? := by
          simp [l₂, List.head?_reverse]
        rw [h1, List.getLast?_eq_getElem?, List.length_drop, p.length_support,
          List.getElem?_drop] at hv
        have hidx : m + (p.length + 1 - m - 1) = p.length := by omega
        rw [hidx] at hv
        have hlt_supp : p.length < p.support.length := by rw [p.length_support]; omega
        rw [List.getElem?_eq_getElem hlt_supp, ← Walk.getVert_eq_support_getElem p (le_refl _),
          Walk.getVert_length] at hv
        injection hv with hv_eq
        exact hv_eq.symm
      subst hu'; subst hv'
      exact hyb
    have ht_chain : t.IsChain G.Adj := by
      refine isChain_append_of_adj hl₁₂_chain (by simp) ?_
      intro u v hu hv
      have hv' : z = v := by simpa using hv
      have hu' : u = s := by
        have hl₂_ne : l₂ ≠ [] := by
          intro hnil
          have hlen0 := congrArg List.length hnil
          rw [hl₂_len] at hlen0
          simp only [List.length_nil] at hlen0
          omega
        rw [List.getLast?_append_of_ne_nil l₁ hl₂_ne] at hu
        rw [List.getLast?_reverse] at hu
        have hm_lt_supp : m < p.support.length := by rw [p.length_support]; omega
        have : (p.support.drop m).head? = some (p.getVert m) := by
          rw [List.head?_drop, List.getElem?_eq_getElem hm_lt_supp,
            Walk.getVert_eq_support_getElem p hm_le]
        rw [this] at hu
        injection hu with hu_eq
        exact hu_eq.symm.trans hpm
      subst hu'; subst hv'
      exact hsz
    have ht_ne : t ≠ [] := by simp [t]
    let q := Walk.ofSupport t ht_ne ht_chain
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def, Walk.support_ofSupport]
      have hperm : (l₁ ++ l₂).Nodup := by
        have hnd := hp.support_nodup
        rw [← List.take_append_drop m p.support, List.nodup_append] at hnd
        rw [List.nodup_append]
        refine ⟨hnd.1, List.nodup_reverse.mpr hnd.2.1, ?_⟩
        intro u hu v hv
        exact hnd.2.2 u hu v (List.mem_reverse.mp hv)
      rw [List.nodup_append]
      refine ⟨hperm, List.nodup_singleton z, ?_⟩
      intro u hu v hv heq
      subst heq
      simp only [List.mem_singleton] at hv
      subst hv
      rcases List.mem_append.mp hu with hu₁ | hu₂
      · exact hz_out (List.mem_of_mem_take hu₁)
      · exact hz_out (List.mem_of_mem_drop (List.mem_reverse.mp hu₂))
    have hle := hmax _ _ q hq_path
    have hqlen : q.length = p.length + 1 := by
      have hlen := Walk.length_ofSupport ht_ne ht_chain
      simp only [q, t, List.length_append, List.length_singleton, hl₁_len, hl₂_len] at hlen ⊢
      omega
    omega

end WrittenOnTheWallII.GraphConjecture189
