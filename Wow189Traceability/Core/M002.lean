/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.M001

@[expose] public section

namespace Wow189Traceability.Core.M002

/-!
# Cut-Vertex Structural Bound

Proves that any connected finite simple graph satisfying `max_v distEven(v) ≤ 1 + σ(G)`
has at most `2` connected components after deleting any single vertex `s`.
-/

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph Finset

section CutVertexBound

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Any walk in `G` between vertices in different components of `G - {s}` must visit `s`. -/
lemma mem_support_of_not_reachable_induce (G : SimpleGraph α) (s : α)
    {u w : α} (hu : u ≠ s) (hw : w ≠ s)
    (hnot : ¬ (G.induce {v : α | v ≠ s}).Reachable ⟨u, hu⟩ ⟨w, hw⟩)
    (p : G.Walk u w) : s ∈ p.support := by
  by_contra hs
  -- Lift `p` to a walk in `G.induce {v | v ≠ s}` by induction on `p`
  suffices h : ∀ {a b : α} (q : G.Walk a b), s ∉ q.support →
      ∀ (ha : a ≠ s) (hb : b ≠ s), (G.induce {v : α | v ≠ s}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ from
    hnot (h p hs hu hw)
  intro a b q
  induction q with
  | nil =>
    intro _ ha _
    exact SimpleGraph.Reachable.refl _
  | @cons a b c hab q ih =>
    intro hs' ha hc
    have hb : b ≠ s := by
      intro hbe
      apply hs'
      rw [Walk.support_cons, List.mem_cons]
      right
      rw [← hbe]
      exact q.start_mem_support
    have hq_not : s ∉ q.support := by
      intro hsq
      apply hs'
      rw [Walk.support_cons, List.mem_cons]
      right
      exact hsq
    have hadj : (G.induce {v : α | v ≠ s}).Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
    exact Reachable.trans hadj.reachable (ih hq_not hb hc)

/-- If `u` and `w` lie in distinct components of `G - {s}` and `G.Adj s u`, then
`G.dist u w = 1 + G.dist s w`. -/
lemma dist_eq_one_add_dist_across_cut (G : SimpleGraph α) (hG : G.Connected) (s : α)
    {u w : α} (hu : u ≠ s) (hw : w ≠ s) (hsu : G.Adj s u)
    (hnot : ¬ (G.induce {v : α | v ≠ s}).Reachable ⟨u, hu⟩ ⟨w, hw⟩) :
    G.dist u w = 1 + G.dist s w := by
  have hle : G.dist u w ≤ 1 + G.dist s w := by
    obtain ⟨q, hqlen⟩ := (hG s w).exists_walk_length_eq_dist
    have h1 : G.dist u w ≤ (Walk.cons hsu.symm q).length := G.dist_le (Walk.cons hsu.symm q)
    simp only [Walk.length_cons, hqlen] at h1
    omega
  have hge : 1 + G.dist s w ≤ G.dist u w := by
    obtain ⟨p, hplen⟩ := (hG u w).exists_walk_length_eq_dist
    have hs : s ∈ p.support := mem_support_of_not_reachable_induce G s hu hw hnot p
    have hsplit := congrArg Walk.length (Walk.take_spec p hs)
    rw [Walk.length_append, hplen] at hsplit
    have h1 : G.dist u s ≤ (p.takeUntil s hs).length := G.dist_le (p.takeUntil s hs)
    have h2 : G.dist s w ≤ (p.dropUntil s hs).length := G.dist_le (p.dropUntil s hs)
    have hd1 : G.dist u s = 1 := G.dist_eq_one_iff_adj.mpr hsu.symm
    omega
  omega

/-- Every component of `G - {s}` in a connected graph `G` contains a vertex adjacent to `s`. -/
lemma exists_adj_in_component_of_connected (G : SimpleGraph α) (hG : G.Connected) (s : α)
    (x : {v : α // v ≠ s}) :
    ∃ u : α, ∃ hu : u ≠ s, (G.induce {v : α | v ≠ s}).Reachable x ⟨u, hu⟩ ∧ G.Adj s u := by
  rcases x with ⟨y, hy⟩
  obtain ⟨p⟩ := hG s y
  let q := p.toPath
  have hqp : q.1.IsPath := q.2
  cases hq : q.1 with
  | nil => exact absurd rfl hy
  | @cons _ b _ hab rest =>
    rw [hq] at hqp
    have hnot_s : s ∉ rest.support := (List.nodup_cons.mp hqp.support_nodup).1
    have hb : b ≠ s := (G.ne_of_adj hab).symm
    have hreach : (G.induce {v : α | v ≠ s}).Reachable ⟨b, hb⟩ ⟨y, hy⟩ := by
      by_contra hnot
      exact hnot_s (mem_support_of_not_reachable_induce G s hb hy hnot rest)
    exact ⟨b, hb, hreach.symm, hab⟩

/-- **No-3-Components Cut-Vertex Theorem:**
If `G` is a simple connected graph on a finite nontrivial vertex set satisfying
`max_v distEven(v) ≤ 1 + σ(G)`, then deleting any single vertex `s` leaves at most `2`
connected components (i.e., no three vertices are pairwise disconnected in `G - {s}`). -/
theorem no_three_components_after_vertex_deletion [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (s : α) :
    ¬ ∃ (x₁ x₂ x₃ : {v : α // v ≠ s}),
      ¬ (G.induce {v : α | v ≠ s}).Reachable x₁ x₂ ∧
      ¬ (G.induce {v : α | v ≠ s}).Reachable x₁ x₃ ∧
      ¬ (G.induce {v : α | v ≠ s}).Reachable x₂ x₃ := by
  classical
  rintro ⟨x₁, x₂, x₃, h12, h13, h23⟩
  let H := G.induce {v : α | v ≠ s}
  let σ := secondSmallestDegree G
  let comp (x : {v : α // v ≠ s}) : Finset α :=
    Finset.univ.filter fun w : α => ∃ hw : w ≠ s, H.Reachable x ⟨w, hw⟩
  -- Symmetry helper: given 3 pairwise unreachable representatives with `|comp a| ≤ |comp b| ≤ |comp c|`,
  -- derive `False`.
  have hmain : ∀ (a b c : {v : α // v ≠ s}),
      ¬ H.Reachable a b → ¬ H.Reachable a c → ¬ H.Reachable b c →
      (comp a).card ≤ (comp b).card → (comp b).card ≤ (comp c).card → False := by
    intro a b c hab hac hbc hle_ab hle_bc
    let C₁ := comp a
    let C₂ := comp b
    let C₃ := comp c
    have hs_not : ∀ x : {v : α // v ≠ s}, s ∉ comp x := by
      intro x hx
      obtain ⟨hneq, _⟩ := (Finset.mem_filter.mp hx).2
      exact hneq rfl
    have hdisj : ∀ {x y : {v : α // v ≠ s}}, ¬ H.Reachable x y → Disjoint (comp x) (comp y) := by
      intro x y hxy
      rw [Finset.disjoint_left]
      intro w hwx hwy
      obtain ⟨hw1, hr1⟩ := (Finset.mem_filter.mp hwx).2
      obtain ⟨hw2, hr2⟩ := (Finset.mem_filter.mp hwy).2
      exact hxy (hr1.trans hr2.symm)
    have hdisj12 : Disjoint C₁ C₂ := hdisj hab
    have hdisj13 : Disjoint C₁ C₃ := hdisj hac
    have hdisj23 : Disjoint C₂ C₃ := hdisj hbc
    -- Partition each component by parity of `G.dist s w`
    let E (C : Finset α) : Finset α := C.filter fun w => Even (G.dist s w)
    let O (C : Finset α) : Finset α := C.filter fun w => ¬ Even (G.dist s w)
    have hEO_add : ∀ C : Finset α, (E C).card + (O C).card = C.card := fun C =>
      Finset.card_filter_add_card_filter_not (s := C) (p := fun w => Even (G.dist s w))
    -- Adjacent vertex in each component
    obtain ⟨u₁, hu₁, hr₁, hadj₁⟩ := exists_adj_in_component_of_connected G hG s a
    obtain ⟨u₂, hu₂, hr₂, hadj₂⟩ := exists_adj_in_component_of_connected G hG s b
    obtain ⟨u₃, hu₃, hr₃, hadj₃⟩ := exists_adj_in_component_of_connected G hG s c
    have hu₁_mem : u₁ ∈ C₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁, hr₁⟩
    have hu₂_mem : u₂ ∈ C₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂, hr₂⟩
    have hu₃_mem : u₃ ∈ C₃ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₃, hr₃⟩
    have hO_pos : ∀ {C : Finset α} {u : α}, u ∈ C → G.Adj s u → 1 ≤ (O C).card := by
      intro C u hu hsu
      apply Finset.card_pos.mpr
      refine ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
      rw [G.dist_eq_one_iff_adj.mpr hsu]
      exact Nat.not_even_one
    have ho₁_pos : 1 ≤ (O C₁).card := hO_pos hu₁_mem hadj₁
    have ho₂_pos : 1 ≤ (O C₂).card := hO_pos hu₂_mem hadj₂
    have ho₃_pos : 1 ≤ (O C₃).card := hO_pos hu₃_mem hadj₃
    -- Bound 1: `|E C₁| + |E C₂| + |E C₃| ≤ σ` from `distEven G s ≤ 1 + σ`
    have hE_sum : (E C₁).card + (E C₂).card + (E C₃).card ≤ σ := by
      have hds := _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189.distEven_le_of_max_le G hσ s
      unfold distEven at hds
      let S := insert s (E C₁ ∪ (E C₂ ∪ E C₃))
      have hsub : S ⊆ Finset.univ.filter fun w => Even (G.dist s w) := by
        intro w hw
        simp only [S, Finset.mem_insert, Finset.mem_union] at hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hw with rfl | h1 | h2 | h3
        · exact ⟨0, by simp [SimpleGraph.dist_self]⟩
        · exact (Finset.mem_filter.mp h1).2
        · exact (Finset.mem_filter.mp h2).2
        · exact (Finset.mem_filter.mp h3).2
      have hnot_s : s ∉ E C₁ ∪ (E C₂ ∪ E C₃) := by
        simp only [Finset.mem_union, not_or]
        exact ⟨fun h => hs_not a (Finset.mem_filter.mp h).1,
               fun h => hs_not b (Finset.mem_filter.mp h).1,
               fun h => hs_not c (Finset.mem_filter.mp h).1⟩
      have hd_23 : Disjoint (E C₂) (E C₃) :=
        hdisj23.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hd_1_23 : Disjoint (E C₁) (E C₂ ∪ E C₃) := by
        rw [Finset.disjoint_union_right]
        exact ⟨hdisj12.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
               hdisj13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩
      have hcardS : S.card = 1 + ((E C₁).card + ((E C₂).card + (E C₃).card)) := by
        rw [Finset.card_insert_of_notMem hnot_s,
            Finset.card_union_of_disjoint hd_1_23,
            Finset.card_union_of_disjoint hd_23]
        omega
      have hle := Finset.card_le_card hsub
      omega
    -- Bound 2: for any `i ≠ j ≠ k`, `|O C_j| + |O C_k| ≤ σ` from `distEven G u_i ≤ 1 + σ`
    have hO_pair : ∀ (x y z : {v : α // v ≠ s}) (ux : α) (hux : ux ≠ s),
        H.Reachable x ⟨ux, hux⟩ → G.Adj s ux →
        ¬ H.Reachable x y → ¬ H.Reachable x z → ¬ H.Reachable y z →
        (O (comp y)).card + (O (comp z)).card ≤ σ := by
      intro x y z ux hux hrx hadjx hxy hxz hyz
      have hdu := _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189.distEven_le_of_max_le G hσ ux
      unfold distEven at hdu
      let S := insert ux (O (comp y) ∪ O (comp z))
      have hsub : S ⊆ Finset.univ.filter fun w => Even (G.dist ux w) := by
        intro w hw
        simp only [S, Finset.mem_insert, Finset.mem_union] at hw
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hw with rfl | hyw | hzw
        · exact ⟨0, by simp [SimpleGraph.dist_self]⟩
        · have hw_c := (Finset.mem_filter.mp hyw).1
          have hw_odd := (Finset.mem_filter.mp hyw).2
          obtain ⟨hw_ne, hrw⟩ := (Finset.mem_filter.mp hw_c).2
          have hnot_uw : ¬ H.Reachable ⟨ux, hux⟩ ⟨w, hw_ne⟩ := fun h =>
            hxy (hrx.trans (h.trans hrw.symm))
          rw [dist_eq_one_add_dist_across_cut G hG s hux hw_ne hadjx hnot_uw]
          rw [Nat.not_even_iff_odd] at hw_odd
          obtain ⟨k, hk⟩ := hw_odd
          exact ⟨k + 1, by omega⟩
        · have hw_c := (Finset.mem_filter.mp hzw).1
          have hw_odd := (Finset.mem_filter.mp hzw).2
          obtain ⟨hw_ne, hrw⟩ := (Finset.mem_filter.mp hw_c).2
          have hnot_uw : ¬ H.Reachable ⟨ux, hux⟩ ⟨w, hw_ne⟩ := fun h =>
            hxz (hrx.trans (h.trans hrw.symm))
          rw [dist_eq_one_add_dist_across_cut G hG s hux hw_ne hadjx hnot_uw]
          rw [Nat.not_even_iff_odd] at hw_odd
          obtain ⟨k, hk⟩ := hw_odd
          exact ⟨k + 1, by omega⟩
      have hux_not : ux ∉ O (comp y) ∪ O (comp z) := by
        simp only [Finset.mem_union, not_or]
        constructor
        · intro h
          obtain ⟨_, hrw⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          exact hxy (hrx.trans hrw.symm)
        · intro h
          obtain ⟨_, hrw⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
          exact hxz (hrx.trans hrw.symm)
      have hd_yz : Disjoint (O (comp y)) (O (comp z)) :=
        (hdisj hyz).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hcardS : S.card = 1 + ((O (comp y)).card + (O (comp z)).card) := by
        rw [Finset.card_insert_of_notMem hux_not, Finset.card_union_of_disjoint hd_yz]
        omega
      have hle := Finset.card_le_card hsub
      omega
    have hO23 : (O C₂).card + (O C₃).card ≤ σ := hO_pair a b c u₁ hu₁ hr₁ hadj₁ hab hac hbc
    have hO13 : (O C₁).card + (O C₃).card ≤ σ :=
      hO_pair b a c u₂ hu₂ hr₂ hadj₂ (fun h => hab h.symm) hbc hac
    have hO12 : (O C₁).card + (O C₂).card ≤ σ :=
      hO_pair c a b u₃ hu₃ hr₃ hadj₃ (fun h => hac h.symm) (fun h => hbc h.symm) hab
    -- Degree bound inside any component `comp x`: every `v ∈ comp x` has `G.degree v ≤ (comp x).card`,
    -- and equality forces `G.Adj s v`!
    have hdeg_comp : ∀ (x : {v : α // v ≠ s}) (v : α), v ∈ comp x →
        G.degree v ≤ (comp x).card ∧ (G.degree v = (comp x).card → G.Adj s v) := by
      intro x v hv
      obtain ⟨hv_ne, hrv⟩ := (Finset.mem_filter.mp hv).2
      have hsub : G.neighborFinset v ⊆ insert s ((comp x).erase v) := by
        intro w hw
        have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
        by_cases hws : w = s
        · subst hws; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hvw).symm, ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws, ?_⟩
          have hadj_h : H.Adj ⟨v, hv_ne⟩ ⟨w, hws⟩ := hvw
          exact hrv.trans hadj_h.reachable
      have hs_not_er : s ∉ (comp x).erase v := fun h => hs_not x (Finset.mem_of_mem_erase h)
      have hcard_rhs : (insert s ((comp x).erase v)).card = (comp x).card := by
        rw [Finset.card_insert_of_notMem hs_not_er, Finset.card_erase_of_mem hv]
        have hpos : 1 ≤ (comp x).card := Finset.card_pos.mpr ⟨v, hv⟩
        omega
      refine ⟨?_, ?_⟩
      · rw [← G.card_neighborFinset_eq_degree, ← hcard_rhs]
        exact Finset.card_le_card hsub
      · intro heq
        have heq_set : G.neighborFinset v = insert s ((comp x).erase v) := by
          apply Finset.eq_of_subset_of_card_le hsub
          rw [hcard_rhs, G.card_neighborFinset_eq_degree, heq]
        have hs_mem : s ∈ G.neighborFinset v := by
          rw [heq_set]; exact Finset.mem_insert_self _ _
        exact ((G.mem_neighborFinset v s).mp hs_mem).symm
    -- Now use `exists_min_vertex_and_secondSmallestDegree`: at most one vertex `u₀` has `deg < σ`!
    obtain ⟨u₀, _, hge_σ, _⟩ :=
      _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189.exists_min_vertex_and_secondSmallestDegree G
    have hEO1 := hEO_add C₁
    have hEO2 := hEO_add C₂
    have hEO3 := hEO_add C₃
    have hle12 : C₁.card ≤ C₂.card := hle_ab
    have hle23 : C₂.card ≤ C₃.card := hle_bc
    -- Case split: either `σ ≤ C₁.card` (holds whenever `u₀ ∉ C₁` or `2 ≤ C₁.card`), or `C₁.card = 1 ∧ u₀ ∈ C₁`.
    by_cases hσ_le_C1 : σ ≤ C₁.card
    · -- Then `E(C₁) + C₂ + C₃ ≤ 2σ ≤ 2 C₁` forces `C₁ = C₂ = C₃ = σ`, `E = 0`, `O = σ`, `2σ ≤ σ`, contradiction!
      have hE1_0 : (E C₁).card = 0 := by omega
      have hC1_eq : C₁.card = σ := by omega
      have hC2_eq : C₂.card = σ := by omega
      have hC3_eq : C₃.card = σ := by omega
      have hE2_0 : (E C₂).card = 0 := by omega
      have hE3_0 : (E C₃).card = 0 := by omega
      omega
    · -- Since `¬ σ ≤ C₁.card`, every `v ∈ C₁` must equal `u₀` (else `σ ≤ G.degree v ≤ C₁.card`)!
      have hu₀_in_C1 : u₀ ∈ C₁ := by
        by_contra hnot
        have h1 : σ ≤ G.degree u₁ := hge_σ u₁ (fun h => hnot (h ▸ hu₁_mem))
        have h2 : G.degree u₁ ≤ C₁.card := (hdeg_comp a u₁ hu₁_mem).1
        omega
      -- Therefore `u₀ ∉ C₂` and `u₀ ∉ C₃`!
      have hu₀_not_C2 : u₀ ∉ C₂ := Finset.disjoint_left.mp hdisj12 hu₀_in_C1
      have hu₀_not_C3 : u₀ ∉ C₃ := Finset.disjoint_left.mp hdisj13 hu₀_in_C1
      have hσ_le_C2 : σ ≤ C₂.card :=
        le_trans (hge_σ u₂ (fun h => hu₀_not_C2 (h ▸ hu₂_mem))) (hdeg_comp b u₂ hu₂_mem).1
      -- Add `E C₂ + E C₃ ≤ σ` and `O C₂ + O C₃ ≤ σ` -> `C₂ + C₃ ≤ 2σ ≤ 2 C₂` -> `C₂ = C₃ = σ`!
      have hC2_eq : C₂.card = σ := by omega
      have hC3_eq : C₃.card = σ := by omega
      -- Every vertex in `C₂` has `deg ≥ σ = C₂.card`, so `G.Adj s v`, hence `E C₂ = ∅`!
      have hE2_0 : (E C₂).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv
        have hv_ne : v ≠ u₀ := fun h => hu₀_not_C2 (h ▸ hv)
        have h1 : σ ≤ G.degree v := hge_σ v hv_ne
        have ⟨h2, h3⟩ := hdeg_comp b v hv
        have h2' : G.degree v ≤ C₂.card := h2
        have hadj := h3 (by change G.degree v = C₂.card; omega)
        rw [G.dist_eq_one_iff_adj.mpr hadj]
        exact Nat.not_even_one
      have hE3_0 : (E C₃).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv
        have hv_ne : v ≠ u₀ := fun h => hu₀_not_C3 (h ▸ hv)
        have h1 : σ ≤ G.degree v := hge_σ v hv_ne
        have ⟨h2, h3⟩ := hdeg_comp c v hv
        have h2' : G.degree v ≤ C₃.card := h2
        have hadj := h3 (by change G.degree v = C₃.card; omega)
        rw [G.dist_eq_one_iff_adj.mpr hadj]
        exact Nat.not_even_one
      omega
  -- Sort `(x₁, x₂, x₃)` by component size and apply `hmain`!
  rcases le_total (comp x₁).card (comp x₂).card with h12c | h21c
  · rcases le_total (comp x₂).card (comp x₃).card with h23c | h32c
    · exact hmain x₁ x₂ x₃ h12 h13 h23 h12c h23c
    · rcases le_total (comp x₁).card (comp x₃).card with h13c | h31c
      · exact hmain x₁ x₃ x₂ h13 h12 (fun h => h23 h.symm) h13c h32c
      · exact hmain x₃ x₁ x₂ (fun h => h13 h.symm) (fun h => h23 h.symm) h12 h31c h12c
  · rcases le_total (comp x₁).card (comp x₃).card with h13c | h31c
    · exact hmain x₂ x₁ x₃ (fun h => h12 h.symm) h23 h13 h21c h13c
    · rcases le_total (comp x₂).card (comp x₃).card with h23c | h32c
      · exact hmain x₂ x₃ x₁ h23 (fun h => h12 h.symm) (fun h => h13 h.symm) h23c h31c
      · exact hmain x₃ x₂ x₁ (fun h => h23 h.symm) (fun h => h13 h.symm) (fun h => h12 h.symm) h32c h21c

end CutVertexBound

end WrittenOnTheWallII.GraphConjecture189
