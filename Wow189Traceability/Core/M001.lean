/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs

@[expose] public section

namespace Wow189Traceability.Core.M001

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph Finset

section BasicBounds

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Unpack the main hypothesis of `conjecture189` to a pointwise bound on `distEven G v`. -/
lemma distEven_le_of_max_le [Nonempty α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (v : α) : distEven G v ≤ 1 + secondSmallestDegree G := by
  have hmem : distEven G v ∈ Finset.univ.image (distEven G) :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  exact le_trans (Finset.le_max' _ _ hmem) hσ

/-- Every neighbor of `v` is at distance 1 from `v`, which is odd, so `N(v)` is disjoint from
the even-distance set of `v`. -/
lemma disjoint_distEven_neighborFinset (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    Disjoint (Finset.univ.filter fun w => Even (G.dist v w)) (G.neighborFinset v) := by
  classical
  rw [Finset.disjoint_left]
  intro w hw_even hw_nbr
  have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw_nbr
  have hdist : G.dist v w = 1 := G.dist_eq_one_iff_adj.mpr hadj
  have heven : Even (G.dist v w) := (Finset.mem_filter.mp hw_even).2
  rw [hdist] at heven
  exact Nat.not_even_one heven

/-- For every vertex `v`, `distEven G v + G.degree v ≤ Fintype.card α`. -/
lemma distEven_add_degree_le_card (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    distEven G v + G.degree v ≤ Fintype.card α := by
  classical
  unfold distEven
  rw [← G.card_neighborFinset_eq_degree]
  rw [← Finset.card_union_of_disjoint (disjoint_distEven_neighborFinset G v)]
  exact Finset.card_le_univ _

/-- If every vertex is at distance at most 2 from `v` (in a connected graph, e.g. `diam ≤ 2`),
then `distEven G v + G.degree v = Fintype.card α`. -/
lemma distEven_add_degree_eq_card_of_dist_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (v : α) (h2 : ∀ w : α, G.dist v w ≤ 2) :
    distEven G v + G.degree v = Fintype.card α := by
  classical
  unfold distEven
  rw [← G.card_neighborFinset_eq_degree]
  rw [← Finset.card_union_of_disjoint (disjoint_distEven_neighborFinset G v)]
  have hunion :
      (Finset.univ.filter fun w => Even (G.dist v w)) ∪ G.neighborFinset v = Finset.univ := by
    ext w
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      G.mem_neighborFinset, iff_true]
    have hd : G.dist v w ≤ 2 := h2 w
    interval_cases hdw : G.dist v w
    · left; exact ⟨0, rfl⟩
    · right
      exact G.dist_eq_one_iff_adj.mp hdw
    · left; exact ⟨1, rfl⟩
  rw [hunion, Finset.card_univ]

/-- Structural characterization of `secondSmallestDegree G` for any nontrivial finite graph:
there is a minimum-degree vertex `u₀` such that every other vertex has degree at least
`secondSmallestDegree G`, `G.degree u₀ ≤ secondSmallestDegree G`, and some `v₀ ≠ u₀` achieves
`G.degree v₀ = secondSmallestDegree G`. -/
lemma exists_min_vertex_and_secondSmallestDegree [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ u₀ : α,
      G.degree u₀ ≤ secondSmallestDegree G ∧
      (∀ v : α, v ≠ u₀ → secondSmallestDegree G ≤ G.degree v) ∧
      (∃ v₀ : α, v₀ ≠ u₀ ∧ G.degree v₀ = secondSmallestDegree G) := by
  classical
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := α))
  obtain ⟨a, b, tail, hds⟩ : ∃ a b tail, ds = a :: b :: tail := by
    cases h : ds with
    | nil => simp [h] at hlen
    | cons a rest =>
      cases hrest : rest with
      | nil => simp [h, hrest] at hlen
      | cons b tail => exact ⟨a, b, tail, rfl⟩
  have hb_eq : secondSmallestDegree G = b := by
    simp [secondSmallestDegree, ds, hds]
  have hsorted : ds.Pairwise (· ≤ ·) := by
    simp [ds, degreeSequence]
  have hab : a ≤ b := by
    simpa [hds] using hsorted.rel_get_of_lt (a := ⟨0, by simp [hds]⟩)
      (b := ⟨1, by simp [hds]⟩) (by simp)
  have hcoeds : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : α => G.degree v) := by
    simp [ds, degreeSequence]
  -- Count of elements `< b` in `ds` is at most 1 (only possibly `a`).
  have htail_ge : ∀ x ∈ b :: tail, b ≤ x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_rfl
    · have hp2 : (b :: tail).Pairwise (· ≤ ·) := (List.pairwise_cons.mp (hds ▸ hsorted)).2
      exact (List.pairwise_cons.mp hp2).1 x hxt
  -- Extract `u₀` with `G.degree u₀ = a`
  have ha_mem : a ∈ Finset.univ.val.map (fun v : α => G.degree v) := by
    rw [← hcoeds, hds]
    simp
  obtain ⟨u₀, -, hu₀⟩ := Multiset.mem_map.mp ha_mem
  -- Show there is `v₀ ≠ u₀` with `G.degree v₀ = b`
  have hb_in_erase : b ∈ (Finset.univ.erase u₀).val.map (fun v : α => G.degree v) := by
    have h1 : (Finset.univ.val.map (fun v : α => G.degree v)).erase a =
        ((Finset.univ.erase u₀).val.map (fun v : α => G.degree v)) := by
      have hmem_u₀ : u₀ ∈ Finset.univ.val := Finset.mem_univ u₀
      conv_lhs => rw [← Multiset.cons_erase hmem_u₀, Multiset.map_cons, hu₀, Multiset.erase_cons_head]
      rfl
    have h2 : (Finset.univ.val.map (fun v : α => G.degree v)).erase a = ↑(b :: tail) := by
      rw [← hcoeds, hds]
      simp
    rw [← h1, h2]
    simp
  obtain ⟨v₀, hv₀_mem, hv₀_deg⟩ := Multiset.mem_map.mp hb_in_erase
  have hv₀_ne : v₀ ≠ u₀ := (Finset.mem_erase.mp hv₀_mem).1
  refine ⟨u₀, ?_, ?_, v₀, hv₀_ne, ?_⟩
  · rw [hu₀, hb_eq]; exact hab
  · intro v hv
    have hv_mem : G.degree v ∈ (Finset.univ.erase u₀).val.map (fun w : α => G.degree w) :=
      Multiset.mem_map.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, rfl⟩
    have h1 : (Finset.univ.val.map (fun w : α => G.degree w)).erase a =
        ((Finset.univ.erase u₀).val.map (fun w : α => G.degree w)) := by
      have hmem_u₀ : u₀ ∈ Finset.univ.val := Finset.mem_univ u₀
      conv_lhs => rw [← Multiset.cons_erase hmem_u₀, Multiset.map_cons, hu₀, Multiset.erase_cons_head]
      rfl
    have h2 : (Finset.univ.val.map (fun w : α => G.degree w)).erase a = ↑(b :: tail) := by
      rw [← hcoeds, hds]
      simp
    rw [← h1, h2] at hv_mem
    rw [hb_eq]
    exact htail_ge _ (Multiset.mem_coe.mp hv_mem)
  · rw [hv₀_deg, hb_eq]

/-- For any two distinct vertices `u ≠ v`, at least one has degree `≥ secondSmallestDegree G`. -/
lemma secondSmallestDegree_le_max_degree [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] {u v : α} (huv : u ≠ v) :
    secondSmallestDegree G ≤ max (G.degree u) (G.degree v) := by
  obtain ⟨u₀, _, hge, _⟩ := exists_min_vertex_and_secondSmallestDegree G
  by_cases hu : u = u₀
  · subst hu
    exact le_trans (hge v huv.symm) (le_max_right _ _)
  · exact le_trans (hge u hu) (le_max_left _ _)

/-- For any two distinct vertices `u ≠ v`, the sum of their degrees is at least `G.degree u₀ + σ(G)`
where `u₀` is a minimum-degree vertex. -/
lemma degree_add_degree_ge_of_min [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] :
    ∃ u₀ : α, ∀ u v : α, u ≠ v → G.degree u₀ + secondSmallestDegree G ≤ G.degree u + G.degree v := by
  obtain ⟨u₀, hu₀_le, hge, _⟩ := exists_min_vertex_and_secondSmallestDegree G
  refine ⟨u₀, fun u v huv => ?_⟩
  by_cases hu : u = u₀
  · subst hu
    have hv := hge v huv.symm
    omega
  · by_cases hv : v = u₀
    · subst hv
      have hu' := hge u hu
      omega
    · have hu' := hge u hu
      have hv' := hge v hv
      omega

end BasicBounds

end WrittenOnTheWallII.GraphConjecture189
