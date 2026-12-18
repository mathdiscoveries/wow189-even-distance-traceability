/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability

/-!
# Sanity Checks for `Wow189Traceability`

Positive, negative, and non-vacuity checks referencing `SimpleGraph.degreeSequence`,
`SimpleGraph.secondSmallestDegree`, and `SimpleGraph.distEven` on concrete finite graphs.
-/

@[expose] public section

namespace Wow189Traceability.Sanity

open SimpleGraph Finset

/-! ## Bounds on the Spec invariants used by the witnesses -/

/-- A vertex's even-distance count misses its neighbours (they sit at distance `1`). -/
theorem distEven_le_card_sub_degree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    SimpleGraph.distEven G v ≤ Fintype.card α - G.degree v := by
  unfold SimpleGraph.distEven
  rw [← G.card_neighborFinset_eq_degree, ← Finset.card_compl]
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rw [Finset.mem_compl, SimpleGraph.mem_neighborFinset]
  intro hadj
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hw
  exact Nat.not_even_one hw

/-- In a connected graph with a proper 2-colouring, every vertex at even distance from `v`
has `v`'s colour, so `SimpleGraph.distEven` is at most `v`'s colour class. -/
theorem distEven_le_color_class {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hG : G.Connected) (c : α → Bool)
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) (v : α) :
    SimpleGraph.distEven G v ≤ (Finset.univ.filter fun w => c w = c v).card := by
  have key : ∀ {x y : α} (p : G.Walk x y), (Even p.length ↔ c x = c y) := by
    intro x y p
    induction p with
    | nil => simp
    | @cons x y z h p ih =>
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih]
      have hxy := hc x y h
      revert hxy
      generalize c x = a
      generalize c y = b
      generalize c z = d
      revert a b d
      decide
  unfold SimpleGraph.distEven
  apply Finset.card_le_card
  intro w hw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v w
  rw [← hp, key] at hw
  exact hw.symm

/-- On at least two vertices, `SimpleGraph.secondSmallestDegree` is the degree of a vertex. -/
theorem secondSmallestDegree_mem {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : 1 < Fintype.card α) :
    ∃ v, SimpleGraph.secondSmallestDegree G = G.degree v := by
  unfold SimpleGraph.secondSmallestDegree SimpleGraph.degreeSequence
  have hlen : 1 < ((Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)).length := by
    rw [Multiset.length_sort, Multiset.card_map]
    simpa using h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
  have hm := List.getElem_mem hlen
  rw [Multiset.mem_sort, Multiset.mem_map] at hm
  obtain ⟨v, _, hv⟩ := hm
  exact ⟨v, hv.symm⟩

/-- A lower bound on every degree bounds `SimpleGraph.secondSmallestDegree` from below. -/
theorem le_secondSmallestDegree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (h1 : 1 < Fintype.card α)
    (hmin : ∀ v, k ≤ G.degree v) : k ≤ SimpleGraph.secondSmallestDegree G := by
  obtain ⟨v, hv⟩ := secondSmallestDegree_mem G h1
  rw [hv]
  exact hmin v

/-- On a `k`-regular graph, `SimpleGraph.secondSmallestDegree` is `k`. -/
theorem secondSmallestDegree_of_regular {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (h1 : 1 < Fintype.card α)
    (hreg : ∀ v, G.degree v = k) : SimpleGraph.secondSmallestDegree G = k := by
  obtain ⟨v, hv⟩ := secondSmallestDegree_mem G h1
  rw [hv, hreg]

/-- Minimum degree `k` with `n ≤ 2k + 1` gives the WOWII #189 bound at every vertex. -/
theorem forall_distEven_le_of_minDegree {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (h1 : 1 < Fintype.card α)
    (hmin : ∀ v, k ≤ G.degree v) (hk : Fintype.card α ≤ 2 * k + 1) :
    ∀ v, SimpleGraph.distEven G v ≤ 1 + SimpleGraph.secondSmallestDegree G := by
  intro v
  have h := distEven_le_card_sub_degree G v
  have hs := le_secondSmallestDegree G k h1 hmin
  have hv := hmin v
  omega

/-- The pointwise bound gives the `max'` form of the WOWII #189 hypothesis. -/
theorem distEven_max_le_of_forall {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : ∀ v, SimpleGraph.distEven G v ≤ 1 + SimpleGraph.secondSmallestDegree G) :
    (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
      1 + SimpleGraph.secondSmallestDegree G := by
  apply Finset.max'_le
  intro y hy
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
  exact h v

/-! ## Definition tests -/

/-- Positive check: `SimpleGraph.degreeSequence` on `K_3` is `[2, 2, 2]`. -/
theorem sanity_pos_k3_degreeSequence :
    SimpleGraph.degreeSequence (⊤ : SimpleGraph (Fin 3)) = [2, 2, 2] := by
  unfold SimpleGraph.degreeSequence
  have hmap : Finset.univ.val.map (fun v : Fin 3 => (⊤ : SimpleGraph (Fin 3)).degree v) =
      (2 ::ₘ 2 ::ₘ {2} : Multiset ℕ) := by
    decide
  rw [hmap, Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_singleton]
  all_goals decide

/-- Negative check: `SimpleGraph.degreeSequence` on `K_3` is not `[2, 2]`. -/
theorem sanity_neg_k3_degreeSequence :
    SimpleGraph.degreeSequence (⊤ : SimpleGraph (Fin 3)) ≠ [2, 2] := by
  rw [sanity_pos_k3_degreeSequence]
  decide

/-- Positive check: on `K_3`, `SimpleGraph.secondSmallestDegree` equals `2`. -/
theorem sanity_pos_k3_secondSmallestDegree :
    SimpleGraph.secondSmallestDegree (⊤ : SimpleGraph (Fin 3)) = 2 := by
  unfold SimpleGraph.secondSmallestDegree
  rw [sanity_pos_k3_degreeSequence]
  rfl

/-- Negative check: on the empty graph on `Fin 3`, `SimpleGraph.secondSmallestDegree ≠ 2`. -/
theorem sanity_neg_bot3_secondSmallestDegree :
    SimpleGraph.secondSmallestDegree (⊥ : SimpleGraph (Fin 3)) ≠ 2 := by
  unfold SimpleGraph.secondSmallestDegree SimpleGraph.degreeSequence
  have hmap : Finset.univ.val.map (fun v : Fin 3 => (⊥ : SimpleGraph (Fin 3)).degree v) =
      (0 ::ₘ 0 ::ₘ {0} : Multiset ℕ) := by
    decide
  rw [hmap, Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_singleton]
  all_goals decide

/-- Positive check: on `K_3`, `SimpleGraph.distEven` equals `1` at every vertex. -/
theorem sanity_pos_k3_distEven (v : Fin 3) :
    SimpleGraph.distEven (⊤ : SimpleGraph (Fin 3)) v = 1 := by
  unfold SimpleGraph.distEven
  have hfilt : (Finset.univ.filter fun w : Fin 3 =>
      Even ((⊤ : SimpleGraph (Fin 3)).dist v w)) = {v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hvw : w = v
    · subst hvw; simp [SimpleGraph.dist_self]
    · have hadj : (⊤ : SimpleGraph (Fin 3)).Adj v w := fun h => hvw h.symm
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      simp [hvw]
  rw [hfilt, Finset.card_singleton]

/-- Positive check: `SimpleGraph.distEven` is strictly positive on every finite graph. -/
theorem sanity_pos_distEven_pos {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (v : α) : 0 < SimpleGraph.distEven G v := by
  unfold SimpleGraph.distEven
  exact Finset.card_pos.mpr
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by simp [SimpleGraph.dist_self]⟩⟩⟩

/-- Negative check: on `K_3`, `SimpleGraph.distEven` is not `2`. -/
theorem sanity_neg_k3_distEven_ne_two :
    SimpleGraph.distEven (⊤ : SimpleGraph (Fin 3)) 0 ≠ 2 := by
  rw [sanity_pos_k3_distEven]
  decide

/-- Positive check: `K_3` satisfies the WOWII #189 even-distance hypothesis. -/
theorem sanity_pos_k3_wow189 :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧
    (Finset.univ.image (SimpleGraph.distEven (⊤ : SimpleGraph (Fin 3)))).max' (by simp) ≤
      1 + SimpleGraph.secondSmallestDegree (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨SimpleGraph.connected_top, ?_⟩
  rw [sanity_pos_k3_secondSmallestDegree]
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
  rw [sanity_pos_k3_distEven]
  omega

/-- Concrete claw graph `K_{1,3}` on `Fin 4`. -/
abbrev clawGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun u v => (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0))

/-- Negative check: `K_{1, 3}` violates `max_v distEven(v) ≤ 1 + σ(G)`. -/
theorem sanity_neg_claw_violates_wow189 :
    ¬ ((Finset.univ.image (SimpleGraph.distEven clawGraph)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree clawGraph) := by
  have hσ : SimpleGraph.secondSmallestDegree clawGraph = 1 := by
    unfold SimpleGraph.secondSmallestDegree SimpleGraph.degreeSequence
    have hmap : Finset.univ.val.map (fun v : Fin 4 => clawGraph.degree v) =
        (1 ::ₘ 1 ::ₘ 1 ::ₘ {3} : Multiset ℕ) := by
      decide
    rw [hmap, Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_cons,
      Multiset.sort_singleton]
    all_goals decide
  have hd : ∀ w : Fin 4, w ≠ 0 → w ≠ 1 → clawGraph.dist 1 w = 2 := by
    intro w hw0 hw1
    have h0w : clawGraph.Adj 0 w := by
      rw [SimpleGraph.fromRel_adj]
      exact ⟨Ne.symm hw0, Or.inl (Or.inl ⟨rfl, hw0⟩)⟩
    have hp : clawGraph.Walk 1 w :=
      .cons (by decide : clawGraph.Adj 1 0) (.cons h0w .nil)
    have hle : clawGraph.dist 1 w ≤ 2 := by
      have h := SimpleGraph.dist_le (SimpleGraph.Walk.cons (by decide : clawGraph.Adj 1 0)
        (SimpleGraph.Walk.cons h0w SimpleGraph.Walk.nil))
      simpa using h
    have hpos : 0 < clawGraph.dist 1 w :=
      SimpleGraph.Reachable.pos_dist_of_ne ⟨hp⟩ (Ne.symm hw1)
    have hne1 : clawGraph.dist 1 w ≠ 1 := fun h =>
      absurd (SimpleGraph.dist_eq_one_iff_adj.mp h) (by simp [hw0])
    omega
  have hde1 : 3 ≤ SimpleGraph.distEven clawGraph 1 := by
    unfold SimpleGraph.distEven
    have hsub : ({1, 2, 3} : Finset (Fin 4)) ⊆
        Finset.univ.filter (fun w => Even (clawGraph.dist 1 w)) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl | rfl
      · simp [SimpleGraph.dist_self]
      · rw [hd 2 (by decide) (by decide)]; exact ⟨1, rfl⟩
      · rw [hd 3 (by decide) (by decide)]; exact ⟨1, rfl⟩
    have := Finset.card_le_card hsub
    simpa using this
  have hle : SimpleGraph.distEven clawGraph 1 ≤
      (Finset.univ.image (SimpleGraph.distEven clawGraph)).max' (by simp) :=
    Finset.le_max' _ _ (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)
  omega

/-! ## Concrete graphs for the hypothesis-satisfiability witnesses -/

/-- The path `0 - 1 - 2`. -/
abbrev path3 : SimpleGraph (Fin 3) := SimpleGraph.fromRel fun i j => i.val + 1 = j.val

/-- The wheel `W_4`: hub `0` joined to the rim cycle `1 - 2 - 3 - 4 - 1`. -/
abbrev wheel4 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j => i.val = 0 ∨ (i.val + j.val) % 2 = 1

/-- The cycle `C_n` on `ZMod n`. -/
abbrev cycZ (n : ℕ) : SimpleGraph (ZMod n) := SimpleGraph.fromRel fun a b => b = a + 1

/-- `K_2`: `σ = 1` and the WOWII #189 bound holds at every vertex. -/
theorem k2_spec :
    SimpleGraph.secondSmallestDegree (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      ∀ v, SimpleGraph.distEven (⊤ : SimpleGraph (Fin 2)) v ≤
        1 + SimpleGraph.secondSmallestDegree (⊤ : SimpleGraph (Fin 2)) := by
  have hdeg : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by decide
  exact ⟨secondSmallestDegree_of_regular _ 1 (by simp) hdeg,
    forall_distEven_le_of_minDegree _ 1 (by simp) (fun v => (hdeg v).ge) (by simp)⟩

/-- `K_2` satisfies the `max'` form of the WOWII #189 hypothesis. -/
theorem k2_bound :
    (Finset.univ.image (SimpleGraph.distEven (⊤ : SimpleGraph (Fin 2)))).max' (by simp) ≤
      1 + SimpleGraph.secondSmallestDegree (⊤ : SimpleGraph (Fin 2)) :=
  distEven_max_le_of_forall _ k2_spec.2

/-- `K_4`: `σ = 3` and the WOWII #189 bound holds at every vertex. -/
theorem k4_spec :
    SimpleGraph.secondSmallestDegree (⊤ : SimpleGraph (Fin 4)) = 3 ∧
      ∀ v, SimpleGraph.distEven (⊤ : SimpleGraph (Fin 4)) v ≤
        1 + SimpleGraph.secondSmallestDegree (⊤ : SimpleGraph (Fin 4)) := by
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by decide
  exact ⟨secondSmallestDegree_of_regular _ 3 (by simp) hdeg,
    forall_distEven_le_of_minDegree _ 3 (by simp) (fun v => (hdeg v).ge) (by simp)⟩

/-- `K_5`: `σ = 4` and the WOWII #189 bound holds at every vertex. -/
theorem k5_spec :
    SimpleGraph.secondSmallestDegree (⊤ : SimpleGraph (Fin 5)) = 4 ∧
      ∀ v, SimpleGraph.distEven (⊤ : SimpleGraph (Fin 5)) v ≤
        1 + SimpleGraph.secondSmallestDegree (⊤ : SimpleGraph (Fin 5)) := by
  have hdeg : ∀ v : Fin 5, (⊤ : SimpleGraph (Fin 5)).degree v = 4 := by decide
  exact ⟨secondSmallestDegree_of_regular _ 4 (by simp) hdeg,
    forall_distEven_le_of_minDegree _ 4 (by simp) (fun v => (hdeg v).ge) (by simp)⟩

/-- The path `P_3` is connected, has `σ ≥ 1`, and satisfies the WOWII #189 bound. -/
theorem path3_spec :
    path3.Connected ∧ 1 ≤ SimpleGraph.secondSmallestDegree path3 ∧
      ∀ v, SimpleGraph.distEven path3 v ≤ 1 + SimpleGraph.secondSmallestDegree path3 := by
  have hdeg : ∀ v : Fin 3, 1 ≤ path3.degree v := by decide
  have hadj : ∀ w : Fin 3, w ≠ 1 → path3.Adj 1 w := by decide
  refine ⟨?_, le_secondSmallestDegree _ 1 (by simp) hdeg,
    forall_distEven_le_of_minDegree _ 1 (by simp) hdeg (by simp)⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := path3)).mpr ⟨1, fun w => ?_⟩
  by_cases hw : w = 1
  · subst hw; exact SimpleGraph.Reachable.refl _
  · exact (hadj w hw).reachable

/-- The wheel `W_4` is connected, has `σ ≥ 3`, and satisfies the WOWII #189 bound. -/
theorem wheel4_spec :
    wheel4.Connected ∧ 3 ≤ SimpleGraph.secondSmallestDegree wheel4 ∧
      ∀ v, SimpleGraph.distEven wheel4 v ≤ 1 + SimpleGraph.secondSmallestDegree wheel4 := by
  have hdeg : ∀ v : Fin 5, 3 ≤ wheel4.degree v := by decide
  have hadj : ∀ w : Fin 5, w ≠ 0 → wheel4.Adj 0 w := by decide
  refine ⟨?_, le_secondSmallestDegree _ 3 (by simp) hdeg,
    forall_distEven_le_of_minDegree _ 3 (by simp) hdeg (by simp)⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := wheel4)).mpr ⟨0, fun w => ?_⟩
  by_cases hw : w = 0
  · subst hw; exact SimpleGraph.Reachable.refl _
  · exact (hadj w hw).reachable

/-- `C_5` is connected, `2`-regular (`σ = 2`), and satisfies the WOWII #189 bound. -/
theorem cyc5_spec :
    (cycZ 5).Connected ∧ SimpleGraph.secondSmallestDegree (cycZ 5) = 2 ∧
      ∀ v, SimpleGraph.distEven (cycZ 5) v ≤ 1 + SimpleGraph.secondSmallestDegree (cycZ 5) := by
  have hdeg : ∀ v : ZMod 5, (cycZ 5).degree v = 2 := by decide
  have hsucc : ∀ a : ZMod 5, (cycZ 5).Adj a (a + 1) := by decide
  refine ⟨?_, secondSmallestDegree_of_regular _ 2 (by simp) hdeg,
    forall_distEven_le_of_minDegree _ 2 (by simp) (fun v => (hdeg v).ge) (by simp)⟩
  have hr : ∀ m : ℕ, (cycZ 5).Reachable 0 (m : ZMod 5) := by
    intro m
    induction m with
    | zero => rw [Nat.cast_zero]
    | succ m ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [Nat.cast_succ]
      exact hsucc _
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := cycZ 5)).mpr ⟨0, fun w => ?_⟩
  have := hr w.val
  rwa [ZMod.natCast_zmod_val] at this

/-- `C_6` is connected, `2`-regular (`σ = 2`), and satisfies the WOWII #189 bound. -/
theorem cyc6_spec :
    (cycZ 6).Connected ∧ SimpleGraph.secondSmallestDegree (cycZ 6) = 2 ∧
      ∀ v, SimpleGraph.distEven (cycZ 6) v ≤ 1 + SimpleGraph.secondSmallestDegree (cycZ 6) := by
  have hdeg : ∀ v : ZMod 6, (cycZ 6).degree v = 2 := by decide
  have hsucc : ∀ a : ZMod 6, (cycZ 6).Adj a (a + 1) := by decide
  have hσ := secondSmallestDegree_of_regular (cycZ 6) 2 (by simp) hdeg
  have hconn : (cycZ 6).Connected := by
    have hr : ∀ m : ℕ, (cycZ 6).Reachable 0 (m : ZMod 6) := by
      intro m
      induction m with
      | zero => rw [Nat.cast_zero]
      | succ m ih =>
        refine ih.trans (SimpleGraph.Adj.reachable ?_)
        rw [Nat.cast_succ]
        exact hsucc _
    refine (SimpleGraph.connected_iff_exists_forall_reachable (G := cycZ 6)).mpr
      ⟨0, fun w => ?_⟩
    have := hr w.val
    rwa [ZMod.natCast_zmod_val] at this
  have hcol : ∀ u v : ZMod 6, (cycZ 6).Adj u v →
      decide (u.val % 2 = 0) ≠ decide (v.val % 2 = 0) := by decide
  have hcard : ∀ v : ZMod 6, (Finset.univ.filter fun w : ZMod 6 =>
      decide (w.val % 2 = 0) = decide (v.val % 2 = 0)).card = 3 := by decide
  refine ⟨hconn, hσ, fun v => ?_⟩
  rw [hσ]
  exact (distEven_le_color_class (cycZ 6) hconn (fun a => decide (a.val % 2 = 0)) hcol v).trans
    (hcard v).le

/-! ## Hypothesis-satisfiability witnesses: one per compared theorem, of its exact `nonvacuity` type -/

theorem conjecture189_of_diam_le_two_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : ∀ u v, G.dist u v ≤ 2), True := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, fun u v => ?_, trivial⟩
  by_cases h : u = v
  · subst h; simp
  · rw [(SimpleGraph.dist_eq_one_iff_adj (G := (⊤ : SimpleGraph (Fin 2)))).mpr h]
    omega

theorem conjecture189_of_bipartite_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : ∃ c : α → Bool, ∀ u v, G.Adj u v → c u ≠ c v), True :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, ⟨fun u => decide (u = 0), by decide⟩, trivial⟩

theorem conjecture189_of_triangle_free_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : ∀ x y t, G.Adj x y → G.Adj y t → ¬ G.Adj x t), True :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, by decide, trivial⟩

theorem conjecture189_of_four_cycle_free_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : ∀ x y, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1), True :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, by decide, trivial⟩

theorem conjecture189_of_no_induced_two_edges_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : ∀ z s y t, G.Adj z s → G.Adj y t →
        G.Adj z y ∨ G.Adj z t ∨ G.Adj s y ∨ G.Adj s t), True :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, by decide, trivial⟩

theorem conjecture189_of_independence_at_most_three_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : G.indepNum ≤ 3), True := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, ?_, trivial⟩
  obtain ⟨s, hs⟩ := (⊤ : SimpleGraph (Fin 2)).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  exact (Finset.card_le_univ s).trans (by simp)

theorem conjecture189_of_order_and_second_degree_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : Fintype.card α ≤ 2 * SimpleGraph.secondSmallestDegree G + 1 +
        min G.minDegree ((SimpleGraph.secondSmallestDegree G + 1) / 2)), True := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, ?_, trivial⟩
  refine le_trans ?_ (Nat.le_add_right _ _)
  rw [k2_spec.1]
  simp

theorem conjecture189_of_edge_on_no_odd_cycle_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (u : α) (v : α) (_ : G.Adj u v)
      (_ : ∀ c : G.Walk u u, c.IsCycle → c.getVert 1 = v → Even c.length), True := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, 0, 1, by decide, fun c hc _ => ?_, trivial⟩
  exfalso
  have h3 := hc.isCircuit.three_le_length
  have hn := hc.support_nodup.length_le_card
  simp only [List.length_tail, SimpleGraph.Walk.length_support, Fintype.card_fin] at hn
  omega

theorem conjecture189_of_edge_tie_bound_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (u : α) (v : α) (_ : G.Adj u v)
      (_ : (Finset.univ.filter fun w => G.dist u w = G.dist v w).card ≤
        2 * (Finset.univ.filter fun w =>
          G.dist u w = G.dist v w ∧ Even (G.dist u w)).card + 1), True := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, 0, 1, by decide, ?_, trivial⟩
  have hd01 : (⊤ : SimpleGraph (Fin 2)).dist 0 1 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  have hd10 : (⊤ : SimpleGraph (Fin 2)).dist 1 0 = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by decide)
  refine le_trans (Finset.card_le_one.mpr ?_) (Nat.le_add_left _ _)
  intro a ha b _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  exfalso
  rcases (by decide : ∀ w : Fin 2, w = 0 ∨ w = 1) a with rfl | rfl
  · rw [SimpleGraph.dist_self, hd10] at ha
    exact absurd ha (by decide)
  · rw [SimpleGraph.dist_self, hd01] at ha
    exact absurd ha (by decide)

theorem conjecture189_of_block_graph_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ c, ∃ hx : x ≠ c, ∃ hy : y ≠ c,
        ¬ (G.induce {v | v ≠ c}).Reachable ⟨x, hx⟩ ⟨y, hy⟩), True :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, fun _ _ hxy hadj => (hadj hxy).elim, trivial⟩

theorem conjecture189_of_leaf_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (z : α) (_ : G.degree z = 1), True :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, 0, by decide, trivial⟩

theorem conjecture189_of_degree_sum_ge_card_sub_two_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : ∀ x y, x ≠ y → ¬ G.Adj x y → Fintype.card α ≤ G.degree x + G.degree y + 2),
      True :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, fun _ _ hxy hadj => (hadj hxy).elim, trivial⟩

theorem conjecture189_of_traceable_deletion_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (z : α) (_ : SimpleGraph.secondSmallestDegree G < 2 * G.degree z)
      (_ : ∃ (a b : {v : α // v ≠ z}) (q : (G.induce {v : α | v ≠ z}).Walk a b),
        q.IsHamiltonian), True := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, 0, ?_,
    ⟨⟨1, by decide⟩, ⟨1, by decide⟩, SimpleGraph.Walk.nil, fun x => ?_⟩, trivial⟩
  · rw [k2_spec.1]
    decide
  · obtain ⟨y, hy⟩ := x
    have hy1 : y = 1 := (by decide : ∀ y : Fin 2, y ≠ 0 → y = 1) y hy
    subst hy1
    simp

theorem conjecture189_of_path_missing_at_most_two_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : ∀ z, SimpleGraph.secondSmallestDegree G < 2 * G.degree z)
      (c : α) (d : α) (q : G.Walk c d) (_ : q.IsPath)
      (_ : Fintype.card α ≤ q.length + 3), True := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, ?_, 0, 0, SimpleGraph.Walk.nil,
    SimpleGraph.Walk.IsPath.nil, by simp, trivial⟩
  rw [k2_spec.1]
  decide

theorem longest_path_endpoints_cover_vertex_deletion_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (a : α) (b : α) (p : G.Walk a b) (_ : p.IsPath)
      (_ : ∀ u v (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
      (c : α) (_ : {v : α // v ≠ c}), True := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, 0, 1, .cons (by decide) .nil,
    (SimpleGraph.Walk.IsPath.nil).cons (by simp), fun u v q hq => ?_, 0, ⟨1, by decide⟩,
    trivial⟩
  have := hq.length_lt
  simp only [Fintype.card_fin] at this
  show q.length ≤ 1
  omega

theorem exists_longer_path_of_biclique_exterior_component_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : ∀ v, SimpleGraph.distEven G v ≤ 1 + SimpleGraph.secondSmallestDegree G)
      (a : α) (b : α) (p : G.Walk a b) (_ : p.IsPath)
      (L : Finset α) (R : Finset α) (_ : Disjoint L R) (_ : 2 ≤ L.card) (_ : 2 ≤ R.card)
      (_ : ∀ v ∈ L ∪ R, v ∉ p.support)
      (_ : ∀ v ∈ L, (G.neighborFinset v).filter (· ∉ p.support) = R)
      (_ : ∀ v ∈ R, (G.neighborFinset v).filter (· ∉ p.support) = L), True :=
  ⟨Fin 5, inferInstance, inferInstance, inferInstance, wheel4, inferInstance,
    wheel4_spec.1, wheel4_spec.2.2, 0, 0, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil,
    {1, 3}, {2, 4}, by decide, by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem longer_path_of_small_exterior_component_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : ∀ v, SimpleGraph.distEven G v ≤ 1 + SimpleGraph.secondSmallestDegree G)
      (_ : 2 ≤ SimpleGraph.secondSmallestDegree G)
      (a : α) (b : α) (p : G.Walk a b) (_ : p.IsPath) (C : Finset α) (z : α) (w : α)
      (_ : z ∈ C) (_ : w ∈ C) (_ : G.Adj z w) (_ : ∀ v ∈ C, v ∉ p.support)
      (_ : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C)
      (_ : C.card ≤ (SimpleGraph.secondSmallestDegree G + 1) / 2 ∨
        (C.card ≤ (SimpleGraph.secondSmallestDegree G + 1) / 2 + 1 ∧
          ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ¬ G.Adj x y)), True := by
  refine ⟨Fin 4, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k4_spec.2, ?_, 0, 1, .cons (by decide) .nil,
    (SimpleGraph.Walk.IsPath.nil).cons (by simp), {2, 3}, 2, 3, by decide, by decide,
    by decide, by decide, by decide, Or.inl ?_, trivial⟩
  · rw [k4_spec.1]
    decide
  · rw [k4_spec.1]
    decide

theorem longer_path_or_quadratic_length_of_critical_exterior_nonvacuous :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nontrivial α) (G : SimpleGraph α)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : ∀ v, SimpleGraph.distEven G v ≤ 1 + SimpleGraph.secondSmallestDegree G)
      (a : α) (b : α) (p : G.Walk a b) (_ : p.IsPath) (C : Finset α) (_ : 3 ≤ C.card)
      (_ : 2 * C.card = SimpleGraph.secondSmallestDegree G + 2) (z : α) (w : α)
      (_ : z ∈ C) (_ : w ∈ C) (_ : G.Adj z w) (_ : ∀ v ∈ C, v ∉ p.support)
      (_ : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C), True := by
  refine ⟨Fin 5, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k5_spec.2, 0, 1, .cons (by decide) .nil,
    (SimpleGraph.Walk.IsPath.nil).cons (by simp), {2, 3, 4}, by decide, ?_, 2, 3,
    by decide, by decide, by decide, by decide, by decide, trivial⟩
  rw [k5_spec.1]
  decide

theorem diameter_le_five_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : V) (_ : V), True :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, 0, 0, trivial⟩

theorem high_pair_distance_le_four_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (a : V) (b : V) (_ : SimpleGraph.secondSmallestDegree G ≤ G.degree a)
      (_ : SimpleGraph.secondSmallestDegree G ≤ G.degree b), True := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, 0, 0, ?_, ?_, trivial⟩
  all_goals
    rw [k2_spec.1]
    decide

theorem components_after_deletion_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : V), True :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, 0, trivial⟩

theorem traceable_of_cut_vertex_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : ∃ v, 2 ≤ Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent), True := by
  have hno : ∀ x y : Fin 3, x ≠ 1 → y ≠ 1 → ¬ path3.Adj x y := by decide
  have key : ∀ (x y : ↥({w : Fin 3 | w ≠ 1} : Set (Fin 3))),
      (path3.induce {w : Fin 3 | w ≠ 1}).Walk x y → x = y := by
    intro x y p
    induction p with
    | nil => rfl
    | @cons a b c h p ih => exact absurd h (hno a.1 b.1 a.2 b.2)
  have hne : (path3.induce {w : Fin 3 | w ≠ 1}).connectedComponentMk ⟨0, by decide⟩ ≠
      (path3.induce {w : Fin 3 | w ≠ 1}).connectedComponentMk ⟨2, by decide⟩ := by
    intro h
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp h
    exact absurd (congrArg Subtype.val (key _ _ p)) (by decide)
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, path3, inferInstance,
    path3_spec.1, distEven_max_le_of_forall _ path3_spec.2.2, ⟨1, ?_⟩, trivial⟩
  exact Finite.one_lt_card_iff_nontrivial.mpr ⟨_, _, hne⟩

theorem distance_le_four_of_second_degree_le_eight_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : ∀ v, Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 1)
      (_ : SimpleGraph.secondSmallestDegree G ≤ 8) (_ : V) (_ : V), True := by
  have hc : ∀ v : Fin 2,
      Nat.card ((⊤ : SimpleGraph (Fin 2)).induce {w : Fin 2 | w ≠ v}).ConnectedComponent ≤ 1 := by
    intro v
    refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b => ?_⟩
    induction a using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      induction b using SimpleGraph.ConnectedComponent.ind with
      | h y =>
        have hxy : x = y := Subtype.ext
          ((by decide : ∀ v x y : Fin 2, x ≠ v → y ≠ v → x = y) v x.1 y.1 x.2 y.2)
        rw [hxy]
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, hc, ?_, 0, 0, trivial⟩
  rw [k2_spec.1]
  decide

theorem traceable_of_independent_high_exterior_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (p : List V) (_ : p.Nodup) (_ : List.IsChain G.Adj p)
      (_ : ∀ x ∉ p, ∀ y ∉ p, ¬ G.Adj x y)
      (_ : ∀ x ∉ p, SimpleGraph.secondSmallestDegree G ≤ G.degree x), True :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ⊤, inferInstance,
    SimpleGraph.connected_top, k2_bound, [0, 1], by decide, List.isChain_pair.mpr (by decide),
    by decide, fun x hx => absurd ((by decide : ∀ w : Fin 2, w ∈ [0, 1]) x) hx, trivial⟩

theorem bare_odd_cycle_spans_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (k : ℕ) (x : ℤ → V) (_ : ∀ i, x (i + (2 * (k : ℤ) + 1)) = x i)
      (_ : ∀ i j : ℤ, i < j → j < i + (2 * (k : ℤ) + 1) → x i ≠ x j)
      (_ : ∀ i, G.Adj (x i) (x (i + 1)) ∧ ∀ w, G.Adj (x i) w → ¬ G.Adj (x (i + 1)) w)
      (_ : ∀ i, ¬ G.Adj (x i) (x (i + 3))), True := by
  have hedge : ∀ a : ZMod 5, (cycZ 5).Adj a (a + 1) ∧
      ∀ w, (cycZ 5).Adj a w → ¬ (cycZ 5).Adj (a + 1) w := by decide
  have hchord : ∀ a : ZMod 5, ¬ (cycZ 5).Adj a (a + 3) := by decide
  refine ⟨ZMod 5, inferInstance, inferInstance, nontrivial_of_ne 0 1 (by decide), cycZ 5,
    inferInstance, cyc5_spec.1, distEven_max_le_of_forall _ cyc5_spec.2.2, 2,
    fun i => (i : ZMod 5), ?_, ?_, ?_, ?_, trivial⟩
  · intro i
    dsimp only
    rw [ZMod.intCast_eq_intCast_iff']
    push_cast
    omega
  · intro i j hij hji h
    dsimp only at h
    rw [ZMod.intCast_eq_intCast_iff'] at h
    push_cast at h hji
    omega
  · intro i
    dsimp only
    push_cast
    exact hedge _
  · intro i
    dsimp only
    push_cast
    exact hchord _

theorem regular_boundary_partners_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (_ : G.Connected)
      (_ : (Finset.univ.image (SimpleGraph.distEven G)).max' (by simp) ≤
        1 + SimpleGraph.secondSmallestDegree G)
      (_ : Fintype.card V = 2 * SimpleGraph.secondSmallestDegree G + 2)
      (_ : ∀ v, G.degree v = SimpleGraph.secondSmallestDegree G) (_ : V), True := by
  have hdeg : ∀ v : ZMod 6, (cycZ 6).degree v = 2 := by decide
  refine ⟨ZMod 6, inferInstance, inferInstance, nontrivial_of_ne 0 1 (by decide), cycZ 6,
    inferInstance, cyc6_spec.1, distEven_max_le_of_forall _ cyc6_spec.2.2, ?_,
    fun v => ?_, 0, trivial⟩
  · rw [ZMod.card, cyc6_spec.2.1]
  · rw [cyc6_spec.2.1]
    exact hdeg v

end Wow189Traceability.Sanity
