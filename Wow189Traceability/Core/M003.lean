/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.M001
public import Wow189Traceability.Core.M002

@[expose] public section

namespace Wow189Traceability.Core.M003

/-!
# Longest-Path Machinery and Ore's Theorem for Hamiltonian Paths

Proves longest-path endpoint bounds, spanning-cycle exclusion on non-Hamiltonian longest paths,
and Ore's theorem (`deg u + deg v ≥ n - 1` for non-adjacent `u ≠ v` implies Hamiltonian path).
-/

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph Finset

section LongestPathAndOre

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every path in a finite graph has length strictly less than `Fintype.card α`. -/
lemma isPath_length_lt_card (G : SimpleGraph α) {a b : α} {p : G.Walk a b} (hp : p.IsPath) :
    p.length < Fintype.card α := by
  have hnodup : p.support.Nodup := hp.support_nodup
  have hle : p.support.length ≤ Fintype.card α := hnodup.length_le_card
  have hlen : p.support.length = p.length + 1 := p.length_support
  omega

/-- Every nonempty finite graph contains a path of maximum length. -/
lemma exists_longest_path [Nonempty α] (G : SimpleGraph α) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧
      ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length := by
  classical
  let P : ℕ → Prop := fun k => ∃ a b : α, ∃ p : G.Walk a b, p.IsPath ∧ p.length = k
  let L := Nat.findGreatest P (Fintype.card α)
  have h0 : P 0 := by
    obtain ⟨a⟩ := ‹Nonempty α›
    exact ⟨a, a, Walk.nil, Walk.IsPath.nil, rfl⟩
  have hL : P L := Nat.findGreatest_spec (m := 0) (Nat.zero_le _) h0
  obtain ⟨a, b, p, hp, hplen⟩ := hL
  refine ⟨a, b, p, hp, fun u v q hq => ?_⟩
  rw [hplen]
  exact Nat.le_findGreatest (le_of_lt (isPath_length_lt_card G hq)) ⟨u, v, q, hq, rfl⟩

/-- In a connected graph, for any proper nonempty subset of vertices (expressed as a list `s`),
there is an edge with one endpoint in `s` and the other outside `s`. -/
lemma exists_adj_mem_notMem_of_connected (G : SimpleGraph α) (hG : G.Connected)
    (s : List α) {u w : α} (hu : u ∈ s) (hw : w ∉ s) :
    ∃ x y : α, x ∈ s ∧ y ∉ s ∧ G.Adj x y := by
  obtain ⟨q⟩ := hG u w
  induction q with
  | nil => exact absurd hu hw
  | @cons a b c hab q ih =>
    by_cases hb : b ∈ s
    · exact ih hb hw
    · exact ⟨a, b, hu, hb, hab⟩

/-- In a connected nontrivial graph, any longest path has length at least 1. -/
lemma longest_path_length_pos [Nontrivial α] (G : SimpleGraph α) (hG : G.Connected)
    {a b : α} {p : G.Walk a b}
    (hmax : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length) :
    0 < p.length := by
  obtain ⟨y, hy⟩ := exists_ne a
  obtain ⟨x, z, hx, hz, hxz⟩ :=
    exists_adj_mem_notMem_of_connected G hG [a] (u := a) (w := y) (by simp) (by simp [hy])
  have h1 := hmax x z hxz.toWalk hxz.isPath_toWalk
  simp at h1
  omega

/-- If `p : G.Walk a b` is a longest path in `G`, then every neighbor of `a` lies in `p.support`. -/
lemma adj_mem_support_of_longest_left (G : SimpleGraph α) {a b : α} {p : G.Walk a b}
    (hp : p.IsPath)
    (hmax : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    {x : α} (hax : G.Adj a x) : x ∈ p.support := by
  by_contra hx
  have hq : (Walk.cons hax.symm p).IsPath := Walk.IsPath.cons hp hx
  have hle := hmax x b (Walk.cons hax.symm p) hq
  simp at hle

/-- If `p : G.Walk a b` is a longest path in `G`, then every neighbor of `b` lies in `p.support`. -/
lemma adj_mem_support_of_longest_right (G : SimpleGraph α) {a b : α} {p : G.Walk a b}
    (hp : p.IsPath)
    (hmax : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    {x : α} (hbx : G.Adj b x) : x ∈ p.support := by
  by_contra hx
  have hq : (p.concat hbx).IsPath := hp.concat hx hbx
  have hle := hmax a x (p.concat hbx) hq
  simp at hle

/-- A non-Hamiltonian longest path in a connected graph cannot have a spanning cycle on its support. -/
lemma no_cycle_spanning_longest_path (G : SimpleGraph α) (hG : G.Connected)
    {a b v₀ : α} {p : G.Walk a b}
    (hmax : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    {w : α} (hw : w ∉ p.support)
    (c : G.Walk v₀ v₀) (hc : c.IsCycle) (hclen : c.length = p.length + 1)
    (hcsupp : ∀ x : α, x ∈ c.support ↔ x ∈ p.support) : False := by
  have hv₀_mem : v₀ ∈ p.support := (hcsupp v₀).mp c.start_mem_support
  obtain ⟨x, y, hx, hy, hxy⟩ := exists_adj_mem_notMem_of_connected G hG p.support hv₀_mem hw
  have hxc : x ∈ c.support := (hcsupp x).mpr hx
  let c' := c.rotate x hxc
  have hc' : c'.IsCycle := hc.rotate hxc
  have hc'_len : c'.length = p.length + 1 := by
    rw [Walk.length_rotate, hclen]
  have hy_not_c' : y ∉ c'.support := by
    intro hy'
    have hyc : y ∈ c.support := (Walk.mem_support_rotate_iff c x hxc).mp hy'
    exact hy ((hcsupp y).mp hyc)
  have htail_path : c'.tail.IsPath := hc'.isPath_tail
  have hy_not_tail : y ∉ c'.tail.support := by
    intro hyt
    have : y ∈ c'.support.tail := by
      rwa [Walk.support_tail_of_not_nil c' hc'.not_nil] at hyt
    exact hy_not_c' (List.mem_of_mem_tail this)
  have htail_len : c'.tail.length = p.length := by
    have h1 := Walk.length_tail_add_one hc'.not_nil
    omega
  have hext : (c'.tail.concat hxy).IsPath := htail_path.concat hy_not_tail hxy
  have hle := hmax c'.snd y (c'.tail.concat hxy) hext
  rw [Walk.length_concat, htail_len] at hle
  omega

/-- Auxiliary: if `p` is a path and `v_i = p.getVert i` (`i < p.length`), then splitting `p` at
`i` and `i + 1` via `takeUntil`/`dropUntil` produces a disjoint decomposition of `p.support`
and lengths summing to `p.length - 1`. -/
lemma split_path_cross_cycle (G : SimpleGraph α) {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    {i : ℕ} (hi : i < p.length) (hplen : 2 ≤ p.length)
    (ha : G.Adj a (p.getVert (i + 1))) (hb : G.Adj b (p.getVert i)) :
    ∃ c : G.Walk a a, c.IsCycle ∧ c.length = p.length + 1 ∧
      ∀ x : α, x ∈ c.support ↔ x ∈ p.support := by
  let vi := p.getVert i
  let vi1 := p.getVert (i + 1)
  have hvi : vi ∈ p.support := Walk.getVert_mem_support p i
  have hvi1 : vi1 ∈ p.support := Walk.getVert_mem_support p (i + 1)
  let p₁ : G.Walk a vi := p.takeUntil vi hvi
  let p₂ : G.Walk vi1 b := p.dropUntil vi1 hvi1
  -- Key property of `p` being a path: `getVert` is injective on `[0, p.length]`,
  -- and `takeUntil (getVert i)` has support = `p.support.take (i + 1)`, length = `i`.
  have hinj : ∀ j k, j ≤ p.length → k ≤ p.length → p.getVert j = p.getVert k → j = k := by
    intro j k hj hk hjk
    have h1 : p.support.get ⟨j, by rw [Walk.length_support]; omega⟩ =
              p.support.get ⟨k, by rw [Walk.length_support]; omega⟩ := by
      simp only [List.get_eq_getElem]
      rw [← Walk.getVert_eq_support_getElem p hj, ← Walk.getVert_eq_support_getElem p hk]
      exact hjk
    have := (List.nodup_iff_injective_get.mp hp.support_nodup) h1
    exact congrArg Fin.val this
  have hp₁_path : p₁.IsPath := hp.takeUntil hvi
  have hp₂_path : p₂.IsPath := hp.dropUntil hvi1
  -- Show `p₁.length = i` and `p₂.length = p.length - (i + 1)`
  have hp₁_len : p₁.length = i := by
    have hspec : p.getVert p₁.length = vi := by
      have h1 := Walk.take_spec p hvi
      have h2 := congrArg (fun w => w.getVert p₁.length) h1
      rw [Walk.getVert_append] at h2
      change (if p₁.length < p₁.length then _ else (p.dropUntil vi hvi).getVert (p₁.length - p₁.length)) =
        p.getVert p₁.length at h2
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero] at h2
      exact h2.symm
    have hle : p₁.length ≤ p.length := by
      have h1 := congrArg Walk.length (Walk.take_spec p hvi)
      rw [Walk.length_append] at h1
      change p₁.length + (p.dropUntil vi hvi).length = p.length at h1
      omega
    exact hinj p₁.length i hle (le_of_lt hi) hspec
  have hp₂_len : p₂.length = p.length - (i + 1) := by
    let p_pre := p.takeUntil vi1 hvi1
    have hpre_len : p_pre.length = i + 1 := by
      have hspec : p.getVert p_pre.length = vi1 := by
        have h1 := Walk.take_spec p hvi1
        have h2 := congrArg (fun w => w.getVert p_pre.length) h1
        rw [Walk.getVert_append] at h2
        change (if p_pre.length < p_pre.length then _ else p₂.getVert (p_pre.length - p_pre.length)) =
          p.getVert p_pre.length at h2
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero] at h2
        exact h2.symm
      have hle : p_pre.length ≤ p.length := by
        have h1 := congrArg Walk.length (Walk.take_spec p hvi1)
        rw [Walk.length_append] at h1
        change p_pre.length + p₂.length = p.length at h1
        omega
      exact hinj p_pre.length (i + 1) hle hi hspec
    have htot := congrArg Walk.length (Walk.take_spec p hvi1)
    rw [Walk.length_append] at htot
    change p_pre.length + p₂.length = p.length at htot
    omega
  -- Characterize memberships in `p₁.support` and `p₂.support` by index in `p`:
  have hmem_p₁ : ∀ x, x ∈ p₁.support ↔ ∃ j ≤ i, p.getVert j = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases hjlt : j < p₁.length
      · have h1 := Walk.take_spec p hvi
        have h2 := congrArg (fun w => w.getVert j) h1
        rw [Walk.getVert_append] at h2
        change (if j < p₁.length then p₁.getVert j else _) = p.getVert j at h2
        simp only [hjlt, ↓reduceIte] at h2
        exact ⟨j, by omega, h2.symm⟩
      · have hjeq : j = p₁.length := by omega
        subst hjeq
        rw [Walk.getVert_length]
        exact ⟨i, le_rfl, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      by_cases hjlt : j < p₁.length
      · have h1 := Walk.take_spec p hvi
        have h2 := congrArg (fun w => w.getVert j) h1
        rw [Walk.getVert_append] at h2
        change (if j < p₁.length then p₁.getVert j else _) = p.getVert j at h2
        simp only [hjlt, ↓reduceIte] at h2
        rw [← h2]
        exact Walk.getVert_mem_support p₁ j
      · have hjeq : j = i := by omega
        subst hjeq
        exact Walk.end_mem_support p₁
  have hmem_p₂ : ∀ x, x ∈ p₂.support ↔ ∃ j, i + 1 ≤ j ∧ j ≤ p.length ∧ p.getVert j = x := by
    intro x
    let p_pre := p.takeUntil vi1 hvi1
    have hpre_len : p_pre.length = i + 1 := by
      have hspec : p.getVert p_pre.length = vi1 := by
        have h1 := Walk.take_spec p hvi1
        have h2 := congrArg (fun w => w.getVert p_pre.length) h1
        rw [Walk.getVert_append] at h2
        change (if p_pre.length < p_pre.length then _ else p₂.getVert (p_pre.length - p_pre.length)) =
          p.getVert p_pre.length at h2
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero] at h2
        exact h2.symm
      have hle : p_pre.length ≤ p.length := by
        have h1 := congrArg Walk.length (Walk.take_spec p hvi1)
        rw [Walk.length_append] at h1
        change p_pre.length + p₂.length = p.length at h1
        omega
      exact hinj p_pre.length (i + 1) hle hi hspec
    constructor
    · intro hx
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      have h1 := Walk.take_spec p hvi1
      have h2 := congrArg (fun w => w.getVert (p_pre.length + k)) h1
      rw [Walk.getVert_append] at h2
      change (if p_pre.length + k < p_pre.length then _ else p₂.getVert (p_pre.length + k - p_pre.length)) =
        p.getVert (p_pre.length + k) at h2
      have hnot : ¬ (p_pre.length + k < p_pre.length) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at h2
      exact ⟨i + 1 + k, by omega, by omega, by rw [hpre_len] at h2; exact h2.symm⟩
    · rintro ⟨j, hj1, hj2, rfl⟩
      have h1 := Walk.take_spec p hvi1
      have h2 := congrArg (fun w => w.getVert j) h1
      rw [Walk.getVert_append] at h2
      change (if j < p_pre.length then _ else p₂.getVert (j - p_pre.length)) = p.getVert j at h2
      have hnot : ¬ (j < p_pre.length) := by omega
      simp only [hnot, ↓reduceIte] at h2
      rw [← h2]
      exact Walk.getVert_mem_support p₂ (j - p_pre.length)
  -- `p₁.support` and `p₂.support` are disjoint!
  have hdisj : ∀ x, x ∈ p₂.support → x ∉ p₁.support := by
    intro x hx2 hx1
    obtain ⟨j₁, hj₁, rfl⟩ := (hmem_p₁ x).mp hx1
    obtain ⟨j₂, hj₂_lo, hj₂_hi, heq⟩ := (hmem_p₂ _).mp hx2
    have := hinj j₁ j₂ (by omega) hj₂_hi heq.symm
    omega
  -- Build the path `q : G.Walk vi1 a := p₂.append (Walk.cons hb p₁.reverse)`
  let q : G.Walk vi1 a := p₂.append (Walk.cons hb p₁.reverse)
  have hq_supp : q.support = p₂.support ++ p₁.reverse.support := by
    simp [q, Walk.support_append, Walk.support_cons]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_supp, List.nodup_append]
    refine ⟨hp₂_path.support_nodup, hp₁_path.reverse.support_nodup, ?_⟩
    intro x hx2 y hy1 hxy
    subst hxy
    rw [Walk.support_reverse, List.mem_reverse] at hy1
    exact hdisj x hx2 hy1
  have hq_len : q.length = p.length := by
    simp only [q, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp₁_len, hp₂_len]
    omega
  have hnot_edge : s(a, vi1) ∉ q.edges := by
    intro hedge
    have hlen1 := hq_path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ hedge)
    omega
  let c : G.Walk a a := Walk.cons ha q
  have hc : c.IsCycle := Path.cons_isCycle ⟨q, hq_path⟩ ha hnot_edge
  refine ⟨c, hc, ?_, ?_⟩
  · simp [c, hq_len]
  · intro x
    simp only [c, Walk.support_cons, List.mem_cons, hq_supp, List.mem_append,
      Walk.support_reverse, List.mem_reverse]
    constructor
    · rintro (rfl | hx2 | hx1)
      · exact p.start_mem_support
      · obtain ⟨j, _, hj2, rfl⟩ := (hmem_p₂ x).mp hx2
        exact Walk.getVert_mem_support p j
      · obtain ⟨j, _, rfl⟩ := (hmem_p₁ x).mp hx1
        exact Walk.getVert_mem_support p j
    · intro hx
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases hji : j ≤ i
      · right; right; exact (hmem_p₁ _).mpr ⟨j, hji, rfl⟩
      · right; left; exact (hmem_p₂ _).mpr ⟨j, by omega, hj, rfl⟩

/-- Key Ore-type structural lemma: for ANY non-Hamiltonian longest path `p : G.Walk a b` in a
connected graph `G`, `G.degree a + G.degree b ≤ p.length` (and hence `≤ Fintype.card α - 2`),
and `¬ G.Adj a b` when `2 ≤ p.length`. -/
lemma longest_path_degree_sum_le [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    (hmax : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hnot : ¬ p.IsHamiltonian) :
    G.degree a + G.degree b ≤ p.length ∧ ¬ G.Adj a b := by
  classical
  have hpos : 0 < p.length := longest_path_length_pos G hG hmax
  have hw_ex : ∃ w : α, w ∉ p.support := by
    by_contra hall
    push Not at hall
    exact hnot (hp.isHamiltonian_of_mem hall)
  obtain ⟨w, hw⟩ := hw_ex
  -- First show `2 ≤ p.length`: if `p.length = 1`, `p.support = [a, b]`, so an edge leaving `[a, b]`
  -- immediately extends `p` to length 2!
  have hlen2 : 2 ≤ p.length := by
    by_contra hlt
    have hlen1 : p.length = 1 := by omega
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_adj_mem_notMem_of_connected G hG p.support p.start_mem_support hw
    have hsup : p.support = [a, b] := by
      cases p with
      | nil => simp at hlen1
      | cons h1 q =>
        cases q with
        | nil => simp
        | cons h2 q' => simp at hlen1
    rw [hsup] at hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hy (adj_mem_support_of_longest_left G hp hmax hxy)
    · have hxb : x = b := List.mem_singleton.mp hx'
      subst hxb
      exact hy (adj_mem_support_of_longest_right G hp hmax hxy)
  -- Next show `¬ G.Adj a b`: otherwise `Walk.cons hab p.reverse` is a cycle spanning `p.support`!
  have hnot_adj : ¬ G.Adj a b := by
    intro hab
    have hnot_edge : s(a, b) ∉ p.reverse.edges := by
      intro he
      have hlen1 := hp.reverse.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
      rw [Walk.length_reverse] at hlen1
      omega
    let c : G.Walk a a := Walk.cons hab p.reverse
    have hc : c.IsCycle := Path.cons_isCycle ⟨p.reverse, hp.reverse⟩ hab hnot_edge
    have hcsupp : ∀ x, x ∈ c.support ↔ x ∈ p.support := by
      intro x
      simp only [c, Walk.support_cons, List.mem_cons, Walk.support_reverse, List.mem_reverse]
      constructor
      · rintro (rfl | hx); exact p.start_mem_support; exact hx
      · intro hx; right; exact hx
    exact no_cycle_spanning_longest_path G hG hmax hw c hc (by simp [c]) hcsupp
  refine ⟨?_, hnot_adj⟩
  -- Define the two index subsets of `Fin p.length` for `N(a)` and `N(b)`
  let Sa : Finset (Fin p.length) := Finset.univ.filter fun i => G.Adj a (p.getVert (i.val + 1))
  let Sb : Finset (Fin p.length) := Finset.univ.filter fun i => G.Adj b (p.getVert i.val)
  -- Show `Sa` and `Sb` are disjoint (otherwise `split_path_cross_cycle` yields a spanning cycle!)
  have hdisj : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro i hia hib
    have ha : G.Adj a (p.getVert (i.val + 1)) := (Finset.mem_filter.mp hia).2
    have hb : G.Adj b (p.getVert i.val) := (Finset.mem_filter.mp hib).2
    obtain ⟨c, hc, hclen, hcsupp⟩ := split_path_cross_cycle G hp i.isLt hlen2 ha hb
    exact no_cycle_spanning_longest_path G hG hmax hw c hc hclen hcsupp
  -- Show `G.degree a ≤ Sa.card` and `G.degree b ≤ Sb.card`
  have hdeg_a : G.degree a ≤ Sa.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_surjOn (fun i : Fin p.length => p.getVert (i.val + 1)) ?_
    intro x hx
    have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx
    have hxm : x ∈ p.support := adj_mem_support_of_longest_left G hp hmax hax
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hxm
    have hj0 : j ≠ 0 := by
      intro h0
      subst h0
      simp at hax
    refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Sa, Finset.mem_filter, Finset.mem_univ, true_and]
      have : j - 1 + 1 = j := by omega
      rwa [this]
    · have : j - 1 + 1 = j := by omega
      simp [this]
  have hdeg_b : G.degree b ≤ Sb.card := by
    rw [← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_surjOn (fun i : Fin p.length => p.getVert i.val) ?_
    intro x hx
    have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp hx
    have hxm : x ∈ p.support := adj_mem_support_of_longest_right G hp hmax hbx
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hxm
    have hjl : j ≠ p.length := by
      intro hl
      subst hl
      simp [Walk.getVert_length] at hbx
    refine ⟨⟨j, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Sb, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbx
  have hsum : Sa.card + Sb.card ≤ p.length := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have := Finset.card_le_univ (Sa ∪ Sb)
    simpa using this
  omega

/-- **Ore's Theorem for Hamiltonian Paths**: every connected nontrivial finite simple graph
satisfying `deg u + deg v ≥ n - 1` for all non-adjacent `u ≠ v` has a Hamiltonian path. -/
theorem exists_hamiltonian_path_of_ore [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected)
    (hore : ∀ u v : α, u ≠ v → ¬ G.Adj u v → Fintype.card α - 1 ≤ G.degree u + G.degree v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨a, b, p, hp, hmax⟩ := exists_longest_path G
  by_cases hham : p.IsHamiltonian
  · exact ⟨a, b, p, hham⟩
  · exfalso
    have ⟨hsum, hnot_adj⟩ := longest_path_degree_sum_le G hG hp hmax hham
    have hpos : 0 < p.length := longest_path_length_pos G hG hmax
    have hab : a ≠ b := by
      intro heq
      subst heq
      have hnil : p.Nil := Walk.isPath_iff_nil.mp hp
      rw [hnil.eq_nil] at hpos
      simp at hpos
    have hore_ab := hore a b hab hnot_adj
    have hlt : p.length < Fintype.card α - 1 := by
      have hlt_card := isPath_length_lt_card G hp
      by_contra hge
      have heq : p.length = Fintype.card α - 1 := by omega
      exact hham (Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp, heq⟩)
    omega

end LongestPathAndOre

end WrittenOnTheWallII.GraphConjecture189
