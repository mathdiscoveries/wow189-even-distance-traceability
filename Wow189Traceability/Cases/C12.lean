/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case12

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189.LongestPathCases

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M002.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- **Unconditional Isolated-Outside-Path Bound (0 sorry):**
For ANY connected graph `G`, ANY longest path `p`, and ANY vertex `z ∉ V(p)` whose neighbors all
lie on `p`, the immediate predecessors and successors along `p` of `N(z)` lie at distance `2` from
`z` and have union of size at least `G.degree z + 1`, yielding `G.degree z + 2 ≤ distEven G z`. -/
private lemma distEven_ge_degree_add_two_of_isolated_outside_longest_path
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (z : α) (hz : z ∉ p.support)
    (hiso : ∀ w : α, G.Adj z w → w ∈ p.support) :
    G.degree z + 2 ≤ distEven G z := by
  classical
  -- Injectivity of `p.getVert` on `[0, p.length]`
  have hinj : ∀ j k, j ≤ p.length → k ≤ p.length → p.getVert j = p.getVert k → j = k := by
    intro j k hj hk hjk
    have h1 : p.support.get ⟨j, by rw [Walk.length_support]; omega⟩ =
              p.support.get ⟨k, by rw [Walk.length_support]; omega⟩ := by
      simp only [List.get_eq_getElem]
      rw [← Walk.getVert_eq_support_getElem p hj, ← Walk.getVert_eq_support_getElem p hk]
      exact hjk
    exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hp.support_nodup) h1)
  -- `z` cannot be adjacent to two consecutive vertices of a longest path `p`
  have hno_consec : ∀ i, i < p.length →
      ¬ (G.Adj z (p.getVert i) ∧ G.Adj z (p.getVert (i + 1))) := by
    rintro i hi ⟨h1, h2⟩
    let vi := p.getVert i
    let vi1 := p.getVert (i + 1)
    have hvi : vi ∈ p.support := Walk.getVert_mem_support p i
    have hvi1 : vi1 ∈ p.support := Walk.getVert_mem_support p (i + 1)
    let p₁ : G.Walk a vi := p.takeUntil vi hvi
    let p₂ : G.Walk vi1 b := p.dropUntil vi1 hvi1
    have hp₁_len : p₁.length = i := by
      have hspec : p.getVert p₁.length = vi := by
        have hspec1 := congrArg (fun w => w.getVert p₁.length) (Walk.take_spec p hvi)
        rw [Walk.getVert_append] at hspec1
        change (if p₁.length < p₁.length then _ else (p.dropUntil vi hvi).getVert (p₁.length - p₁.length)) =
          p.getVert p₁.length at hspec1
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero] at hspec1
        exact hspec1.symm
      have hle : p₁.length ≤ p.length := by
        have htot := congrArg Walk.length (Walk.take_spec p hvi)
        rw [Walk.length_append] at htot
        change p₁.length + (p.dropUntil vi hvi).length = p.length at htot
        omega
      exact hinj p₁.length i hle (le_of_lt hi) hspec
    have hpre_len : (p.takeUntil vi1 hvi1).length = i + 1 := by
      let p_pre := p.takeUntil vi1 hvi1
      have hspec : p.getVert p_pre.length = vi1 := by
        have hspec1 := congrArg (fun w => w.getVert p_pre.length) (Walk.take_spec p hvi1)
        rw [Walk.getVert_append] at hspec1
        change (if p_pre.length < p_pre.length then _ else p₂.getVert (p_pre.length - p_pre.length)) =
          p.getVert p_pre.length at hspec1
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero] at hspec1
        exact hspec1.symm
      have hle : p_pre.length ≤ p.length := by
        have htot := congrArg Walk.length (Walk.take_spec p hvi1)
        rw [Walk.length_append] at htot
        change p_pre.length + p₂.length = p.length at htot
        omega
      exact hinj p_pre.length (i + 1) hle hi hspec
    have hp₂_len : p₂.length = p.length - (i + 1) := by
      have htot := congrArg Walk.length (Walk.take_spec p hvi1)
      rw [Walk.length_append] at htot
      change (p.takeUntil vi1 hvi1).length + p₂.length = p.length at htot
      omega
    have hmem_p₁ : ∀ x, x ∈ p₁.support → ∃ j ≤ i, p.getVert j = x := by
      intro x hx
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases hjlt : j < p₁.length
      · have hspec1 := congrArg (fun w => w.getVert j) (Walk.take_spec p hvi)
        rw [Walk.getVert_append] at hspec1
        change (if j < p₁.length then p₁.getVert j else _) = p.getVert j at hspec1
        simp only [hjlt, ↓reduceIte] at hspec1
        exact ⟨j, by omega, hspec1.symm⟩
      · have hjeq : j = p₁.length := by omega
        subst hjeq
        rw [Walk.getVert_length]
        exact ⟨i, le_rfl, rfl⟩
    have hmem_p₂ : ∀ x, x ∈ p₂.support → ∃ j, i + 1 ≤ j ∧ j ≤ p.length ∧ p.getVert j = x := by
      intro x hx
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      let p_pre := p.takeUntil vi1 hvi1
      have hspec1 := congrArg (fun w => w.getVert (p_pre.length + k)) (Walk.take_spec p hvi1)
      rw [Walk.getVert_append] at hspec1
      change (if p_pre.length + k < p_pre.length then _ else p₂.getVert (p_pre.length + k - p_pre.length)) =
        p.getVert (p_pre.length + k) at hspec1
      have hnot : ¬ (p_pre.length + k < p_pre.length) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at hspec1
      exact ⟨i + 1 + k, by omega, by omega, by rw [show p_pre.length = i + 1 from hpre_len] at hspec1; exact hspec1.symm⟩
    let q : G.Walk a b := (p₁.concat h1.symm).append (Walk.cons h2 p₂)
    have hq_len : q.length = p.length + 1 := by
      simp only [q, Walk.length_append, Walk.length_concat, Walk.length_cons, hp₁_len, hp₂_len]
      omega
    have hq_supp : q.support = (p₁.support ++ [z]) ++ p₂.support := by
      simp only [q, Walk.support_append, Walk.support_concat, Walk.support_cons, List.tail_cons]
    have hz_not_p₁ : z ∉ p₁.support := fun hzp =>
      hz (Walk.support_takeUntil_subset_support p hvi hzp)
    have hz_not_p₂ : z ∉ p₂.support := fun hzp =>
      hz (Walk.support_dropUntil_subset_support p hvi1 hzp)
    have hq_nodup : q.support.Nodup := by
      rw [hq_supp, List.nodup_append]
      refine ⟨?_, (hp.dropUntil hvi1).support_nodup, ?_⟩
      · rw [List.nodup_append]
        refine ⟨(hp.takeUntil hvi).support_nodup, List.nodup_singleton z, ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hz_not_p₁ hx
      · intro x hx y hy hxy
        subst hxy
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx1 | rfl
        · obtain ⟨j₁, hj₁, rfl⟩ := hmem_p₁ x hx1
          obtain ⟨j₂, hj₂_lo, hj₂_hi, hjeq⟩ := hmem_p₂ (p.getVert j₁) hy
          have := hinj j₁ j₂ (by omega) hj₂_hi hjeq.symm
          omega
        · exact hz_not_p₂ hy
    have hq_path : q.IsPath := by rw [Walk.isPath_def]; exact hq_nodup
    have hle := hmax a b q hq_path
    omega
  -- Index set of neighbors of `z` on `p`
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
  have hI_pos : 1 ≤ I.card := by
    rw [hI_card]
    obtain ⟨y, hy⟩ := exists_ne z
    obtain ⟨w⟩ := h z y
    cases w with
    | nil => exact absurd rfl hy
    | @cons _ u _ hadj _ =>
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset z u).mpr hadj⟩
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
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
  -- Assemble the `deg(z) + 2` distinct even-distance vertices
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
  have hz_not_ins : z ∉ insert (p.getVert (i₀ - 1)) Aplus := by
    intro hmem
    rcases Finset.mem_insert.mp hmem with h_eq | hA
    · exact hz (h_eq ▸ Walk.getVert_mem_support p (i₀ - 1))
    · obtain ⟨j, _, h_eq⟩ := Finset.mem_image.mp hA
      exact hz (h_eq ▸ Walk.getVert_mem_support p (j + 1))
  let S : Finset α := insert z (insert (p.getVert (i₀ - 1)) Aplus)
  have hS_sub : S ⊆ Finset.univ.filter (fun w => Even (G.dist z w)) := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw1
    · exact ⟨0, by simp [SimpleGraph.dist_self]⟩
    · rcases Finset.mem_insert.mp hw1 with rfl | hw2
      · rw [hdist2_pred i₀ hi₀_mem]; exact ⟨1, rfl⟩
      · obtain ⟨j, hjI, rfl⟩ := Finset.mem_image.mp hw2
        rw [hdist2_succ j hjI]; exact ⟨1, rfl⟩
  have hS_card : S.card = G.degree z + 2 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem hz_not_ins,
        Finset.card_insert_of_notMem hpred_not_Aplus,
        hAplus_card, hI_card]
  unfold distEven
  have hle := Finset.card_le_card hS_sub
  omega

-- Proof idea: take a longest path `p` from `a` to `b` (`exists_longest_path`) and
-- assume for contradiction that `p` is not Hamiltonian. Then `a ≠ b` are nonadjacent
-- with `deg a + deg b ≤ p.length` (`longest_path_degree_sum_le`), while the `n - 2`
-- degree-sum hypothesis gives `|α| ≤ deg a + deg b + 2 ≤ p.length + 2`. Since `p`
-- visits `p.length + 1` vertices, `p` omits a unique vertex `z`, which is therefore
-- isolated outside `p`. The isolated-vertex bound
-- `distEven_ge_degree_add_two_of_isolated_outside_longest_path` together with `hσ`
-- forces `deg z + 1 ≤ secondSmallestDegree G ≤ max (deg a) (deg b)`, which
-- contradicts applying the `n - 2` degree-sum hypothesis to `(a, z)` and `(b, z)`.

/-- If every pair of distinct nonadjacent vertices has degree sum at
least the order minus two, the even-distance bound guarantees a Hamiltonian path. -/
theorem conjecture189_of_degree_sum_ge_card_sub_two
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hsum : ∀ x y : α, x ≠ y → ¬ G.Adj x y → Fintype.card α ≤ G.degree x + G.degree y + 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨a, b, p, hp, hm⟩ := exists_longest_path G
  by_contra hn
  have hnh : ¬ p.IsHamiltonian := fun hh => hn ⟨a, b, p, hh⟩
  obtain ⟨hd, hab⟩ := longest_path_degree_sum_le G h hp hm hnh
  have hpos := longest_path_length_pos G h hm
  have hne : a ≠ b := by
    rintro rfl
    have hnil := Walk.isPath_iff_nil.mp hp
    rw [hnil.eq_nil] at hpos
    simp at hpos
  have hsize := hsum a b hne hab
  obtain ⟨z, hz⟩ : ∃ z, z ∉ p.support := by
    by_contra! hall
    exact hnh (hp.isHamiltonian_of_mem hall)
  have huniq : ∀ w, w ∉ p.support → w = z := by
    intro w hw
    by_contra hne'
    have hcard := Finset.card_le_univ (insert w (insert z p.support.toFinset))
    have hz' : z ∉ p.support.toFinset := by simpa using hz
    have hw' : w ∉ insert z p.support.toFinset := by simp [hne', hw]
    rw [Finset.card_insert_of_notMem hw', Finset.card_insert_of_notMem hz',
      List.toFinset_card_of_nodup hp.support_nodup, p.length_support] at hcard
    omega
  have hiso : ∀ w, G.Adj z w → w ∈ p.support := by
    intro w hzw
    by_contra hw
    exact hzw.ne (huniq w hw).symm
  have hlow := distEven_ge_degree_add_two_of_isolated_outside_longest_path G h p hp hm z hz hiso
  have hupp := distEven_le_of_max_le G hσ z
  have haz : a ≠ z := fun e => hz (e ▸ p.start_mem_support)
  have hbz : b ≠ z := fun e => hz (e ▸ p.end_mem_support)
  have hza := hsum a z haz (fun e => hz (adj_mem_support_of_longest_left G hp hm e))
  have hzb := hsum b z hbz (fun e => hz (adj_mem_support_of_longest_right G hp hm e))
  have hcard := Finset.card_le_univ (insert z p.support.toFinset)
  have hz' : z ∉ p.support.toFinset := by simpa using hz
  rw [Finset.card_insert_of_notMem hz', List.toFinset_card_of_nodup hp.support_nodup,
    p.length_support] at hcard
  have hσab := secondSmallestDegree_le_max_degree G hne
  omega


end WrittenOnTheWallII.GraphConjecture189.LongestPathCases

end Wow189Traceability.Case12
