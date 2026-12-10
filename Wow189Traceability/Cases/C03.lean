/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case03

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]


/-- Every connected finite bipartite simple graph satisfying
`max_v distEven(v) ≤ 1 + σ(G)` has a Hamiltonian path (covers infinite families of diameter 2, 3, and 4). -/
private theorem conjecture189_of_bipartite (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hbip : ∃ c : α → Bool, ∀ u v : α, G.Adj u v → c u ≠ c v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
       _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
       _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189 in
  obtain ⟨c₀, hc₀⟩ := hbip
  -- Helper: any walk in a 2-colored graph flips color at each step
  have hwalk_col : ∀ (col : α → Bool), (∀ u v, G.Adj u v → col u ≠ col v) →
      ∀ {u v : α} (q : G.Walk u v), Even q.length ↔ col u = col v := by
    intro col hcol u v q
    induction q with
    | nil => simp
    | @cons x y z hxy rest ih =>
      have hne : col x ≠ col y := hcol x y hxy
      rw [Walk.length_cons, Nat.even_add_one, ih]
      cases hx : col x <;> cases hy : col y <;> cases hz : col z <;> simp_all
  -- Orient bipartition so `|A| ≤ |B|`
  let A₀ := Finset.univ.filter fun v : α => c₀ v = false
  let B₀ := Finset.univ.filter fun v : α => c₀ v = true
  let c : α → Bool := if A₀.card ≤ B₀.card then c₀ else fun v => !c₀ v
  have hc : ∀ u v : α, G.Adj u v → c u ≠ c v := by
    intro u v huv
    by_cases hle : A₀.card ≤ B₀.card
    · simp only [c, hle, ↓reduceIte]; exact hc₀ u v huv
    · simp only [c, hle, ↓reduceIte]; intro heq; apply hc₀ u v huv; simpa using congrArg Bool.not heq
  let A := Finset.univ.filter fun v : α => c v = false
  let B := Finset.univ.filter fun v : α => c v = true
  have hAB_sum : A.card + B.card = Fintype.card α := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]; intro v hvA hvB
      have h1 := (Finset.mem_filter.mp hvA).2
      have h2 := (Finset.mem_filter.mp hvB).2
      simp [h1] at h2
    rw [← Finset.card_union_of_disjoint hdisj]
    have huniv : A ∪ B = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A, B]
      cases c v <;> simp
    rw [huniv, Finset.card_univ]
  have hAB_le : A.card ≤ B.card := by
    by_cases hle : A₀.card ≤ B₀.card
    · simpa [A, B, c, hle, A₀, B₀] using hle
    · have hAeq : A = B₀ := by
        ext v; simp [A, B₀, c, hle]
      have hBeq : B = A₀ := by
        ext v; simp [B, A₀, c, hle]
      rw [hAeq, hBeq]; omega
  -- If `Fintype.card α = 2`, any longest path has length 1 and is Hamiltonian
  obtain ⟨a₀, b₀, p₀, hp₀, hmax₀⟩ := exists_longest_path G
  by_cases hham₀ : p₀.IsHamiltonian
  · exact ⟨a₀, b₀, p₀, hham₀⟩
  · exfalso
    have hcard_ge2 : 2 ≤ Fintype.card α := Fintype.one_lt_card
    have hB_ge2 : 2 ≤ B.card := by
      by_contra hlt
      have hB1 : B.card = 1 := by omega
      have hcard2 : Fintype.card α = 2 := by omega
      have hpos := longest_path_length_pos G h hmax₀
      have hlt_c := isPath_length_lt_card G hp₀
      exact hham₀ (Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp₀, by omega⟩)
    -- `distEven G v = B.card` for all `v ∈ B`
    have hdistEven_B : ∀ v ∈ B, distEven G v = B.card := by
      intro v hvB
      have hcv : c v = true := (Finset.mem_filter.mp hvB).2
      unfold distEven
      congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
      obtain ⟨q, hqlen⟩ := (h v w).exists_walk_length_eq_dist
      rw [← hqlen, hwalk_col c hc q, hcv]
      exact eq_comm
    -- Every `v ∈ B` has `G.degree v ≤ A.card`
    have hdeg_B : ∀ v ∈ B, G.degree v ≤ A.card := by
      intro v hvB
      have hcv : c v = true := (Finset.mem_filter.mp hvB).2
      rw [← G.card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun w hw => ?_
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hne := hc v w hvw
      rw [hcv] at hne
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases hcw : c w <;> simp_all
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    have hσ_le_A : secondSmallestDegree G ≤ A.card := by
      have hm := secondSmallestDegree_le_max_degree G hb12
      have h1 := hdeg_B b₁ hb₁
      have h2 := hdeg_B b₂ hb₂
      omega
    have hB_le_σ : B.card ≤ 1 + secondSmallestDegree G := by
      rw [← hdistEven_B b₁ hb₁]
      exact distEven_le_of_max_le G hσ b₁
    -- Now show any non-Hamiltonian longest path `q : G.Walk x y` with `σ ≤ G.degree y` gives `False`
    have hkill : ∀ {x y : α} (q : G.Walk x y), q.IsPath →
        (∀ (u v : α) (w : G.Walk u v), w.IsPath → w.length ≤ q.length) →
        ¬ q.IsHamiltonian → secondSmallestDegree G ≤ G.degree y → False := by
      intro x y q hq hqmax hqnot hdegy
      have ⟨_, hnot_xy⟩ := longest_path_degree_sum_le G h hq hqmax hqnot
      have hqlt_card : q.length < Fintype.card α := isPath_length_lt_card G hq
      have hqlen_le : q.length ≤ Fintype.card α - 2 := by
        by_contra hge
        exact hqnot (Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hq, by omega⟩)
      -- Color along `q`: `Even j ↔ c (q.getVert j) = c x`
      have hq_col : ∀ j ≤ q.length, Even j ↔ c (q.getVert j) = c x := by
        intro j
        induction j with
        | zero => intro _; simp [Walk.getVert_zero]
        | succ k ih =>
          intro hk
          have hstep := q.adj_getVert_succ (by omega : k < q.length)
          have hne := hc _ _ hstep
          have ihk := ih (by omega)
          rw [Nat.even_add_one, ihk]
          cases h1 : c (q.getVert k) <;> cases h2 : c (q.getVert (k + 1)) <;> cases h3 : c x <;> simp_all
      -- Every neighbor of `y` is `q.getVert j` with `j ∈ Opp`
      let Opp : Finset ℕ := (Finset.Ico 1 q.length).filter fun j => j % 2 ≠ q.length % 2
      have hdeg_le_Opp : G.degree y ≤ Opp.card := by
        rw [← G.card_neighborFinset_eq_degree]
        refine Finset.card_le_card_of_surjOn (fun j : ℕ => q.getVert j) ?_
        intro w hw
        have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp hw
        have hwm : w ∈ q.support := adj_mem_support_of_longest_right G hq hqmax hyw
        obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwm
        have hj0 : j ≠ 0 := by
          intro h0; subst h0; rw [Walk.getVert_zero] at hyw; exact hnot_xy hyw.symm
        have hjl : j ≠ q.length := by
          intro hl; subst hl; rw [Walk.getVert_length] at hyw; exact hyw.ne rfl
        have hcy : c y = c (q.getVert q.length) := by rw [Walk.getVert_length]
        have hcol_ne : c (q.getVert j) ≠ c (q.getVert q.length) := by
          rw [← hcy]; exact (hc y _ hyw).symm
        have hpar_ne : j % 2 ≠ q.length % 2 := by
          intro hpeq
          have hev : Even j ↔ Even q.length := by simp [Nat.even_iff, hpeq]
          rw [hq_col j hj, hq_col q.length le_rfl] at hev
          revert hev hcol_ne; cases c (q.getVert j) <;> cases c (q.getVert q.length) <;> cases c x <;> decide
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hpar_ne⟩, rfl⟩
      -- Bound `Opp.card`: `2 * Opp.card ≤ q.length` (and `< q.length` when `q.length` is odd!)
      rcases Nat.even_or_odd q.length with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- Even length `q.length = m + m`: `Opp ⊆ image (fun k => 2*k + 1) (range m)`, so `Opp.card ≤ m`
        have hOpp_sub : Opp ⊆ (Finset.range m).image (fun k => 2 * k + 1) := by
          intro j hj
          have hj1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
          have hj2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
          have hpar := (Finset.mem_filter.mp hj).2
          refine Finset.mem_image.mpr ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
        have hOpp_le : Opp.card ≤ m := le_trans (Finset.card_le_card hOpp_sub) Finset.card_image_le |>.trans (by simp)
        -- Forces `A.card = B.card = m + 1`, `q.length = 2 * m`, `G.degree y = m = Opp.card`!
        have hA_eq_B : A.card = B.card := by omega
        have hB_eq : B.card = m + 1 := by omega
        have hdegy_eq : G.degree y = m := by omega
        have hOpp_eq : Opp.card = m := by omega
        -- Therefore `y` is adjacent to `q.getVert j` for EVERY `j ∈ Opp`!
        have hy_adj_Opp : ∀ j ∈ Opp, G.Adj y (q.getVert j) := by
          let OppN := Opp.filter fun j => G.Adj y (q.getVert j)
          have hcard_ge : m ≤ OppN.card := by
            rw [← hdegy_eq, ← G.card_neighborFinset_eq_degree]
            refine Finset.card_le_card_of_surjOn (fun j : ℕ => q.getVert j) ?_
            intro w hw
            have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp hw
            have hwm : w ∈ q.support := adj_mem_support_of_longest_right G hq hqmax hyw
            obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwm
            have hj0 : j ≠ 0 := by intro h0; subst h0; rw [Walk.getVert_zero] at hyw; exact hnot_xy hyw.symm
            have hjl : j ≠ q.length := by intro hl; subst hl; rw [Walk.getVert_length] at hyw; exact hyw.ne rfl
            have hcol_ne : c (q.getVert j) ≠ c (q.getVert q.length) := by
              rw [Walk.getVert_length]; exact (hc y _ hyw).symm
            have hpar_ne : j % 2 ≠ q.length % 2 := by
              intro hpeq
              have hev : Even j ↔ Even q.length := by simp [Nat.even_iff, hpeq]
              rw [hq_col j hj, hq_col q.length le_rfl] at hev
              revert hev hcol_ne; cases c (q.getVert j) <;> cases c (q.getVert q.length) <;> cases c x <;> decide
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hpar_ne⟩, hyw⟩, rfl⟩
          have hEq : OppN = Opp := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          intro j hj
          rw [← hEq] at hj
          exact (Finset.mem_filter.mp hj).2
        -- Find a vertex `z ∉ q.support` adjacent to some `u ∈ q.support`
        have hz_ex : ∃ w : α, w ∉ q.support := by
          by_contra hall; push Not at hall
          exact hqnot (hq.isHamiltonian_of_mem hall)
        obtain ⟨w₀, hw₀⟩ := hz_ex
        obtain ⟨u, z, huq, hzq, huz⟩ := exists_adj_mem_notMem_of_connected G h q.support q.start_mem_support hw₀
        obtain ⟨r, rfl, hr⟩ := Walk.mem_support_iff_exists_getVert.mp huq
        have hr0 : r ≠ 0 := by
          intro h0; subst h0; rw [Walk.getVert_zero] at huz
          exact hzq (adj_mem_support_of_longest_left G hq hqmax huz)
        have hrl : r ≠ q.length := by
          intro hl; subst hl; rw [Walk.getVert_length] at huz
          exact hzq (adj_mem_support_of_longest_right G hq hqmax huz)
        -- Every vertex of color `c x` already lies on `q` (there are `m + 1` even indices on `q`, matching `|color(c x)| = m + 1`)!
        have hcz_ne : c z ≠ c x := by
          intro hcz
          let EvVerts : Finset α := (Finset.range (m + 1)).image (fun k => q.getVert (2 * k))
          have hEv_card : EvVerts.card = m + 1 := by
            dsimp only [EvVerts]
            rw [Finset.card_image_of_injOn, Finset.card_range]
            intro k₁ hk₁ k₂ hk₂ heq
            have h1 := Finset.mem_range.mp hk₁
            have h2 := Finset.mem_range.mp hk₂
            have := path_getVert_inj G hq (by omega : 2 * k₁ ≤ q.length) (by omega : 2 * k₂ ≤ q.length) heq
            omega
          let SameCol : Finset α := Finset.univ.filter fun v => c v = c x
          have hSame_card : SameCol.card = m + 1 := by
            cases hcx : c x
            · simpa [SameCol,hcx,A] using hA_eq_B.trans hB_eq
            · simpa [SameCol,hcx,B] using hB_eq
          have hEv_sub : EvVerts ⊆ SameCol := by
            intro v hv
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
            have hk' := Finset.mem_range.mp hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            exact (hq_col (2 * k) (by omega)).mp ⟨k, by omega⟩
          have hEv_eq : EvVerts = SameCol := Finset.eq_of_subset_of_card_le hEv_sub (by omega)
          have hz_mem : z ∈ EvVerts := by rw [hEv_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz⟩
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz_mem
          exact hzq (Walk.getVert_mem_support q (2 * k))
        -- Therefore `c (q.getVert r) = c x`, so `Even r`, so `2 ≤ r` and `r - 1 ∈ Opp`!
        have hcr_eq : c (q.getVert r) = c x := by
          have hne := hc _ _ huz
          cases h1 : c (q.getVert r) <;> cases h2 : c z <;> cases h3 : c x <;> simp_all
        have hr_even : Even r := (hq_col r hr).mpr hcr_eq
        have hr1_mem : r - 1 ∈ Opp := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩
          · obtain ⟨k, hk⟩ := hr_even; omega
          · omega
          · obtain ⟨k, hk⟩ := hr_even; omega
        have hy_adj : G.Adj y (q.getVert (r - 1)) := hy_adj_Opp (r - 1) hr1_mem
        obtain ⟨q', hq'_path, hq'_len, hq'_supp⟩ := path_rotate_right G hq (by omega : r - 1 < q.length) hy_adj
        have hzq' : z ∉ q'.support := fun hz' => hzq ((hq'_supp z).mp hz')
        have hreq : r - 1 + 1 = r := by omega
        have huz' : G.Adj (q.getVert (r - 1 + 1)) z := by rwa [hreq]
        have hext : (q'.concat huz').IsPath := hq'_path.concat hzq' huz'
        have hle := hqmax x z (q'.concat huz') hext
        simp [hq'_len] at hle
      · -- Odd length `q.length = 2 * m + 1`: `Opp ⊆ image (fun k => 2 * (k + 1)) (range m)`, so `Opp.card ≤ m`
        have hOpp_sub : Opp ⊆ (Finset.range m).image (fun k => 2 * (k + 1)) := by
          intro j hj
          have hj1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
          have hj2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
          have hpar := (Finset.mem_filter.mp hj).2
          refine Finset.mem_image.mpr ⟨j / 2 - 1, Finset.mem_range.mpr (by omega), by omega⟩
        have hOpp_le : Opp.card ≤ m := le_trans (Finset.card_le_card hOpp_sub) Finset.card_image_le |>.trans (by simp)
        omega
    -- Apply `hkill` to `p₀` or `p₀.reverse`
    have hpos₀ : 0 < p₀.length := longest_path_length_pos G h hmax₀
    have hab₀ : a₀ ≠ b₀ := by
      intro heq; subst heq
      have hnil : p₀.Nil := Walk.isPath_iff_nil.mp hp₀
      rw [hnil.eq_nil] at hpos₀; simp at hpos₀
    have hmax_deg := secondSmallestDegree_le_max_degree G hab₀
    rcases le_total (G.degree a₀) (G.degree b₀) with hle | hle
    · rw [max_eq_right hle] at hmax_deg
      exact hkill p₀ hp₀ hmax₀ hham₀ hmax_deg
    · rw [max_eq_left hle] at hmax_deg
      have hmax_rev : ∀ (u v : α) (w : G.Walk u v), w.IsPath → w.length ≤ p₀.reverse.length := by
        intro u v w hw; rw [Walk.length_reverse]; exact hmax₀ u v w hw
      have hnot_rev : ¬ p₀.reverse.IsHamiltonian := by
        intro hhr
        exact hham₀ (by simpa [Walk.isHamiltonian_iff_isPath_and_length_eq, Walk.length_reverse] using hhr)
      exact hkill p₀.reverse hp₀.reverse hmax_rev hnot_rev hmax_deg

end WrittenOnTheWallII.GraphConjecture189


namespace WrittenOnTheWallII.GraphConjecture189.TriangleCase

open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M015.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M023.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M035.WrittenOnTheWallII.GraphConjecture189

/-- Every connected triangle-free graph satisfying the
even-distance bound has a Hamiltonian path. -/
theorem conjecture189_of_triangle_free {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (ht : ∀ x y t, G.Adj x y → G.Adj y t → ¬ G.Adj x t) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have he := distEven_le_of_max_le G hσ
  by_cases hdeg : 3 ≤ G.secondSmallestDegree
  · exact conjecture189_of_bipartite G h hσ (bipartite_of_triangle_free_of_three_le_second G h he ht hdeg)
  have hn := card_le_nine_of_second_le_two G h he (by omega)
  obtain ⟨a,b,p,hp,hm⟩ := exists_longest_path G
  refine ⟨a,b,p,?_⟩
  by_contra miss
  obtain ⟨_,_,_,hd,_⟩ | ⟨hl,hc⟩ := longest_path_omission_alternatives G h he p hp hm miss <;> omega

end WrittenOnTheWallII.GraphConjecture189.TriangleCase

end Wow189Traceability.Case03
