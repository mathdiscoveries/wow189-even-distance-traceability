/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Geodesic.Ledger
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace Wow189Traceability.Case22

/-! Counting even distances along a shortest path. -/


/- Diameter split for the traceability conjecture. -/



/-! Bridges and complementary distance parities. -/


namespace Wow189Separator
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M006.Wow189Cut (Attached no_three_branches)
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
variable [DecidableRel G.Adj] [Nontrivial V]

/-- In every finite connected graph satisfying the even-distance bound, deleting any one vertex leaves at most two connected components. -/
private theorem components_after_deletion (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (v : V) : Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 2 := by
  classical
  let H := G.induce {w : V | w ≠ v}
  change Nat.card H.ConnectedComponent ≤ 2
  by_contra! hn
  have h3 : Fintype.card (Fin 3) ≤ Fintype.card H.ConnectedComponent := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h3
  let part (c : H.ConnectedComponent) := Finset.univ.filter
    (fun w : V => ∃ hw : w ≠ v, H.connectedComponentMk ⟨w,hw⟩ = c)
  have mem (c : H.ConnectedComponent) (w : V) :
      w ∈ part c ↔ ∃ hw : w ≠ v, H.connectedComponentMk ⟨w,hw⟩ = c := by simp [part]
  have att (c : H.ConnectedComponent) : Attached (G := G) v (part c) := by
    refine ⟨by simp [mem], ?_, ?_⟩
    · obtain ⟨x,hx⟩ := c.exists_rep
      exact ⟨x.val,(mem _ _).mpr ⟨x.property,hx⟩⟩
    · intro x hx y hxy
      by_cases hy : y = v
      · exact Or.inr hy
      obtain ⟨hx',hm⟩ := (mem _ _).mp hx
      have adj : H.Adj ⟨x,hx'⟩ ⟨y,hy⟩ := hxy
      exact Or.inl ((mem _ _).mpr ⟨hy,(ConnectedComponent.connectedComponentMk_eq_of_adj adj).symm.trans hm⟩)
  have dis (i j : Fin 3) (hne : i ≠ j) : Disjoint (part (e i)) (part (e j)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,ha⟩ := (mem _ _).mp hx
    obtain ⟨_,hb⟩ := (mem _ _).mp hy
    exact hne (e.injective (ha.symm.trans hb))
  exact no_three_branches h hs (att (e 0)) (att (e 1)) (att (e 2))
    (dis 0 1 (by decide)) (dis 0 2 (by decide)) (dis 1 2 (by decide))

end Wow189Separator


/-! Equality in the cardinal bound for a side of a cut. -/
namespace Wow189CutEquality
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M006.Wow189Cut (Attached branch_entry cross_dist)

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {A : Finset V}

/-- With maximal complement, only the entry itself can contribute an additional
even-distance vertex to the two counts at the cut and its entry. -/
private theorem no_even_on_tight_side (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (ha : Attached (G := G) v A) (size : Aᶜ.card = 2 * G.secondSmallestDegree + 1)
    {u w : V} (hu : u ∈ A) (vu : G.Adj v u) (hw : w ∈ A) (hne : w ≠ u) :
    ¬ (Even (G.dist v w) ∨ Even (G.dist u w)) := by
  classical
  let E (z : V) := Finset.univ.filter (fun t => Even (G.dist z t))
  have ub (z : V) : (E z).card ≤ 1 + G.secondSmallestDegree :=
    _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs z
  intro bad
  have sub : insert w (insert u Aᶜ) ⊆ E v ∪ E u := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simpa [E] using bad
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp [E]
    · have step := cross_dist h Aᶜ (a := v) (b := u) (by simpa using ha.1)
          (by simpa using hu) vu ht (by
            intro x hx y hy xy
            exact (ha.2.2 y (by simpa using hy) x xy.symm).resolve_left (Finset.mem_compl.mp hx))
      simp only [E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff]
      omega
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_insert_of_notMem (by simp [hne,hw]),
      Finset.card_insert_of_notMem (by simpa using hu),size] at bound
  have := ub v
  have := ub u
  omega

/-- If a cut side has a complement of size twice the
second-smallest degree plus one, the side and its attachment vertex induce a clique. -/
private theorem tight_side_clique (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (ha : Attached (G := G) v A) (size : Aᶜ.card = 2 * G.secondSmallestDegree + 1) :
    (∀ x ∈ A, G.Adj v x) ∧ (∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) := by
  obtain ⟨u,hu,vu⟩ := branch_entry h ha
  have odd (w : V) (hw : w ∈ A) : ¬ Even (G.dist v w) := by
    by_cases e : w = u
    · simp [e,dist_eq_one_iff_adj.mpr vu]
    · exact fun ev => no_even_on_tight_side h hs ha size hu vu hw e (Or.inl ev)
  have near {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (hh : ¬ Even (G.dist a c)) :
      G.Adj a c := by
    have le := h.dist_triangle (u := a) (v := b) (w := c)
    rw [dist_eq_one_iff_adj.mpr ab,dist_eq_one_iff_adj.mpr bc] at le
    rw [Nat.even_iff] at hh
    apply dist_eq_one_iff_adj.mp
    omega
  have all_adj (x : V) (hx : x ∈ A) : G.Adj v x := by
    by_contra missed
    obtain ⟨p⟩ := h.preconnected x v
    have keep {a b : V} (q : G.Walk a b) (inside : a ∈ A) (bad : ¬ G.Adj v a) : b ∈ A := by
      induction q with
      | nil => exact inside
      | @cons a t b at' q ih =>
        rcases ha.2.2 a inside t at' with ht | rfl
        · exact ih ht (fun vt => bad (near vt at'.symm (odd a inside)))
        · exact (bad at'.symm).elim
    exact ha.1 (keep p hx missed)
  refine ⟨all_adj,?_⟩
  intro x hx y hy ne
  exact near (all_adj x hx).symm (all_adj y hy) (fun ev =>
    no_even_on_tight_side h hs ha size hx (all_adj x hx) hy ne.symm (Or.inr ev))

end Wow189CutEquality


namespace Wow189CutEquality
open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M006.Wow189Cut (Attached branch_entry)
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {v : V} {A B : Finset V}

private theorem tight_large_side_degree (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (ha : Attached (G := G) v A) (hb : Attached (G := G) v B) (dis : Disjoint A B)
    (sa : Aᶜ.card = 2 * G.secondSmallestDegree + 1) (low : G.secondSmallestDegree ≤ A.card)
    (sb : B.card = 2 * G.secondSmallestDegree) (z : (B : Set V)) :
    G.secondSmallestDegree ≤ (G.induce (B : Set V)).degree z := by
  obtain ⟨entries, _⟩ := tight_side_clique h hs ha sa
  have ub (x : V) : G.distEven x ≤ 1 + G.secondSmallestDegree :=
    _root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.distEven_le G hs x
  have inside := congrArg Finset.card (G.map_neighborFinset_induce (s := (B : Set V)) z)
  have eq : (G.neighborFinset z.val ∩ B).card = (G.induce (B : Set V)).degree z := by
    convert (show _ from inside.symm) using 1 <;> simp <;> congr 1 <;> exact Subsingleton.elim _ _
  classical
  let E (x : V) := Finset.univ.filter (fun y => Even (G.dist x y))
  have ubE (x : V) : (E x).card ≤ 1 + G.secondSmallestDegree := by
    simpa [E, SimpleGraph.distEven] using ub x
  have alldist {x y : V} (xv : G.Adj x v) (vy : G.Adj v y) :
      G.dist x y ≤ 2 := by
    have t := h.dist_triangle (u := x) (v := v) (w := y)
    simpa [dist_eq_one_iff_adj.mpr xv, dist_eq_one_iff_adj.mpr vy] using t
  have universal {b : V} (bin : b ∈ B) (vb : G.Adj v b) {y : V} (yin : y ∈ B)
      (byne : b ≠ y) : G.Adj b y := by
    have outside : b ∉ A := fun hm => Finset.disjoint_left.mp dis hm bin
    have evenA : A ⊆ E b := by
      intro w hw
      have nonadj : ¬ G.Adj b w := by
        intro e
        rcases ha.2.2 w hw b e.symm with hh | hh
        · exact outside hh
        · exact vb.ne hh.symm
      have near := alldist vb.symm (entries _ hw)
      have n1 : G.dist b w ≠ 1 := fun eq => nonadj (dist_eq_one_iff_adj.mp eq)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Nat.even_iff]
      omega
    have odd {w : V} (win : w ∈ B) (nw : w ≠ b) : ¬ Even (G.dist b w) := by
      intro ev
      have wa : w ∉ A := fun hm => Finset.disjoint_left.mp dis hm win
      have sub : insert w (insert b A) ⊆ E b :=
        Finset.insert_subset (by simpa [E] using ev)
          (Finset.insert_subset (by simp [E]) evenA)
      have sz := Finset.card_le_card sub
      rw [Finset.card_insert_of_notMem (by simp [nw, wa]), Finset.card_insert_of_notMem outside] at sz
      have := ubE b
      omega
    have noTwo {w t : V} (win : w ∈ B) (bad : ¬ G.Adj b w) (ne : w ≠ b)
        (wt : G.Adj w t) (bt : G.Adj b t) : False := by
      have d := h.dist_triangle (u := b) (v := t) (w := w)
      rw [dist_eq_one_iff_adj.mpr bt, dist_eq_one_iff_adj.mpr wt.symm] at d
      have par := odd win ne
      rw [Nat.even_iff] at par
      exact bad (dist_eq_one_iff_adj.mp (by omega))
    by_contra bad
    obtain ⟨p⟩ := h.preconnected y v
    have keep {w t : V} (q : G.Walk w t) (win : w ∈ B) (ne : w ≠ b)
        (bad : ¬ G.Adj b w) : t ∈ B := by
      induction q with
      | nil => exact win
      | @cons w x t edge q ih =>
        rcases hb.2.2 w win x edge with xin | rfl
        · exact ih xin (fun eq => bad (eq ▸ edge.symm)) (fun bx => noTwo win bad ne edge bx)
        · exact (noTwo win bad ne edge vb.symm).elim
    exact hb.1 (keep p yin byne.symm bad)
  obtain ⟨b, bin, vb⟩ := branch_entry h hb
  have close {x y : V} (xin : x ∈ B) (yin : y ∈ B) : G.dist x y ≤ 2 := by
    have one {w : V} (win : w ∈ B) : G.dist b w ≤ 1 := by
      by_cases eq : b = w
      · simp [eq]
      · rw [dist_eq_one_iff_adj.mpr (universal bin vb win eq)]
    have d := h.dist_triangle (u := x) (v := b) (w := y)
    rw [G.dist_comm (u := x) (v := b)] at d
    have := one xin
    have := one yin
    omega
  have count := Finset.card_sdiff_add_card_inter B (G.neighborFinset z.val)
  rw [Finset.inter_comm, eq, sb] at count
  by_cases vz : G.Adj v z.val
  · have sub : B \ G.neighborFinset z.val ⊆ {z.val} := by
      intro w hw
      obtain ⟨win, nw⟩ := Finset.mem_sdiff.mp hw
      exact Finset.mem_singleton.mpr (by
        by_contra ne
        exact nw ((G.mem_neighborFinset _ _).mpr (universal z.property vz win (Ne.symm ne))))
    have sz := Finset.card_le_card sub
    simp only [Finset.card_singleton] at sz
    have pos := Finset.card_pos.mpr hb.2.1
    omega
  · have sub : insert v (B \ G.neighborFinset z.val) ⊆ E z.val := by
      intro w hw
      have near : G.dist z.val w ≤ 2 := by
        rcases Finset.mem_insert.mp hw with heq | hw
        · subst w
          by_cases zb : z.val = b
          · exact (vz (zb ▸ vb)).elim
          · have d := h.dist_triangle (u := z.val) (v := b) (w := v)
            rw [dist_eq_one_iff_adj.mpr (universal bin vb z.property (Ne.symm zb)).symm,
              dist_eq_one_iff_adj.mpr vb.symm] at d
            exact d
        · exact close z.property (Finset.mem_sdiff.mp hw).1
      have no : ¬ G.Adj z.val w := by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact fun e => vz e.symm
        · exact fun e => (Finset.mem_sdiff.mp hw).2 ((G.mem_neighborFinset _ _).mpr e)
      have n1 : G.dist z.val w ≠ 1 := fun eq => no (dist_eq_one_iff_adj.mp eq)
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Nat.even_iff]
      omega
    have sz := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem (fun hm => hb.1 (Finset.mem_sdiff.mp hm).1)] at sz
    have := ubE z.val
    omega

end Wow189CutEquality

namespace Wow189CutVertex
open SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

private theorem traceable_extremal_cut_side (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    {v : α} {A B : Finset α}
    (hA : _root_.Wow189Traceability.Geodesic.M006.Wow189Cut.Attached (G := G) v A)
    (hB : _root_.Wow189Traceability.Geodesic.M006.Wow189Cut.Attached (G := G) v B)
    (hAB : Disjoint A B) (hcov : ∀ w, w ≠ v → w ∈ A ∨ w ∈ B)
    (hBsize : B.card = 2 * G.secondSmallestDegree) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hsplit := _root_.Wow189Traceability.Geodesic.M011.Wow189TwoSides.card_split hA hB hAB hcov
  have hcompl := Finset.card_add_card_compl A
  have hAc : Aᶜ.card = 2 * G.secondSmallestDegree + 1 := by omega
  have hcl := Wow189CutEquality.tight_side_clique h hσ hA hAc
  have hdeg : ∀ z : (B : Set α), G.secondSmallestDegree ≤ (G.induce (B : Set α)).degree z := by
    by_cases hlow : ∃ a ∈ A, G.degree a < G.secondSmallestDegree
    · exact _root_.Wow189Traceability.Geodesic.M012.Wow189CutEquality.tight_side_degree_of_low_opposite
        h hσ hA hB hAB hlow hBsize
    · push Not at hlow
      obtain ⟨a, ha⟩ := hA.2.1
      have hle := (_root_.Wow189Traceability.Geodesic.M006.Wow189Cut.high_branch_size hA ha).1
      have hge := hlow a ha
      exact Wow189CutEquality.tight_large_side_degree h hσ hA hB hAB hAc (by omega) hBsize
  apply _root_.Wow189Traceability.Geodesic.M009.Wow189RootedSide.traceable_clique_ore_cut h hA.1 hB hAB
    (fun w => by
      by_cases hw : w = v
      · exact Or.inl hw
      · exact Or.inr (hcov w hw)) hcl
  intro x y _ _
  have hx := hdeg x
  have hy := hdeg y
  omega

private lemma rooted_submax_branch_path (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    {v : α} {A B : Finset α}
    (hA : _root_.Wow189Traceability.Geodesic.M006.Wow189Cut.Attached (G := G) v A)
    (hB : _root_.Wow189Traceability.Geodesic.M006.Wow189Cut.Attached (G := G) v B)
    (hAB : Disjoint A B) (hsmall : A.card < 2 * G.secondSmallestDegree) :
    ∃ l : List α, (v :: l).Nodup ∧ (v :: l).IsChain G.Adj ∧
      ∀ w, w ∈ v :: l ↔ w = v ∨ w ∈ A := by
  by_cases ore : ∀ a b : (A : Set α), a ≠ b → ¬ G.Adj a.val b.val →
      A.card ≤ (G.induce (A : Set α)).degree a + (G.induce (A : Set α)).degree b
  · obtain ⟨u, hu, vu⟩ := _root_.Wow189Traceability.Geodesic.M006.Wow189Cut.branch_entry h hA
    obtain ⟨l, nd, ch, mem⟩ := _root_.Wow189Traceability.Geodesic.M009.Wow189RootedSide.rooted_side_of_ore
      A hu ore
    exact ⟨u :: l, List.nodup_cons.mpr ⟨fun hv => hA.1 ((mem v).mp hv), nd⟩,
      List.isChain_cons_cons.mpr ⟨vu, ch⟩, fun w => by simp only [List.mem_cons, mem w]⟩
  · push Not at ore
    obtain ⟨a, b, ne, non, deficit⟩ := ore
    exact _root_.Wow189Traceability.Geodesic.M019.Wow189CutRoot.rooted_submax_branch_of_deficient_pair G h hσ hA hB hAB hsmall a b ne non deficit

private theorem traceable_two_sides (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (v : α) (hc : Nat.card (G.induce {w : α | w ≠ v}).ConnectedComponent = 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨A, B, hA, hB, hAB, hcov⟩ :=
    _root_.Wow189Traceability.Geodesic.M011.Wow189TwoSides.two_branches v hc
  have hAle := _root_.Wow189Traceability.Geodesic.M011.Wow189TwoSides.side_card_le h hσ hA hB hAB
  have hBle := _root_.Wow189Traceability.Geodesic.M011.Wow189TwoSides.side_card_le h hσ hB hA hAB.symm
  by_cases hBeq : B.card = 2 * G.secondSmallestDegree
  · exact traceable_extremal_cut_side G h hσ hA hB hAB hcov hBeq
  by_cases hAeq : A.card = 2 * G.secondSmallestDegree
  · exact traceable_extremal_cut_side G h hσ hB hA hAB.symm
      (fun w hw => (hcov w hw).symm) hAeq
  obtain ⟨lA, ndA, chA, memA⟩ := rooted_submax_branch_path G h hσ hA hB hAB (by omega)
  obtain ⟨lB, ndB, chB, memB⟩ := rooted_submax_branch_path G h hσ hB hA hAB.symm (by omega)
  have hvA : v ∉ lA := (List.nodup_cons.mp ndA).1
  have hvB : v ∉ lB := (List.nodup_cons.mp ndB).1
  have inA : ∀ x ∈ lA, x ∈ A := fun x hx =>
    ((memA x).mp (List.mem_cons_of_mem _ hx)).resolve_left (fun e => hvA (e ▸ hx))
  have inB : ∀ x ∈ lB, x ∈ B := fun x hx =>
    ((memB x).mp (List.mem_cons_of_mem _ hx)).resolve_left (fun e => hvB (e ▸ hx))
  let route := lA.reverse ++ v :: lB
  have nd : route.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(List.reverse_perm _).nodup_iff.mpr (List.nodup_cons.mp ndA).2, ndB, ?_⟩
    intro x hx y hy eq
    subst y
    have hxA : x ∈ A := inA x (List.mem_reverse.mp hx)
    rcases List.mem_cons.mp hy with rfl | hxB
    · exact hA.1 hxA
    · exact Finset.disjoint_left.mp hAB hxA (inB x hxB)
  have ch : route.IsChain G.Adj := by
    apply List.isChain_append.mpr
    refine ⟨List.isChain_reverse.mpr ((List.isChain_cons.mp chA).2.imp fun _ _ e => e.symm),
      chB, ?_⟩
    intro x hx y hy
    have hy' : v = y := by simpa using hy
    subst y
    rw [List.getLast?_reverse] at hx
    exact ((List.isChain_cons.mp chA).1 x hx).symm
  have ne : route ≠ [] := by simp [route]
  refine ⟨_, _, Walk.ofSupport route ne ch, ?_⟩
  intro w
  rw [Walk.support_ofSupport]
  apply le_antisymm (List.nodup_iff_count_le_one.mp nd w)
  apply List.count_pos_iff.mpr
  by_cases hw : w = v
  · simp [route, hw]
  · rcases hcov w hw with hwA | hwB
    · have hm : w ∈ lA := (List.mem_cons.mp ((memA w).mpr (Or.inr hwA))).resolve_left hw
      exact List.mem_append_left _ (List.mem_reverse.mpr hm)
    · exact List.mem_append_right _ ((memB w).mpr (Or.inr hwB))

/-- A connected graph satisfying the even-distance bound has a Hamiltonian path if deleting some vertex leaves at least two components. -/
theorem traceable_of_cut_vertex (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (cut : ∃ v, 2 ≤ Nat.card (G.induce {w : α | w ≠ v}).ConnectedComponent) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨v,hv⟩ := cut
  have le := Wow189Separator.components_after_deletion h hs v
  exact traceable_two_sides G h hs v (by omega)

end Wow189CutVertex


/-! End-layer saturation on a geodesic of length five. -/

open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (low_unique)
open _root_.Wow189Traceability.Geodesic.M025.Wow189FiveFar (low_far_neighbor)
open _root_.Wow189Traceability.Geodesic.M028.Wow189EvenSpheres (sphere_two_four_card_le)
open _root_.Wow189Traceability.Geodesic.M030.Wow189ThinLayer (two_le_internal_sphere eccentric_low_deficit)
open _root_.Wow189Traceability.Geodesic.M031.Wow189FarLayer (far_layer_internal_degree near_layer_size far_layer_size)


open SimpleGraph
/-! Degree bounds from the distance profiles of witnesses to a five-edge geodesic. -/


/- Degree bounds from the distance profiles of witnesses to a five-edge geodesic. -/


/-! Endpoint restrictions for a tight second sphere. -/


/-! High vertices at distance at least three. -/

end Wow189Traceability.Case22
