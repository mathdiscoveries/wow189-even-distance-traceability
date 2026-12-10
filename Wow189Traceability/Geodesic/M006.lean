/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Geodesic.M001
public import Wow189Traceability.Geodesic.M002
public import Wow189Traceability.Geodesic.M003
public import Wow189Traceability.Geodesic.M004
public import Wow189Traceability.Geodesic.M005

@[expose] public section

namespace Wow189Traceability.Geodesic.M006

namespace Wow189Cut
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
variable [DecidableRel G.Adj] [Nontrivial V]

-- The single-crossing distance argument from the bridge bank also works
-- when the separator has many neighbors on either side.
omit [Fintype V] [DecidableRel G.Adj] [Nontrivial V] in
/-- Distances from the far endpoint of the unique crossing edge. -/
lemma cross_dist (h : G.Connected) (S : Finset V) {a b w : V}
    (_ha : a ∈ S) (hb : b ∉ S) (hab : G.Adj a b) (hw : w ∈ S)
    (hc : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = a) :
    G.dist b w = G.dist a w + 1 := by
  let f (v : V) := if v ∈ S then G.dist v w else G.dist a w + 1
  have step {x y : V} (he : G.Adj x y) : f x ≤ f y + 1 := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [f,hx,hy]
    · have hxy := h.dist_triangle (u := x) (v := y) (w := w)
      rw [dist_eq_one_iff_adj.mpr he] at hxy
      omega
    · rw [hc x hx y hy he]
      omega
    · rw [hc y hy x hx he.symm]
  have bound {x y : V} (p : G.Walk x y) : f x ≤ p.length + f y := by
    induction p with
    | nil => simp
    | cons he p ih =>
      have := step he
      simp only [Walk.length_cons]
      omega
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist b w
  have lower := bound p
  simp only [f, if_neg hb, if_pos hw, SimpleGraph.dist_self, hp, Nat.add_zero] at lower
  have upper := h.dist_triangle (u := b) (v := a) (w := w)
  rw [dist_eq_one_iff_adj.mpr hab.symm] at upper
  omega


/-- Outside a branch attached only at v, u and v see opposite parities.
The vertex u itself supplies an additional even-distance incidence. -/
theorem outside_bound (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (S : Finset V) {v u : V} (hv : v ∈ S) (hu : u ∉ S) (he : G.Adj v u)
    (hc : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y → x = v) :
    S.card ≤ 2 * G.secondSmallestDegree + 1 := by
  classical
  let E (a : V) := Finset.univ.filter (fun w => Even (G.dist a w))
  have ub (a : V) : (E a).card ≤ 1 + G.secondSmallestDegree :=
    (Finset.le_max' _ _ (Finset.mem_image_of_mem G.distEven (Finset.mem_univ a))).trans hs
  have sub : insert u S ⊆ E u ∪ E v := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp [E]
    · have eq := cross_dist h S hv hu he hw hc
      simp only [E, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff]
      omega
  have hc' := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_insert_of_notMem hu] at hc'
  have := ub u
  have := ub v
  omega

/-- A branch can meet its complement only through v. -/
def Attached (v : V) (S : Finset V) : Prop :=
  v ∉ S ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S ∨ y = v

omit [DecidableRel G.Adj] [Nontrivial V] [Fintype V] in
lemma branch_entry (h : G.Connected) {v : V} {A : Finset V} (ha : Attached (G := G) v A) :
    ∃ u ∈ A, G.Adj v u := by
  obtain ⟨x,hx⟩ := ha.2.1
  obtain ⟨p⟩ := h.preconnected x v
  by_contra! no
  have keep {a b : V} (q : G.Walk a b) (hh : a ∈ A) : b ∈ A := by
    induction q with
    | nil => exact hh
    | @cons a b c e q ih =>
      apply ih
      rcases ha.2.2 a hh b e with hb | rfl
      · exact hb
      · exact (no a hh e.symm).elim
  exact ha.1 (keep p hx)

lemma high_branch_size {v : V} {B : Finset V} (hb : Attached (G := G) v B)
    {x : V} (hx : x ∈ B) :
    G.degree x ≤ B.card ∧
      (B.card ≤ G.degree x → G.Adj x v) := by
  classical
  have sub : G.neighborFinset x ⊆ insert v (B.erase x) := by
    intro y hy
    have he := (G.mem_neighborFinset _ _).mp hy
    rcases hb.2.2 x hx y he with h | rfl
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he.ne.symm,h⟩)
    · exact Finset.mem_insert_self _ _
  have hv : v ∉ B.erase x := fun h => hb.1 (Finset.mem_of_mem_erase h)
  have sz : (insert v (B.erase x)).card = B.card := by
    rw [Finset.card_insert_of_notMem hv, Finset.card_erase_of_mem hx]
    have := Finset.card_pos.mpr hb.2.1
    omega
  have le := Finset.card_le_card sub
  rw [G.card_neighborFinset_eq_degree,sz] at le
  refine ⟨le,fun h => ?_⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by simpa [sz] using h)
  exact (G.mem_neighborFinset _ _).mp (eq ▸ Finset.mem_insert_self _ _)

/-- Two branches with all degrees at least σ use the whole outside budget
of a third branch, forcing both to be entirely adjacent to the separator. -/
theorem exclude_two_high_branches (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {v : V} {A B C : Finset V}
    (ha : Attached (G := G) v A) (hb : Attached (G := G) v B) (hc : Attached (G := G) v C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (high : ∀ x ∈ B ∪ C, G.secondSmallestDegree ≤ G.degree x) : False := by
  classical
  obtain ⟨u,hu,he⟩ := branch_entry h ha
  have out := outside_bound h hs Aᶜ (by simpa using ha.1) (by simpa using hu) he (by
    intro x hx y hy e
    have hy' : y ∈ A := by simpa using hy
    exact (ha.2.2 y hy' x e.symm).resolve_left (Finset.mem_compl.mp hx))
  have dis : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨ab,ac⟩
  have vu : v ∉ B ∪ C := by simp [hb.1,hc.1]
  have sub : insert v (B ∪ C) ⊆ Aᶜ := by
    intro x hx
    rw [Finset.mem_compl]
    rcases Finset.mem_insert.mp hx with rfl | hmem
    · exact ha.1
    · exact fun ka => Finset.disjoint_left.mp dis ka hmem
  have count := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem vu,Finset.card_union_of_disjoint bc] at count
  obtain ⟨b,hb'⟩ := hb.2.1
  obtain ⟨c,hc'⟩ := hc.2.1
  have bsz := (high b (Finset.mem_union_left _ hb')).trans (high_branch_size hb hb').1
  have csz := (high c (Finset.mem_union_right _ hc')).trans (high_branch_size hc hc').1
  have eqB : B.card = G.secondSmallestDegree := by omega
  have eqC : C.card = G.secondSmallestDegree := by omega
  have incl : B ∪ C ⊆ Finset.univ.filter (fun x => G.dist u x = 2) := by
    intro x hx
    have hev : G.Adj x v := by
      have hd := high x hx
      rcases Finset.mem_union.mp hx with hB | hC
      · exact (high_branch_size hb hB).2 (by omega)
      · exact (high_branch_size hc hC).2 (by omega)
    have eq := cross_dist h Aᶜ (by simpa using ha.1) (by simpa using hu) he
      (sub (Finset.mem_insert_of_mem hx)) (by
        intro a ha' y hy e
        exact (ha.2.2 y (by simpa using hy) a e.symm).resolve_left (Finset.mem_compl.mp ha'))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [eq,dist_eq_one_iff_adj.mpr hev.symm]⟩
  have le := (Finset.card_le_card incl).trans
    (_root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.sphere_two_card_le G hs u)
  rw [Finset.card_union_of_disjoint bc,eqB,eqC] at le
  have pos := Finset.card_pos.mpr hb.2.1
  omega

/-- Three disjoint nonempty branches cannot attach to a single vertex. -/
theorem no_three_branches (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {v : V} {A B C : Finset V}
    (ha : Attached (G := G) v A) (hb : Attached (G := G) v B) (hc : Attached (G := G) v C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C) : False := by
  classical
  obtain ⟨x,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun w => G.degree w) Finset.univ_nonempty
  have good (S : Finset V) (hx : x ∉ S) (w : V) (hw : w ∈ S) :
      G.secondSmallestDegree ≤ G.degree w := by
    have ne : x ≠ w := fun e => hx (e ▸ hw)
    have := _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree G ne
    simpa [max_eq_right (hmin w (Finset.mem_univ w))] using this
  by_cases hB : x ∈ B
  · exact exclude_two_high_branches h hs hb ha hc ab.symm bc ac (good _ (by
      simp [Finset.disjoint_right.mp ab hB,Finset.disjoint_left.mp bc hB]))
  by_cases hC : x ∈ C
  · exact exclude_two_high_branches h hs hc ha hb ac.symm bc.symm ab (good _ (by
      simp [Finset.disjoint_right.mp ac hC,hB]))
  exact exclude_two_high_branches h hs ha hb hc ab ac bc (good _ (by simp [hB,hC]))

end Wow189Cut
