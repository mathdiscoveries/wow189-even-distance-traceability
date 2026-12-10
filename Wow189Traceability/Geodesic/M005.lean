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

@[expose] public section

namespace Wow189Traceability.Geodesic.M005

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

end Wow189Cut
