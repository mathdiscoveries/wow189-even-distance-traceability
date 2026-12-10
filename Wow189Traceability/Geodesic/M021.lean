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
public import Wow189Traceability.Geodesic.M006
public import Wow189Traceability.Geodesic.M007
public import Wow189Traceability.Geodesic.M008
public import Wow189Traceability.Geodesic.M009
public import Wow189Traceability.Geodesic.M011
public import Wow189Traceability.Geodesic.M012
public import Wow189Traceability.Geodesic.M013
public import Wow189Traceability.Geodesic.M014
public import Wow189Traceability.Geodesic.M015
public import Wow189Traceability.Geodesic.M016
public import Wow189Traceability.Geodesic.M017
public import Wow189Traceability.Geodesic.M018
public import Wow189Traceability.Geodesic.M019
public import Wow189Traceability.Geodesic.M020

@[expose] public section

namespace Wow189Traceability.Geodesic.M021

/-! Boundary order, combining the architect's degree completion with the distant-edge lemma. -/
namespace Wow189BoundaryOrder
open SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem traceable_of_ore_except_one (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (x : α)
    (bound : ∀ a b, a ≠ x → b ≠ x → Fintype.card α ≤ G.degree a + G.degree b + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let H : SimpleGraph α := {
    Adj := fun a b => G.Adj a b ∨ (a ≠ x ∧ b ≠ x ∧ a ≠ b)
    symm.symm := fun {a b} h => h.elim (fun e => Or.inl e.symm)
      (fun e => Or.inr ⟨e.2.1,e.1,e.2.2.symm⟩)
    loopless := ⟨fun v e => e.elim (G.loopless.irrefl v) (fun e => e.2.2 rfl)⟩ }
  apply _root_.Wow189Traceability.Geodesic.M008.RelativeOre.path_transfer G H
  · intro a b _ hab hnab
    obtain ⟨ha,hb,_⟩ := hab.resolve_left hnab
    exact bound a b ha hb
  · obtain ⟨y,hxy⟩ := h.preconnected.exists_adj_of_nontrivial x
    let rest := ((Finset.univ.erase x).erase y).toList
    have hall (v : α) : v ∈ x :: y :: rest := by
      simp [rest]
      tauto
    have hnd : (x :: y :: rest).Nodup := by
      simp [rest, hxy.ne, hxy.ne.symm, Finset.nodup_toList]
    have hout (z : α) (hz : z ∈ y :: rest) : z ≠ x := by
      intro e
      exact (List.nodup_cons.mp hnd).1 (e ▸ hz)
    have hc : (y :: rest).Pairwise H.Adj :=
      (List.nodup_cons.mp hnd).2.imp_of_mem fun ha hb hne =>
        Or.inr ⟨hout _ ha, hout _ hb, hne⟩
    have hchain : (x :: y :: rest).IsChain H.Adj :=
      List.isChain_cons_cons.mpr ⟨Or.inl hxy,hc.isChain⟩
    refine ⟨_,_,Walk.ofSupport (x :: y :: rest) (by simp) hchain,?_⟩
    intro v
    rw [Walk.support_ofSupport]
    exact le_antisymm (List.nodup_iff_count_le_one.mp hnd v)
      (List.count_pos_iff.mpr (hall v))

def pathDegreeCompletion (G : SimpleGraph α) [DecidableRel G.Adj] : SimpleGraph α where
  Adj a b := G.Adj a b ∨ (a ≠ b ∧ Fintype.card α ≤ G.degree a + G.degree b + 1)
  symm.symm := fun {a b} ab => ab.elim (fun e => Or.inl e.symm)
    (fun h => Or.inr ⟨h.1.symm,by simpa [Nat.add_comm (G.degree a) (G.degree b)] using h.2⟩)
  loopless := ⟨fun a h => h.elim (G.loopless.irrefl a) (fun q => q.1 rfl)⟩

omit [Nontrivial α] in
private lemma degree_gain_of_added_edge {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (incl : G ≤ H) {v w : α} (old : ¬ G.Adj v w) (newEdge : H.Adj v w) :
    G.degree v < H.degree v := by
  have sub : insert w (G.neighborFinset v) ⊆ H.neighborFinset v := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact (H.mem_neighborFinset _ _).mpr newEdge
    · exact (H.mem_neighborFinset _ _).mpr (incl ((G.mem_neighborFinset _ _).mp ht))
  have gain := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (fun hw => old ((G.mem_neighborFinset _ _).mp hw)),
    G.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at gain
  omega

/-- If every vertex of degree at least σ is within two steps of every other such
vertex at order 2σ + 2, one round of degree-sum additions raises every
nonexceptional degree above σ. The next round completes their clique. -/
theorem traceable_of_high_vertices_close (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (order : Fintype.card α = 2 * G.secondSmallestDegree + 2)
    (close : ∀ v w, G.secondSmallestDegree ≤ G.degree v →
      G.secondSmallestDegree ≤ G.degree w → G.dist v w ≤ 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨x, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun v : α => G.degree v) Finset.univ_nonempty
  have high (v : α) (ne : v ≠ x) : G.secondSmallestDegree ≤ G.degree v := by
    have hh := _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree G ne.symm
    simpa [max_eq_right (hmin v (Finset.mem_univ v))] using hh
  have far (v : α) (ne : v ≠ x) (eq : G.degree v = G.secondSmallestDegree) :
      2 < G.dist v x := by
    by_contra! near
    have allNear (w : α) : G.dist v w ≤ 2 := by
      by_cases wx : w = x
      · simpa [wx] using near
      · exact close v w (high v ne) (high w wx)
    have := _root_.Wow189Traceability.Geodesic.M001.WrittenOnTheWallII.GraphConjecture189.degree_bound_at_radius_two G hs v allNear
    omega
  obtain ⟨y, xy⟩ := h.preconnected.exists_adj_of_nontrivial x
  have dy : G.secondSmallestDegree < G.degree y := by
    have hy := high y xy.ne.symm
    by_contra! le
    have f := far y xy.ne.symm (le_antisymm le hy)
    rw [dist_eq_one_iff_adj.mpr xy.symm] at f
    omega
  let H := pathDegreeCompletion G
  have incl : G ≤ H := fun _ _ e => Or.inl e
  apply _root_.Wow189Traceability.Geodesic.M008.RelativeOre.path_transfer G H
  · intro a b _ e miss
    exact (e.resolve_left miss).2
  apply traceable_of_ore_except_one H (h.mono incl) x
  intro a b ha hb
  have raised (v : α) (hv : v ≠ x) : G.secondSmallestDegree < H.degree v := by
    have d := high v hv
    by_cases eq : G.degree v = G.secondSmallestDegree
    · have f := far v hv eq
      have miss : ¬ G.Adj v y := by
        intro vy
        have t := h.dist_triangle (u := v) (v := y) (w := x)
        rw [dist_eq_one_iff_adj.mpr vy, dist_eq_one_iff_adj.mpr xy.symm] at t
        omega
      have vy : v ≠ y := by intro he; subst v; omega
      have added : H.Adj v y := Or.inr ⟨vy, by omega⟩
      exact eq ▸ degree_gain_of_added_edge incl miss added
    · have inc : G.degree v ≤ H.degree v := SimpleGraph.degree_le_of_le incl
      omega
  have := raised a ha
  have := raised b hb
  omega

theorem traceable_of_distant_high_boundary_pair (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (heq : Fintype.card α = 2 * secondSmallestDegree G + 2)
    (v w : α) (hv : G.secondSmallestDegree ≤ G.degree v)
    (hw : G.secondSmallestDegree ≤ G.degree w) (far : 2 < G.dist v w) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  let H := G ⊔ fromEdgeSet {s(v,w)}
  have incl : G ≤ H := le_sup_left
  have miss : ¬ G.Adj v w := by
    intro e
    rw [dist_eq_one_iff_adj.mpr e] at far
    omega
  have ne : v ≠ w := by rintro rfl; simp at far
  have added : H.Adj v w := Or.inr ⟨Set.mem_singleton _, ne⟩
  have vGain := degree_gain_of_added_edge incl miss added
  have wGain := degree_gain_of_added_edge incl (fun e => miss e.symm) added.symm
  apply _root_.Wow189Traceability.Geodesic.M015.Wow189DistantEdge.remove_distant_edge_at_degree_sum G h v w far (by omega)
  let K := pathDegreeCompletion H
  have incl' : H ≤ K := fun _ _ e => Or.inl e
  have both : G ≤ K := incl.trans incl'
  apply _root_.Wow189Traceability.Geodesic.M008.RelativeOre.path_transfer H K
  · intro a b _ e non
    exact (e.resolve_left non).2
  obtain ⟨x, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun t : α => G.degree t) Finset.univ_nonempty
  have raised (t : α) (tx : t ≠ x) : G.secondSmallestDegree < K.degree t := by
    have sig := _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree G tx.symm
    rw [max_eq_right (hmin t (Finset.mem_univ t))] at sig
    have ht : G.degree t ≤ H.degree t := SimpleGraph.degree_le_of_le incl
    have hk : H.degree t ≤ K.degree t := SimpleGraph.degree_le_of_le incl'
    by_cases tv : t = v
    · subst t; omega
    by_cases tw : t = w
    · subst t; omega
    have gain {z : α} (tz : t ≠ z) (nz : ¬ G.Adj t z) (hz : G.secondSmallestDegree < H.degree z) :
        G.degree t < K.degree t :=
      degree_gain_of_added_edge both nz (Or.inr ⟨tz, by omega⟩ : K.Adj t z)
    by_cases ev : G.Adj t v
    · have non : ¬ G.Adj t w := by
        intro ew
        have d := h.dist_triangle (u := v) (v := t) (w := w)
        rw [dist_eq_one_iff_adj.mpr ev.symm, dist_eq_one_iff_adj.mpr ew] at d
        omega
      exact lt_of_le_of_lt sig (gain tw non (by omega))
    · exact lt_of_le_of_lt sig (gain tv ev (by omega))
  apply traceable_of_ore_except_one K (h.mono both) x
  intro a b ha hb
  have := raised a ha
  have := raised b hb
  omega

/-- At boundary order the even-distance condition guarantees a spanning path. -/
theorem traceable_at_boundary_order (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (order : Fintype.card α = 2 * G.secondSmallestDegree + 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  by_cases close : ∀ v w, G.secondSmallestDegree ≤ G.degree v →
      G.secondSmallestDegree ≤ G.degree w → G.dist v w ≤ 2
  · exact traceable_of_high_vertices_close G h hs order close
  · push Not at close
    obtain ⟨v,w,hv,hw,far⟩ := close
    exact traceable_of_distant_high_boundary_pair G h order v w hv hw far

#print axioms traceable_at_boundary_order
end Wow189BoundaryOrder
