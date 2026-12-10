/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Cases.C01
public import Wow189Traceability.Cases.C02
public import Wow189Traceability.Cases.C03
public import Wow189Traceability.Cases.C04
public import Wow189Traceability.Cases.C05
public import Wow189Traceability.Cases.C06
public import Wow189Traceability.Cases.C07
public import Wow189Traceability.Cases.C08
public import Wow189Traceability.Cases.C09
public import Wow189Traceability.Cases.C10
public import Wow189Traceability.Cases.C11
public import Wow189Traceability.Cases.C12
public import Wow189Traceability.Cases.C13
public import Wow189Traceability.Cases.C14
public import Wow189Traceability.Cases.C15
public import Wow189Traceability.Cases.C16
public import Wow189Traceability.Cases.C17
public import Wow189Traceability.Cases.C18
public import Wow189Traceability.Geodesic.M023
public import Wow189Traceability.Cases.C20
public import Wow189Traceability.Cases.C21
public import Wow189Traceability.Cases.C22
public import Wow189Traceability.Cases.C23
public import Wow189Traceability.Cases.C25
public import Wow189Traceability.Cases.C26
public import Wow189Traceability.Cases.C27

/-!
# Root Library: Partial Results on DeLaViña WOWII Conjecture 189 (`Wow189Traceability`)

Exports all 26 pure-kernel Lean 4 theorems matching `Challenge.lean` (`comparator.json`).
Zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace Wow189Traceability

open SimpleGraph Finset

section TraceabilityClasses

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem conjecture189_of_diam_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hdiam : ∀ u v : α, G.dist u v ≤ 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case01.WrittenOnTheWallII.GraphConjecture189.conjecture189_of_diam_le_two G h hσ hdiam

theorem conjecture189_of_bipartite (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hbip : ∃ c : α → Bool, ∀ u v : α, G.Adj u v → c u ≠ c v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case02.WrittenOnTheWallII.GraphConjecture189.conjecture189_of_bipartite G h hσ hbip

theorem conjecture189_of_triangle_free (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (ht : ∀ x y t, G.Adj x y → G.Adj y t → ¬ G.Adj x t) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case03.WrittenOnTheWallII.GraphConjecture189.TriangleCase.conjecture189_of_triangle_free G h hσ ht

theorem conjecture189_of_four_cycle_free (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hsq : ∀ x y : α, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case04.WrittenOnTheWallII.GraphConjecture189.FourCycleCase.conjecture189_of_four_cycle_free G h hσ hsq

theorem conjecture189_of_no_induced_two_edges (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hcross : ∀ z s y t : α, G.Adj z s → G.Adj y t →
      G.Adj z y ∨ G.Adj z t ∨ G.Adj s y ∨ G.Adj s t) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case05.WrittenOnTheWallII.GraphConjecture189.InducedMatchingCase.conjecture189_of_no_induced_two_edges G h hσ hcross

theorem conjecture189_of_independence_at_most_three (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (bound : (univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (small : G.indepNum ≤ 3) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case06.WrittenOnTheWallII.GraphConjecture189.ExteriorIndependenceCase.conjecture189_of_independence_at_most_three G h bound small

theorem conjecture189_of_order_and_second_degree (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (order : Fintype.card α ≤ 2 * G.secondSmallestDegree + 1 +
      min G.minDegree ((G.secondSmallestDegree + 1) / 2)) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case07.WrittenOnTheWallII.GraphConjecture189.DetourOrderCase.conjecture189_of_order_and_second_degree G h hσ order

theorem conjecture189_of_edge_on_no_odd_cycle (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {u v : α} (edge : G.Adj u v)
    (cycles : ∀ c : G.Walk u u, c.IsCycle → c.getVert 1 = v → Even c.length) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case08.WrittenOnTheWallII.GraphConjecture189.OddEdgeCase.conjecture189_of_edge_on_no_odd_cycle G h hσ edge cycles

theorem conjecture189_of_edge_tie_bound (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {u v : α} (edge : G.Adj u v)
    (ties : (univ.filter fun w => G.dist u w = G.dist v w).card ≤
      2 * (univ.filter fun w => G.dist u w = G.dist v w ∧ Even (G.dist u w)).card + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case09.WrittenOnTheWallII.GraphConjecture189.EdgeParityCase.conjecture189_of_edge_tie_bound G h hσ edge ties

theorem conjecture189_of_block_graph (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (sep : ∀ x y : α, x ≠ y → ¬ G.Adj x y →
      ∃ c : α, ∃ hx : x ≠ c, ∃ hy : y ≠ c,
        ¬ (G.induce {v | v ≠ c}).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case10.WrittenOnTheWallII.GraphConjecture189.BlockGraphCase.conjecture189_of_block_graph G h hσ sep

theorem conjecture189_of_leaf (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (z : α) (hz : G.degree z = 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case11.WrittenOnTheWallII.GraphConjecture189.PendantCase.conjecture189_of_leaf G h hσ z hz

theorem conjecture189_of_degree_sum_ge_card_sub_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hsum : ∀ x y : α, x ≠ y → ¬ G.Adj x y → Fintype.card α ≤ G.degree x + G.degree y + 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case12.WrittenOnTheWallII.GraphConjecture189.LongestPathCases.conjecture189_of_degree_sum_ge_card_sub_two G h hσ hsum

theorem conjecture189_of_traceable_deletion (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (z : α) (hdeg : secondSmallestDegree G < 2 * G.degree z)
    (hdel : ∃ (a b : {v : α // v ≠ z}) (q : (G.induce {v : α | v ≠ z}).Walk a b),
      q.IsHamiltonian) :
    ∃ (a b : α) (p : G.Walk a b), p.IsHamiltonian :=
  Case13.WrittenOnTheWallII.GraphConjecture189.conjecture189_of_traceable_deletion G h hσ z hdeg hdel

theorem conjecture189_of_path_missing_at_most_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hdeg : ∀ z, secondSmallestDegree G < 2 * G.degree z)
    {c d : α} (q : G.Walk c d) (hq : q.IsPath) (hlen : Fintype.card α ≤ q.length + 3) :
    ∃ (a b : α) (p : G.Walk a b), p.IsHamiltonian :=
  Case14.WrittenOnTheWallII.GraphConjecture189.conjecture189_of_path_missing_at_most_two G h hσ hdeg q hq hlen

end TraceabilityClasses

section LongestPathAndExteriorStructure

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

theorem longest_path_endpoints_cover_vertex_deletion (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (c : α) (x : {v : α // v ≠ c}) :
    (∃ ha : a ≠ c, (G.induce {v | v ≠ c}).Reachable x ⟨a, ha⟩) ∨
    (∃ hb : b ≠ c, (G.induce {v | v ≠ c}).Reachable x ⟨b, hb⟩) :=
  Case15.WrittenOnTheWallII.GraphConjecture189.CutEndpointCase.longest_path_endpoints_cover_vertex_deletion G h hσ p hp hm c x

theorem exists_longer_path_of_biclique_exterior_component (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (L R : Finset α) (dis : Disjoint L R) (size : 2 ≤ L.card) (sizeR : 2 ≤ R.card)
    (out : ∀ v ∈ L ∪ R, v ∉ p.support)
    (leftN : ∀ v ∈ L, (G.neighborFinset v).filter (· ∉ p.support) = R)
    (rightN : ∀ v ∈ R, (G.neighborFinset v).filter (· ∉ p.support) = L) :
    ∃ x y : α, ∃ q : G.Walk x y, q.IsPath ∧ p.length < q.length :=
  Case16.WrittenOnTheWallII.GraphConjecture189.exists_longer_path_of_biclique_exterior_component G h hσ p hp L R dis size sizeR out leftN rightN

theorem longer_path_of_small_exterior_component (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (bound : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (hs : 2 ≤ G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (path : p.IsPath)
    (C : Finset α) {z w : α} (hz : z ∈ C) (hw : w ∈ C) (edge : G.Adj z w)
    (out : ∀ v ∈ C, v ∉ p.support)
    (closed : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C)
    (size : C.card ≤ (G.secondSmallestDegree + 1) / 2 ∨
      (C.card ≤ (G.secondSmallestDegree + 1) / 2 + 1 ∧
        ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ¬ G.Adj x y)) :
    ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ p.length < q.length :=
  Case17.WrittenOnTheWallII.GraphConjecture189.ExteriorOrder.longer_path_of_small_exterior_component G h bound hs p path C hz hw edge out closed size

theorem longer_path_or_quadratic_length_of_critical_exterior (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (bound : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (C : Finset α) (three : 3 ≤ C.card) (critical : 2 * C.card = G.secondSmallestDegree + 2)
    {z w : α} (hz : z ∈ C) (hw : w ∈ C) (edge : G.Adj z w)
    (out : ∀ v ∈ C, v ∉ p.support)
    (closed : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C) :
    (∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ p.length < q.length) ∨
    (C.card * C.card + C.card ≤ p.length + 2 ∧ ∀ r ∈ C, G.secondSmallestDegree ≤ G.degree r →
      let S := (G.neighborFinset r).filter (· ∉ C)
      let H := G.induce {v | v ∉ C ∧ v ∉ S}
      2 ≤ (p.support.toFinset.filter (fun v => v ∉ S ∧ ¬ Even (G.dist r v) ∧
        (S.filter fun s => Even (G.dist s v)).card = 1)).card ∧
      ∀ A B : Fin C.card → {v : α // v ∉ C ∧ v ∉ S}, (∀ i, H.Adj (A i) (B i)) →
        ∃ i j, i ≠ j ∧ H.Reachable (A i) (A j)) :=
  Case18.WrittenOnTheWallII.GraphConjecture189.CriticalPackingCase.longer_path_or_quadratic_length_of_critical_exterior G h bound p hp C three critical hz hw edge out closed

end LongestPathAndExteriorStructure

section UniversalMetricAndConnectivity

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

theorem diameter_le_five (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (a b : V) : G.dist a b ≤ 5 :=
  Geodesic.M023.Wow189Five.diameter_le_five (G := G) h hs a b

theorem high_pair_distance_le_four (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {a b : V} (ha : G.secondSmallestDegree ≤ G.degree a)
    (hb : G.secondSmallestDegree ≤ G.degree b) : G.dist a b ≤ 4 :=
  Case20.Wow189HighDistance.high_pair_distance_le_four G h hs ha hb

theorem components_after_deletion (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (v : V) : Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 2 :=
  Case21.Wow189Separator.components_after_deletion (G := G) h hs v

theorem traceable_of_cut_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (cut : ∃ v, 2 ≤ Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian :=
  Case22.Wow189CutVertex.traceable_of_cut_vertex G h hs cut

theorem distance_le_four_of_second_degree_le_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hc : ∀ v, Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 1)
    (small : G.secondSmallestDegree ≤ 8) (a b : V) : G.dist a b ≤ 4 :=
  Case23.Wow189FarWitness.distance_le_four_of_second_degree_le_eight (G := G) h hs hc small a b

theorem traceable_of_independent_high_exterior (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (p : List V) (nd : p.Nodup) (ch : p.IsChain G.Adj)
    (indep : ∀ x ∉ p, ∀ y ∉ p, ¬ G.Adj x y)
    (high : ∀ x ∉ p, G.secondSmallestDegree ≤ G.degree x) :
    ∃ a b : V, ∃ w : G.Walk a b, w.IsHamiltonian :=
  Case25.Wow189PathContacts.traceable_of_independent_high_exterior (G := G) h hs p nd ch indep high

theorem bare_odd_cycle_spans (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {k : ℕ} (x : ℤ → V)
    (per : ∀ i, x (i + (2 * (k : ℤ) + 1)) = x i)
    (inj : ∀ i j : ℤ, i < j → j < i + (2 * (k : ℤ) + 1) → x i ≠ x j)
    (edge : ∀ i, G.Adj (x i) (x (i + 1)) ∧ ∀ w, G.Adj (x i) w → ¬ G.Adj (x (i + 1)) w)
    (chord : ∀ i, ¬ G.Adj (x i) (x (i + 3))) :
    Function.Surjective x :=
  Case26.Wow189OddCycle.bare_odd_cycle_spans (G := G) h hs x per inj edge chord

theorem regular_boundary_partners (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (order : Fintype.card V = 2 * G.secondSmallestDegree + 2)
    (reg : ∀ v, G.degree v = G.secondSmallestDegree) (v : V) :
    ∃ w, insert w (G.neighborFinset w) = (insert v (G.neighborFinset v))ᶜ :=
  Case27.Wow189Antipodes.regular_boundary_partners G h hs order reg v

end UniversalMetricAndConnectivity

end Wow189Traceability
