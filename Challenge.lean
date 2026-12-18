/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

Upstream attribution (Apache-2.0):
Copyright 2025-2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
Notice of modifications (Apache 2.0 §4(b)): Modified by Tyler B. Hughes (2026) to
extract the three definitions `SimpleGraph.degreeSequence`, `SimpleGraph.secondSmallestDegree`,
and `SimpleGraph.distEven` verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean`
and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean` in
`google-deepmind/formal-conjectures` (commit `599cfdfc8758de33186b134b3da34563305b7e9c`)
into a standalone Palomar `Challenge` interface targeting `FormalConjectures/WrittenOnTheWallII/GraphConjecture189.lean`
with 26 newly authored partial theorem statements.
-/
module

public import Mathlib

/-!
# Palomar Challenge: Partial Results on DeLaViña WOWII Conjecture 189 (`Wow189Traceability`)

Statement-first specification for 26 verified partial results toward DeLaViña's
Written on the Wall II Conjecture 189 (tagged research open upstream; a Lean 4
proof posted on 2026-11-28 as open-math-agents PR #34187 is unmerged and
unrefereed):
if `G` is a finite connected simple graph on `n ≥ 2` vertices satisfying
`max_v distEven(v) ≤ 1 + σ(G)`, where `distEven(v)` counts vertices at even
distance from `v` (including `v` at distance `0`) and `σ(G)` is the
second-smallest degree of `G`, then `G` has a Hamiltonian path.

Generated and checked by AI systems.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The degree sequence of a finite simple graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- The second-smallest degree `σ(G)` of `G`'s nondecreasing degree sequence (`0` for `n ≤ 1`). -/
noncomputable def secondSmallestDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

/-- `distEven G v` counts the vertices at even distance from `v` in `G` (distance `0` is even).
An unreachable vertex gets Mathlib's default `ℕ` distance `0` from `SimpleGraph.dist`, so on a
disconnected graph it counts as even; every theorem here assumes `G.Connected`. -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

end SimpleGraph

namespace Wow189Traceability

open SimpleGraph Finset

section TraceabilityClasses

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Theorem 1 (Diameter at most 2): every connected graph with `diam(G) ≤ 2`
satisfying the even-distance bound has a Hamiltonian path. -/
theorem conjecture189_of_diam_le_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hdiam : ∀ u v : α, G.dist u v ≤ 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 2 (Bipartite graphs): every connected bipartite graph satisfying the
even-distance bound has a Hamiltonian path. -/
theorem conjecture189_of_bipartite (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hbip : ∃ c : α → Bool, ∀ u v : α, G.Adj u v → c u ≠ c v) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 3 (Triangle-free graphs): every connected triangle-free graph satisfying
the even-distance bound has a Hamiltonian path. -/
theorem conjecture189_of_triangle_free (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (ht : ∀ x y t, G.Adj x y → G.Adj y t → ¬ G.Adj x t) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 4 (`C_4`-free graphs): every connected graph without a four-cycle
(no two distinct vertices share two common neighbors) satisfying the even-distance
bound has a Hamiltonian path. -/
theorem conjecture189_of_four_cycle_free (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hsq : ∀ x y : α, x ≠ y → (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 5 (`2K_2`-free graphs): every connected graph with no induced pair of
disjoint edges satisfying the even-distance bound has a Hamiltonian path. -/
theorem conjecture189_of_no_induced_two_edges (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hcross : ∀ z s y t : α, G.Adj z s → G.Adj y t →
      G.Adj z y ∨ G.Adj z t ∨ G.Adj s y ∨ G.Adj s t) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 6 (Independence number at most 3): every connected graph with
`α(G) ≤ 3` satisfying the even-distance bound has a Hamiltonian path. -/
theorem conjecture189_of_independence_at_most_three (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (bound : (univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (small : G.indepNum ≤ 3) :
    ∃ a b, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 7 (Order-degree threshold): every connected graph satisfying the
even-distance bound with `n ≤ 2σ + 1 + min(δ, ⌈σ/2⌉)` has a Hamiltonian path. -/
theorem conjecture189_of_order_and_second_degree (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (order : Fintype.card α ≤ 2 * G.secondSmallestDegree + 1 +
      min G.minDegree ((G.secondSmallestDegree + 1) / 2)) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 8 (Edge on no odd cycle): if a connected graph has an edge belonging to
no odd cycle, the even-distance bound implies a Hamiltonian path. -/
theorem conjecture189_of_edge_on_no_odd_cycle (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {u v : α} (edge : G.Adj u v)
    (cycles : ∀ c : G.Walk u u, c.IsCycle → c.getVert 1 = v → Even c.length) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 9 (Edge distance-tie parity bound): if an edge has at most one more
odd-distance tie than even-distance tie, the even-distance bound implies a
Hamiltonian path. -/
theorem conjecture189_of_edge_tie_bound (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {u v : α} (edge : G.Adj u v)
    (ties : (univ.filter fun w => G.dist u w = G.dist v w).card ≤
      2 * (univ.filter fun w => G.dist u w = G.dist v w ∧ Even (G.dist u w)).card + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 10 (Block graphs): every connected graph in which every nonadjacent
pair is separated by a cut vertex and satisfying the even-distance bound has a
Hamiltonian path. -/
theorem conjecture189_of_block_graph (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (sep : ∀ x y : α, x ≠ y → ¬ G.Adj x y →
      ∃ c : α, ∃ hx : x ≠ c, ∃ hy : y ≠ c,
        ¬ (G.induce {v | v ≠ c}).Reachable ⟨x, hx⟩ ⟨y, hy⟩) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 11 (Leaf): every connected graph with a vertex of degree 1 satisfying
the even-distance bound has a Hamiltonian path. -/
theorem conjecture189_of_leaf (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (z : α) (hz : G.degree z = 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 12 (Ore-type degree sum `n - 2`): if every nonadjacent pair satisfies
`deg(x) + deg(y) ≥ n - 2`, the even-distance bound implies a Hamiltonian path. -/
theorem conjecture189_of_degree_sum_ge_card_sub_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hsum : ∀ x y : α, x ≠ y → ¬ G.Adj x y → Fintype.card α ≤ G.degree x + G.degree y + 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 13 (Traceable vertex deletion): if deleting a vertex of degree
`> σ/2` leaves a Hamiltonian path, then the even-distance bound gives a
Hamiltonian path in `G`. -/
theorem conjecture189_of_traceable_deletion (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (z : α) (hdeg : secondSmallestDegree G < 2 * G.degree z)
    (hdel : ∃ (a b : {v : α // v ≠ z}) (q : (G.induce {v : α | v ≠ z}).Walk a b),
      q.IsHamiltonian) :
    ∃ (a b : α) (p : G.Walk a b), p.IsHamiltonian := by
  sorry

/-- Theorem 14 (Path missing at most 2 vertices): if every vertex has degree
`> σ/2` and `G` has a path missing at most two vertices, then `G` is traceable. -/
theorem conjecture189_of_path_missing_at_most_two (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hdeg : ∀ z, secondSmallestDegree G < 2 * G.degree z)
    {c d : α} (q : G.Walk c d) (hq : q.IsPath) (hlen : Fintype.card α ≤ q.length + 3) :
    ∃ (a b : α) (p : G.Walk a b), p.IsHamiltonian := by
  sorry

end TraceabilityClasses

section LongestPathAndExteriorStructure

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Theorem 15 (Longest-path endpoint coverage): after deleting any vertex `c`,
every component contains an endpoint of any prescribed longest path. -/
theorem longest_path_endpoints_cover_vertex_deletion (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (c : α) (x : {v : α // v ≠ c}) :
    (∃ ha : a ≠ c, (G.induce {v | v ≠ c}).Reachable x ⟨a, ha⟩) ∨
    (∃ hb : b ≠ c, (G.induce {v | v ≠ c}).Reachable x ⟨b, hb⟩) := by
  sorry

/-- Theorem 16 (Biclique exterior component): a path whose deletion leaves a
complete bipartite component `K_{m,n}` (`m, n ≥ 2`) can be strictly lengthened. -/
theorem exists_longer_path_of_biclique_exterior_component (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (L R : Finset α) (dis : Disjoint L R) (size : 2 ≤ L.card) (sizeR : 2 ≤ R.card)
    (out : ∀ v ∈ L ∪ R, v ∉ p.support)
    (leftN : ∀ v ∈ L, (G.neighborFinset v).filter (· ∉ p.support) = R)
    (rightN : ∀ v ∈ R, (G.neighborFinset v).filter (· ∉ p.support) = L) :
    ∃ x y : α, ∃ q : G.Walk x y, q.IsPath ∧ p.length < q.length := by
  sorry

/-- Theorem 17 (Small exterior component): a path missing a closed exterior
component containing an edge of size `≤ ⌈σ/2⌉` (or `≤ ⌈σ/2⌉ + 1` and non-complete)
can be strictly lengthened. -/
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
    ∃ u v, ∃ q : G.Walk u v, q.IsPath ∧ p.length < q.length := by
  sorry

/-- Theorem 18 (Critical exterior component quadratic length dichotomy): for a
closed exterior set `C` with `|C| = k ≥ 3` and `2k = σ + 2` containing an edge,
either `p` can be strictly lengthened or `p.length ≥ k² + k - 2` with forced
parity-separated path vertices and connectivity of exterior matchings. -/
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
        ∃ i j, i ≠ j ∧ H.Reachable (A i) (A j)) := by
  sorry

end LongestPathAndExteriorStructure

section UniversalMetricAndConnectivity

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- Theorem 19 (Universal diameter bound): every connected graph satisfying the
even-distance bound has diameter at most 5. -/
theorem diameter_le_five (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (a b : V) : G.dist a b ≤ 5 := by
  sorry

/-- Theorem 20 (High-degree pair distance bound): any two vertices of degree at
least `σ(G)` have distance at most 4. -/
theorem high_pair_distance_le_four (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {a b : V} (ha : G.secondSmallestDegree ≤ G.degree a)
    (hb : G.secondSmallestDegree ≤ G.degree b) : G.dist a b ≤ 4 := by
  sorry

/-- Theorem 21 (Vertex-deletion component bound): deleting any vertex leaves at
most two connected components. -/
theorem components_after_deletion (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (v : V) : Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 2 := by
  sorry

/-- Theorem 22 (Cut vertex): every connected graph with a cut vertex satisfying
the even-distance bound has a Hamiltonian path. -/
theorem traceable_of_cut_vertex (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (cut : ∃ v, 2 ≤ Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

/-- Theorem 23 (Diameter at most 4 for 2-connected graphs with `σ ≤ 8`): every
2-connected graph with `σ(G) ≤ 8` satisfying the even-distance bound has
diameter at most 4. -/
theorem distance_le_four_of_second_degree_le_eight (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (hc : ∀ v, Nat.card (G.induce {w : V | w ≠ v}).ConnectedComponent ≤ 1)
    (small : G.secondSmallestDegree ≤ 8) (a b : V) : G.dist a b ≤ 4 := by
  sorry

/-- Theorem 24 (Independent high-degree exterior): if a simple path contains every
vertex of degree `< σ(G)` (equivalently, every vertex off the path has degree `≥ σ(G)`)
and its complement is an independent set, then `G` has a Hamiltonian path. -/
theorem traceable_of_independent_high_exterior (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (p : List V) (nd : p.Nodup) (ch : p.IsChain G.Adj)
    (indep : ∀ x ∉ p, ∀ y ∉ p, ¬ G.Adj x y)
    (high : ∀ x ∉ p, G.secondSmallestDegree ≤ G.degree x) :
    ∃ a b : V, ∃ w : G.Walk a b, w.IsHamiltonian := by
  sorry

/-- Theorem 26 (Spanning bare odd cycle): a simple odd cycle whose edges lie in no
triangle and which has no 3-step chords visits every vertex of `G`. -/
theorem bare_odd_cycle_spans (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {k : ℕ} (x : ℤ → V)
    (per : ∀ i, x (i + (2 * (k : ℤ) + 1)) = x i)
    (inj : ∀ i j : ℤ, i < j → j < i + (2 * (k : ℤ) + 1) → x i ≠ x j)
    (edge : ∀ i, G.Adj (x i) (x (i + 1)) ∧ ∀ w, G.Adj (x i) w → ¬ G.Adj (x (i + 1)) w)
    (chord : ∀ i, ¬ G.Adj (x i) (x (i + 3))) :
    Function.Surjective x := by
  sorry

/-- Theorem 27 (Regular boundary antipodes): in any `σ`-regular connected graph of
order `2σ + 2` satisfying the even-distance bound, every vertex has a partner
whose closed neighborhood is the exact complement of its own closed neighborhood. -/
theorem regular_boundary_partners (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (order : Fintype.card V = 2 * G.secondSmallestDegree + 2)
    (reg : ∀ v, G.degree v = G.secondSmallestDegree) (v : V) :
    ∃ w, insert w (G.neighborFinset w) = (insert v (G.neighborFinset v))ᶜ := by
  sorry

end UniversalMetricAndConnectivity

end Wow189Traceability
