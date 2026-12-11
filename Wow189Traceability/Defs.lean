/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

Upstream attribution (Apache-2.0):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.
Notice of modifications (Apache 2.0 §4(b)): Modified by Tyler B. Hughes (2026) to
repackage the three definitions `SimpleGraph.degreeSequence`, `SimpleGraph.secondSmallestDegree`,
and `SimpleGraph.distEven` verbatim from `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Degrees.lean`
and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean` in
`google-deepmind/formal-conjectures` (commit `599cfdfc8758de33186b134b3da34563305b7e9c`)
into `Wow189Traceability.Defs` for this standalone formalization.
-/
module

public import Mathlib

/-!
# Core Definitions for DeLaViña WOWII Conjecture 189 (`Wow189Traceability.Defs`)

Exact graph invariants for Written on the Wall II Conjecture 189:
- `SimpleGraph.degreeSequence`: nondecreasing degree sequence `d₁ ≤ d₂ ≤ … ≤ dₙ`.
- `SimpleGraph.secondSmallestDegree`: DeLaViña's `σ(G)`, the second entry of `degreeSequence G` (`0` if `n ≤ 1`).
- `SimpleGraph.distEven`: `dist_even(v)`, the number of vertices at even graph distance from `v` (including `v` itself at distance `0`).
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

/-- `distEven G v` counts the vertices at even distance from `v` in `G` (distance `0` is even). -/
noncomputable def distEven (G : SimpleGraph α) (v : α) : ℕ :=
  (Finset.univ.filter fun w => Even (G.dist v w)).card

end SimpleGraph
