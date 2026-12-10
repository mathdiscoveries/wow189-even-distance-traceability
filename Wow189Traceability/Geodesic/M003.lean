/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Geodesic.M001
public import Wow189Traceability.Geodesic.M002

@[expose] public section

namespace Wow189Traceability.Geodesic.M003

/-! Counting even distances along a shortest path. -/
namespace Wow189Geodesic
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

def ev (d : ℕ) : ℕ := if Even d then 1 else 0

private lemma step {a b : ℕ} (h : b ≤ a+1) : b ≤ a + ev a + ev b := by
  simp only [ev, Nat.even_iff]
  split <;> split <;> omega

/-- Every vertex in the closed ball at the start of a six-edge geodesic
has even distance to at least two of its five interior vertices. -/
theorem end_count (h : G.Connected) (x : Fin 7 → V)
    (hd : ∀ i j : Fin 7, i ≤ j → G.dist (x i) (x j) = j.val-i.val)
    (w : V) (hw : G.dist (x 0) w ≤ 1) :
    2 ≤ ev (G.dist (x 1) w) + ev (G.dist (x 2) w) + ev (G.dist (x 3) w) +
        ev (G.dist (x 4) w) + ev (G.dist (x 5) w) := by
  let d (i : Fin 7) := G.dist (x i) w
  change 2 ≤ ev (d 1) + ev (d 2) + ev (d 3) + ev (d 4) + ev (d 5)
  have inc (i j : Fin 7) (hij : i ≤ j) (hne : j.val-i.val = 1) :
      d j ≤ d i + ev (d i) + ev (d j) := by
    apply step
    have hh := h.dist_triangle (u := x j) (v := x i) (w := w)
    rw [dist_comm (u := x j) (v := x i), hd i j hij, hne] at hh
    dsimp [d]
    omega
  have h1 : d 1 ≤ 2 := by
    have ht := h.dist_triangle (u := x 1) (v := x 0) (w := w)
    rw [dist_comm (u := x 1) (v := x 0), hd 0 1 (by decide)] at ht
    change G.dist (x 1) w ≤ 1 + G.dist (x 0) w at ht
    exact ht.trans (by omega)
  have h5 : 4 ≤ d 5 := by
    have ht := h.dist_triangle (u := x 0) (v := w) (w := x 5)
    rw [hd 0 5 (by decide), dist_comm (u := w)] at ht
    change 5 ≤ G.dist (x 0) w + d 5 at ht
    omega
  have lo : 5 ≤ d 5 + ev (d 5) := by simp only [ev,Nat.even_iff]; split <;> omega
  have hi : d 1 ≤ 1 + ev (d 1) := by simp only [ev,Nat.even_iff]; split <;> omega
  have := inc 1 2 (by decide) (by decide)
  have := inc 2 3 (by decide) (by decide)
  have := inc 3 4 (by decide) (by decide)
  have := inc 4 5 (by decide) (by decide)
  omega

end Wow189Geodesic
