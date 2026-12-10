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

@[expose] public section

namespace Wow189Traceability.Geodesic.M014

/-! Endpoint rotations for the distant-edge deletion argument. -/
namespace Wow189DistantEdge
open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- The vertices of the supplied list can be traversed starting at x. -/
def CanStart (L : List V) (x : V) : Prop :=
  ∃ t : List V, (x :: t).Perm L ∧ (x :: t).IsChain G.Adj

theorem reverse_chain {l : List V} (h : l.IsChain G.Adj) :
    l.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

/-- Rotate the prefix ending at x if its original first vertex sees the suffix. -/
theorem rotate_prefix (v x : V) (q r : List V)
    (ch : ((v :: q) ++ x :: r).IsChain G.Adj)
    (link : ∀ y ∈ r.head?, G.Adj v y) :
    CanStart G ((v :: q) ++ x :: r) x := by
  let P := (v :: q) ++ [x]
  have eq : P ++ r = (v :: q) ++ x :: r := by simp [P]
  have both := List.isChain_append.mp (eq.symm ▸ ch)
  have rev := reverse_chain G both.1
  have joined : (P.reverse ++ r).IsChain G.Adj := by
    apply rev.append both.2.1
    intro a ha b hb
    have e : v = a := by simpa only [List.getLast?_reverse, P, List.cons_append, List.head?_cons, Option.mem_some_iff] using ha
    exact e ▸ link b hb
  have perm := ((List.reverse_perm P).append_right r)
  rw [eq] at perm
  exact ⟨(v :: q).reverse ++ r, by simpa [P] using perm, by simpa [P] using joined⟩

/-- If every vertex after v sees either v or w, then the path can start at
a neighbor of w, or it can start at every one of its vertices. -/
theorem endpoint_alternative (v w : V) (l : List V)
    (ch : (v :: l).IsChain G.Adj)
    (cover : ∀ y ∈ l, G.Adj v y ∨ G.Adj w y) :
    (∃ x, G.Adj w x ∧ CanStart G (v :: l) x) ∨
      ∀ x ∈ v :: l, CanStart G (v :: l) x := by
  classical
  by_cases hit : ∃ x, G.Adj w x ∧ CanStart G (v :: l) x
  · exact Or.inl hit
  right
  have rest (r q : List V) (eq : l = q ++ r) :
      ∀ x ∈ r, CanStart G (v :: l) x := by
    induction r generalizing q with
    | nil => simp
    | cons x r ih =>
      have eq' : l = (q ++ [x]) ++ r := by simpa using eq
      have later := ih (q ++ [x]) eq'
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have link : ∀ y ∈ r.head?, G.Adj v y := by
          intro y hy
          have yr := List.mem_of_mem_head? hy
          have yl : y ∈ l := eq' ▸ List.mem_append_right _ yr
          exact (cover y yl).resolve_right (fun wy => hit ⟨y, wy, later y yr⟩)
        rw [eq] at ch ⊢
        exact rotate_prefix G v a q r ch link
      · exact later a ha
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨l, List.Perm.refl _, ch⟩
  · exact rest l [] rfl x hx

end Wow189DistantEdge
