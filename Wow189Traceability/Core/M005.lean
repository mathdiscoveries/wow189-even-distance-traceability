/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.M001
public import Wow189Traceability.Core.M002
public import Wow189Traceability.Core.M003
public import Wow189Traceability.Core.M004

@[expose] public section

namespace Wow189Traceability.Core.M005

/-! # Edges omitted by longest paths -/

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [Nontrivial α]

/-- An edge missed by a longest path has no edge to either of its first two vertices. -/
theorem first_edge_separated_of_missed_edge
    (G : SimpleGraph α) (hG : G.Connected) {a b z w : α} (p : G.Walk a b)
    (hp : p.IsPath)
    (hmax : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hzw : G.Adj z w) (hz : z ∉ p.support) (hw : w ∉ p.support) :
    ∃ t ∈ p.support, G.Adj a t ∧ ¬ G.Adj a z ∧ ¬ G.Adj a w ∧
      ¬ G.Adj t z ∧ ¬ G.Adj t w := by
  classical
  have hpos := longest_path_length_pos G hG hmax
  cases p with
  | nil => simp at hpos
  | @cons a t b hat q =>
    have hq : q.IsPath := by
      rw [Walk.isPath_def] at hp ⊢
      exact (List.nodup_cons.mp hp).2
    have hzt : z ∉ q.support := fun h => hz (List.mem_cons_of_mem _ h)
    have hwt : w ∉ q.support := fun h => hw (List.mem_cons_of_mem _ h)
    have hext : ∀ {x y : α}, G.Adj x y → x ∉ q.support → y ∉ q.support →
        ¬ G.Adj t x := by
      intro x y hxy hx hy htx
      have hr := Walk.IsPath.cons (h := htx.symm) hq hx
      have hys : y ∉ (Walk.cons htx.symm q).support := by
        simp [Walk.support_cons, hxy.ne.symm, hy]
      have hlong := hmax y b _ (Walk.IsPath.cons (h := hxy.symm) hr hys)
      simp at hlong
    exact ⟨t, List.mem_cons_of_mem _ q.start_mem_support, hat,
      fun h => hz (adj_mem_support_of_longest_left G hp hmax h),
      fun h => hw (adj_mem_support_of_longest_left G hp hmax h),
      hext hzw hzt hwt, hext hzw.symm hwt hzt⟩

end WrittenOnTheWallII.GraphConjecture189
