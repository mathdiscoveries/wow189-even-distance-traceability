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
public import Wow189Traceability.Core.M005
public import Wow189Traceability.Core.M006
public import Wow189Traceability.Core.M007
public import Wow189Traceability.Core.M008
public import Wow189Traceability.Core.M009
public import Wow189Traceability.Core.M010
public import Wow189Traceability.Core.M011
public import Wow189Traceability.Core.M012
public import Wow189Traceability.Core.M013
public import Wow189Traceability.Core.M014
public import Wow189Traceability.Core.M015
public import Wow189Traceability.Core.M016
public import Wow189Traceability.Core.M017
public import Wow189Traceability.Core.M018
public import Wow189Traceability.Core.M019
public import Wow189Traceability.Core.M020
public import Wow189Traceability.Core.M021
public import Wow189Traceability.Core.M022
public import Wow189Traceability.Core.M023
public import Wow189Traceability.Core.M024
public import Wow189Traceability.Core.M025
public import Wow189Traceability.Core.M026
public import Wow189Traceability.Core.M027
public import Wow189Traceability.Core.M028
public import Wow189Traceability.Core.M029
public import Wow189Traceability.Core.M030
public import Wow189Traceability.Core.M031
public import Wow189Traceability.Core.M032
public import Wow189Traceability.Core.M033
public import Wow189Traceability.Core.M034
public import Wow189Traceability.Core.M035
public import Wow189Traceability.Core.M036
public import Wow189Traceability.Core.M037
public import Wow189Traceability.Core.M038
public import Wow189Traceability.Core.M039
public import Wow189Traceability.Core.M040
public import Wow189Traceability.Core.M041
public import Wow189Traceability.Core.M042
public import Wow189Traceability.Core.M043

@[expose] public section

namespace Wow189Traceability.Core.M044

/-! Helpers for the large off-path component case
(`no_large_nontree_off_path_component_of_high_attachment`): paths inside the
component and flank exclusion for every component contact. -/

namespace ComponentFlanks

open SimpleGraph Finset

variable {α : Type*} [DecidableEq α]

/-- Two vertices of a set reachable from `z` inside the set are joined by a
path whose support stays in the set. -/
theorem exists_path_in_component (G : SimpleGraph α) (C : Finset α) {z : α}
    (hconn : ∀ x ∈ C, ∃ q : G.Walk z x, ∀ v ∈ q.support, v ∈ C)
    {x y : α} (hx : x ∈ C) (hy : y ∈ C) :
    ∃ q : G.Walk x y, q.IsPath ∧ ∀ v ∈ q.support, v ∈ C := by
  obtain ⟨q₁, h₁⟩ := hconn x hx
  obtain ⟨q₂, h₂⟩ := hconn y hy
  refine ⟨(q₁.reverse.append q₂).bypass, Walk.bypass_isPath _, ?_⟩
  intro v hv
  have hv' := Walk.support_bypass_subset _ hv
  rcases (Walk.mem_support_append_iff _ _).mp hv' with hv'' | hv''
  · exact h₁ v (by simpa [Walk.support_reverse] using hv'')
  · exact h₂ v hv''

/-- Under the component gap hypothesis, no vertex of the component is adjacent to the
path successor of a contact of any component vertex. -/
theorem no_adj_succ_of_component_contact (G : SimpleGraph α) {a b : α}
    (p : G.Walk a b) (C : Finset α) {z : α}
    (hconn : ∀ x ∈ C, ∃ q : G.Walk z x, ∀ v ∈ q.support, v ∈ C)
    (hgap : ∀ (u v : α) (q : G.Walk u v), q.IsPath → (∀ t ∈ q.support, t ∈ C) →
      ∀ {i j : ℕ}, i < j → j ≤ p.length → G.Adj (p.getVert i) u →
        G.Adj v (p.getVert j) → i + q.length + 2 ≤ j)
    {x y : α} (hx : x ∈ C) (hy : y ∈ C) {i : ℕ} (hi : i + 1 ≤ p.length)
    (hxi : G.Adj x (p.getVert i)) : ¬ G.Adj y (p.getVert (i + 1)) := by
  intro hyi
  obtain ⟨q, hq, hqC⟩ := exists_path_in_component G C hconn hx hy
  have := hgap x y q hq hqC (Nat.lt_succ_self i) hi hxi.symm hyi
  omega

/-- Under the component gap hypothesis, no vertex of the component is adjacent to the
path predecessor of a contact of any component vertex. -/
theorem no_adj_pred_of_component_contact (G : SimpleGraph α) {a b : α}
    (p : G.Walk a b) (C : Finset α) {z : α}
    (hconn : ∀ x ∈ C, ∃ q : G.Walk z x, ∀ v ∈ q.support, v ∈ C)
    (hgap : ∀ (u v : α) (q : G.Walk u v), q.IsPath → (∀ t ∈ q.support, t ∈ C) →
      ∀ {i j : ℕ}, i < j → j ≤ p.length → G.Adj (p.getVert i) u →
        G.Adj v (p.getVert j) → i + q.length + 2 ≤ j)
    {x y : α} (hx : x ∈ C) (hy : y ∈ C) {i : ℕ} (hi0 : 1 ≤ i)
    (hi : i ≤ p.length) (hxi : G.Adj x (p.getVert i)) :
    ¬ G.Adj y (p.getVert (i - 1)) := by
  intro hyi
  obtain ⟨q, hq, hqC⟩ := exists_path_in_component G C hconn hy hx
  have := hgap y x q hq hqC (show i - 1 < i by omega) hi hyi.symm hxi
  omega

/-- Contacts of two component vertices are at least two path steps apart
unless they coincide. -/
theorem contact_sep_of_component (G : SimpleGraph α) {a b : α}
    (p : G.Walk a b) (C : Finset α) {z : α}
    (hconn : ∀ x ∈ C, ∃ q : G.Walk z x, ∀ v ∈ q.support, v ∈ C)
    (hgap : ∀ (u v : α) (q : G.Walk u v), q.IsPath → (∀ t ∈ q.support, t ∈ C) →
      ∀ {i j : ℕ}, i < j → j ≤ p.length → G.Adj (p.getVert i) u →
        G.Adj v (p.getVert j) → i + q.length + 2 ≤ j)
    {x y : α} (hx : x ∈ C) (hy : y ∈ C) {i j : ℕ} (hij : i < j)
    (hj : j ≤ p.length) (hxi : G.Adj x (p.getVert i))
    (hyj : G.Adj y (p.getVert j)) : i + 2 ≤ j := by
  obtain ⟨q, hq, hqC⟩ := exists_path_in_component G C hconn hx hy
  have := hgap x y q hq hqC hij hj hxi.symm hyj
  omega

end ComponentFlanks
