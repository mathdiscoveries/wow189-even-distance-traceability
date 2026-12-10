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

@[expose] public section

namespace Wow189Traceability.Geodesic.M004

/-!
# Pointwise consequences of the even-distance bound

Pointwise counting consequences of the WOWII #189
hypothesis each vertex sees at most `σ` other vertices at even distance (in
particular at distance exactly two), and at least `n - 1 - σ` vertices at odd
distance.
-/

namespace EvenDistanceBounds

open SimpleGraph
set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- The global hypothesis gives the pointwise bound `distEven v ≤ 1 + σ`. -/
theorem distEven_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (v : α) : distEven G v ≤ 1 + secondSmallestDegree G :=
  le_trans (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))) hσ

/-- Vertices at nonzero even distance from `v` number at most `distEven v - 1`. -/
theorem even_pos_card (G : SimpleGraph α) (v : α) :
    (Finset.univ.filter fun w => Even (G.dist v w) ∧ w ≠ v).card + 1 = distEven G v := by
  classical
  unfold distEven
  have : (Finset.univ.filter fun w => Even (G.dist v w)) =
      insert v (Finset.univ.filter fun w => Even (G.dist v w) ∧ w ≠ v) := by
    ext w
    by_cases hw : w = v
    · subst hw; simp
    · simp [hw]
  rw [this, Finset.card_insert_of_notMem (by simp)]

/-- At most `σ` vertices lie at distance exactly two from any vertex. -/
theorem sphere_two_card_le (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (v : α) :
    (Finset.univ.filter fun w => G.dist v w = 2).card ≤ secondSmallestDegree G := by
  have h1 := even_pos_card G v
  have h2 := distEven_le G hσ v
  have h3 : (Finset.univ.filter fun w => G.dist v w = 2).card ≤
      (Finset.univ.filter fun w => Even (G.dist v w) ∧ w ≠ v).card := by
    apply Finset.card_le_card
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    refine ⟨⟨1, by omega⟩, ?_⟩
    rintro rfl
    simp at hw
  omega

/-- Every vertex sees at least `n - 1 - σ` vertices at odd distance. -/
theorem odd_card_ge (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (v : α) :
    Fintype.card α ≤
      (Finset.univ.filter fun w => ¬ Even (G.dist v w)).card + 1 + secondSmallestDegree G := by
  have h2 := distEven_le G hσ v
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset α)) (fun w => Even (G.dist v w))
  unfold distEven at h2
  rw [Finset.card_univ] at hsplit
  omega

end EvenDistanceBounds
