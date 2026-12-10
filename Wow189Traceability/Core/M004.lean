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

@[expose] public section

namespace Wow189Traceability.Core.M004

/-!
# Path Rotation Machinery and Pendant-Vertex Extremal Exclusion

Provides reusable path-rotation lemmas (`path_rotate_right`, `path_rotate_left`) and proves
the tight pendant-vertex exclusion theorem (`not_unique_pendant_outside_longest_path`) using
only standard Lean axioms and zero `sorry` placeholders.
-/

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M002.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189

section PathRotation

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- On any path `p`, `p.getVert` is injective on `0..p.length`. -/
lemma path_getVert_inj (G : SimpleGraph α) {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    {j k : ℕ} (hj : j ≤ p.length) (hk : k ≤ p.length) (hjk : p.getVert j = p.getVert k) :
    j = k := by
  have h1 : p.support.get ⟨j, by rw [Walk.length_support]; omega⟩ =
            p.support.get ⟨k, by rw [Walk.length_support]; omega⟩ := by
    simp only [List.get_eq_getElem]
    rw [← Walk.getVert_eq_support_getElem p hj, ← Walk.getVert_eq_support_getElem p hk]
    exact hjk
  exact congrArg Fin.val ((List.nodup_iff_injective_get.mp hp.support_nodup) h1)

omit [Fintype α] in
/-- **Right-Rotation of a Path:** If `p : G.Walk a b` is a path and `G.Adj b (p.getVert j)` for
some `j < p.length`, then reversing the suffix from `p.getVert (j + 1)` to `b` yields a path
`r : G.Walk a (p.getVert (j + 1))` of the exact same length and support. -/
lemma path_rotate_right (G : SimpleGraph α) {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    {j : ℕ} (hj : j < p.length) (hb : G.Adj b (p.getVert j)) :
    ∃ r : G.Walk a (p.getVert (j + 1)),
      r.IsPath ∧ r.length = p.length ∧ ∀ x : α, x ∈ r.support ↔ x ∈ p.support := by
  let vj := p.getVert j
  let vj1 := p.getVert (j + 1)
  have hvj : vj ∈ p.support := Walk.getVert_mem_support p j
  have hvj1 : vj1 ∈ p.support := Walk.getVert_mem_support p (j + 1)
  let p₁ : G.Walk a vj := p.takeUntil vj hvj
  let p₂ : G.Walk vj1 b := p.dropUntil vj1 hvj1
  let p_pre : G.Walk a vj1 := p.takeUntil vj1 hvj1
  have hp₁_len : p₁.length = j := by
    have hspec : p.getVert p₁.length = vj := by
      have h1 := congrArg (fun w => w.getVert p₁.length) (Walk.take_spec p hvj)
      rw [Walk.getVert_append] at h1
      change (if p₁.length < p₁.length then _ else (p.dropUntil vj hvj).getVert (p₁.length - p₁.length)) =
        p.getVert p₁.length at h1
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero] at h1
      exact h1.symm
    have hle : p₁.length ≤ p.length := by
      have h1 := congrArg Walk.length (Walk.take_spec p hvj)
      rw [Walk.length_append] at h1
      change p₁.length + (p.dropUntil vj hvj).length = p.length at h1
      omega
    exact path_getVert_inj G hp hle (le_of_lt hj) hspec
  have hpre_len : p_pre.length = j + 1 := by
    have hspec : p.getVert p_pre.length = vj1 := by
      have h1 := congrArg (fun w => w.getVert p_pre.length) (Walk.take_spec p hvj1)
      rw [Walk.getVert_append] at h1
      change (if p_pre.length < p_pre.length then _ else p₂.getVert (p_pre.length - p_pre.length)) =
        p.getVert p_pre.length at h1
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero] at h1
      exact h1.symm
    have hle : p_pre.length ≤ p.length := by
      have h1 := congrArg Walk.length (Walk.take_spec p hvj1)
      rw [Walk.length_append] at h1
      change p_pre.length + p₂.length = p.length at h1
      omega
    exact path_getVert_inj G hp hle hj hspec
  have hp₂_len : p₂.length = p.length - (j + 1) := by
    have htot := congrArg Walk.length (Walk.take_spec p hvj1)
    rw [Walk.length_append] at htot
    change p_pre.length + p₂.length = p.length at htot
    omega
  have hmem_p₁ : ∀ x, x ∈ p₁.support ↔ ∃ t ≤ j, p.getVert t = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases htlt : t < p₁.length
      · have h1 := congrArg (fun w => w.getVert t) (Walk.take_spec p hvj)
        rw [Walk.getVert_append] at h1
        change (if t < p₁.length then p₁.getVert t else _) = p.getVert t at h1
        simp only [htlt, ↓reduceIte] at h1
        exact ⟨t, by omega, h1.symm⟩
      · have hteq : t = p₁.length := by omega
        subst hteq
        rw [Walk.getVert_length]
        exact ⟨j, le_rfl, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases htlt : t < p₁.length
      · have h1 := congrArg (fun w => w.getVert t) (Walk.take_spec p hvj)
        rw [Walk.getVert_append] at h1
        change (if t < p₁.length then p₁.getVert t else _) = p.getVert t at h1
        simp only [htlt, ↓reduceIte] at h1
        rw [← h1]
        exact Walk.getVert_mem_support p₁ t
      · have hteq : t = j := by omega
        subst hteq
        exact Walk.end_mem_support p₁
  have hmem_p₂ : ∀ x, x ∈ p₂.support ↔ ∃ t, j + 1 ≤ t ∧ t ≤ p.length ∧ p.getVert t = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      have h1 := congrArg (fun w => w.getVert (p_pre.length + k)) (Walk.take_spec p hvj1)
      rw [Walk.getVert_append] at h1
      change (if p_pre.length + k < p_pre.length then _ else p₂.getVert (p_pre.length + k - p_pre.length)) =
        p.getVert (p_pre.length + k) at h1
      have hnot : ¬ (p_pre.length + k < p_pre.length) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at h1
      exact ⟨j + 1 + k, by omega, by omega, by rw [hpre_len] at h1; exact h1.symm⟩
    · rintro ⟨t, ht1, ht2, rfl⟩
      have h1 := congrArg (fun w => w.getVert t) (Walk.take_spec p hvj1)
      rw [Walk.getVert_append] at h1
      change (if t < p_pre.length then _ else p₂.getVert (t - p_pre.length)) = p.getVert t at h1
      have hnot : ¬ (t < p_pre.length) := by omega
      simp only [hnot, ↓reduceIte] at h1
      rw [← h1]
      exact Walk.getVert_mem_support p₂ (t - p_pre.length)
  have hdisj : ∀ x, x ∈ p₁.support → x ∉ p₂.support := by
    intro x hx1 hx2
    obtain ⟨t₁, ht₁, rfl⟩ := (hmem_p₁ x).mp hx1
    obtain ⟨t₂, ht₂_lo, ht₂_hi, heq⟩ := (hmem_p₂ _).mp hx2
    have := path_getVert_inj G hp (by omega) ht₂_hi heq.symm
    omega
  let r : G.Walk a vj1 := p₁.append (Walk.cons hb.symm p₂.reverse)
  have hr_supp : r.support = p₁.support ++ p₂.reverse.support := by
    simp [r, Walk.support_append, Walk.support_cons]
  have hr_path : r.IsPath := by
    rw [Walk.isPath_def, hr_supp, List.nodup_append]
    refine ⟨(hp.takeUntil hvj).support_nodup, (hp.dropUntil hvj1).reverse.support_nodup, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    rw [Walk.support_reverse, List.mem_reverse] at hy2
    exact hdisj x hx1 hy2
  have hr_len : r.length = p.length := by
    simp only [r, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp₁_len, hp₂_len]
    omega
  refine ⟨r, hr_path, hr_len, fun x => ?_⟩
  simp only [hr_supp, List.mem_append, Walk.support_reverse, List.mem_reverse]
  constructor
  · rintro (hx1 | hx2)
    · obtain ⟨t, _, rfl⟩ := (hmem_p₁ x).mp hx1
      exact Walk.getVert_mem_support p t
    · obtain ⟨t, _, _, rfl⟩ := (hmem_p₂ x).mp hx2
      exact Walk.getVert_mem_support p t
  · intro hx
    obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases htj : t ≤ j
    · left; exact (hmem_p₁ _).mpr ⟨t, htj, rfl⟩
    · right; exact (hmem_p₂ _).mpr ⟨t, by omega, ht, rfl⟩

omit [Fintype α] in
/-- **Left-Rotation of a Path:** If `p : G.Walk a b` is a path and `G.Adj a (p.getVert (j + 1))`
for some `j < p.length`, then reversing the prefix up to `p.getVert j` yields a path
`l : G.Walk (p.getVert j) b` of the exact same length and support. -/
lemma path_rotate_left (G : SimpleGraph α) {a b : α} {p : G.Walk a b} (hp : p.IsPath)
    {j : ℕ} (hj : j < p.length) (ha : G.Adj a (p.getVert (j + 1))) :
    ∃ l : G.Walk (p.getVert j) b,
      l.IsPath ∧ l.length = p.length ∧ ∀ x : α, x ∈ l.support ↔ x ∈ p.support := by
  let vj := p.getVert j
  let vj1 := p.getVert (j + 1)
  have hvj : vj ∈ p.support := Walk.getVert_mem_support p j
  have hvj1 : vj1 ∈ p.support := Walk.getVert_mem_support p (j + 1)
  let p₁ : G.Walk a vj := p.takeUntil vj hvj
  let p₂ : G.Walk vj1 b := p.dropUntil vj1 hvj1
  let p_pre : G.Walk a vj1 := p.takeUntil vj1 hvj1
  have hp₁_len : p₁.length = j := by
    have hspec : p.getVert p₁.length = vj := by
      have h1 := congrArg (fun w => w.getVert p₁.length) (Walk.take_spec p hvj)
      rw [Walk.getVert_append] at h1
      change (if p₁.length < p₁.length then _ else (p.dropUntil vj hvj).getVert (p₁.length - p₁.length)) =
        p.getVert p₁.length at h1
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero] at h1
      exact h1.symm
    have hle : p₁.length ≤ p.length := by
      have h1 := congrArg Walk.length (Walk.take_spec p hvj)
      rw [Walk.length_append] at h1
      change p₁.length + (p.dropUntil vj hvj).length = p.length at h1
      omega
    exact path_getVert_inj G hp hle (le_of_lt hj) hspec
  have hpre_len : p_pre.length = j + 1 := by
    have hspec : p.getVert p_pre.length = vj1 := by
      have h1 := congrArg (fun w => w.getVert p_pre.length) (Walk.take_spec p hvj1)
      rw [Walk.getVert_append] at h1
      change (if p_pre.length < p_pre.length then _ else p₂.getVert (p_pre.length - p_pre.length)) =
        p.getVert p_pre.length at h1
      simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, Walk.getVert_zero] at h1
      exact h1.symm
    have hle : p_pre.length ≤ p.length := by
      have h1 := congrArg Walk.length (Walk.take_spec p hvj1)
      rw [Walk.length_append] at h1
      change p_pre.length + p₂.length = p.length at h1
      omega
    exact path_getVert_inj G hp hle hj hspec
  have hp₂_len : p₂.length = p.length - (j + 1) := by
    have htot := congrArg Walk.length (Walk.take_spec p hvj1)
    rw [Walk.length_append] at htot
    change p_pre.length + p₂.length = p.length at htot
    omega
  have hmem_p₁ : ∀ x, x ∈ p₁.support ↔ ∃ t ≤ j, p.getVert t = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      by_cases htlt : t < p₁.length
      · have h1 := congrArg (fun w => w.getVert t) (Walk.take_spec p hvj)
        rw [Walk.getVert_append] at h1
        change (if t < p₁.length then p₁.getVert t else _) = p.getVert t at h1
        simp only [htlt, ↓reduceIte] at h1
        exact ⟨t, by omega, h1.symm⟩
      · have hteq : t = p₁.length := by omega
        subst hteq
        rw [Walk.getVert_length]
        exact ⟨j, le_rfl, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      by_cases htlt : t < p₁.length
      · have h1 := congrArg (fun w => w.getVert t) (Walk.take_spec p hvj)
        rw [Walk.getVert_append] at h1
        change (if t < p₁.length then p₁.getVert t else _) = p.getVert t at h1
        simp only [htlt, ↓reduceIte] at h1
        rw [← h1]
        exact Walk.getVert_mem_support p₁ t
      · have hteq : t = j := by omega
        subst hteq
        exact Walk.end_mem_support p₁
  have hmem_p₂ : ∀ x, x ∈ p₂.support ↔ ∃ t, j + 1 ≤ t ∧ t ≤ p.length ∧ p.getVert t = x := by
    intro x
    constructor
    · intro hx
      obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hx
      have h1 := congrArg (fun w => w.getVert (p_pre.length + k)) (Walk.take_spec p hvj1)
      rw [Walk.getVert_append] at h1
      change (if p_pre.length + k < p_pre.length then _ else p₂.getVert (p_pre.length + k - p_pre.length)) =
        p.getVert (p_pre.length + k) at h1
      have hnot : ¬ (p_pre.length + k < p_pre.length) := by omega
      simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left] at h1
      exact ⟨j + 1 + k, by omega, by omega, by rw [hpre_len] at h1; exact h1.symm⟩
    · rintro ⟨t, ht1, ht2, rfl⟩
      have h1 := congrArg (fun w => w.getVert t) (Walk.take_spec p hvj1)
      rw [Walk.getVert_append] at h1
      change (if t < p_pre.length then _ else p₂.getVert (t - p_pre.length)) = p.getVert t at h1
      have hnot : ¬ (t < p_pre.length) := by omega
      simp only [hnot, ↓reduceIte] at h1
      rw [← h1]
      exact Walk.getVert_mem_support p₂ (t - p_pre.length)
  have hdisj : ∀ x, x ∈ p₁.support → x ∉ p₂.support := by
    intro x hx1 hx2
    obtain ⟨t₁, ht₁, rfl⟩ := (hmem_p₁ x).mp hx1
    obtain ⟨t₂, ht₂_lo, ht₂_hi, heq⟩ := (hmem_p₂ _).mp hx2
    have := path_getVert_inj G hp (by omega) ht₂_hi heq.symm
    omega
  let l : G.Walk vj b := p₁.reverse.append (Walk.cons ha p₂)
  have hl_supp : l.support = p₁.reverse.support ++ p₂.support := by
    simp [l, Walk.support_append, Walk.support_cons]
  have hl_path : l.IsPath := by
    rw [Walk.isPath_def, hl_supp, List.nodup_append]
    refine ⟨(hp.takeUntil hvj).reverse.support_nodup, (hp.dropUntil hvj1).support_nodup, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    rw [Walk.support_reverse, List.mem_reverse] at hx1
    exact hdisj x hx1 hy2
  have hl_len : l.length = p.length := by
    simp only [l, Walk.length_append, Walk.length_cons, Walk.length_reverse, hp₁_len, hp₂_len]
    omega
  refine ⟨l, hl_path, hl_len, fun x => ?_⟩
  simp only [hl_supp, List.mem_append, Walk.support_reverse, List.mem_reverse]
  constructor
  · rintro (hx1 | hx2)
    · obtain ⟨t, _, rfl⟩ := (hmem_p₁ x).mp hx1
      exact Walk.getVert_mem_support p t
    · obtain ⟨t, _, _, rfl⟩ := (hmem_p₂ x).mp hx2
      exact Walk.getVert_mem_support p t
  · intro hx
    obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases htj : t ≤ j
    · left; exact (hmem_p₁ _).mpr ⟨t, htj, rfl⟩
    · right; exact (hmem_p₂ _).mpr ⟨t, by omega, ht, rfl⟩

end PathRotation

section PendantExclusion

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- **Pendant-Vertex Tight Extremal Exclusion:**
Rules out the tight extremal pendant case where `u₀` has unique neighbor `s`, `G - {u₀, s}` is
connected on `2σ` vertices, `p` covers `α \ {u₀}`, `G.degree a = G.degree b = σ`, and
`Fintype.card α = 2 * σ + 2`. -/
lemma not_unique_pendant_outside_longest_path
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    (u₀ s : α) (hsu : G.Adj s u₀) (huniq : ∀ z : α, G.Adj u₀ z → z = s)
    (hconn_cut : ∀ (x y : α) (hx : x ≠ s) (hy : y ≠ s), x ≠ u₀ → y ≠ u₀ →
      (G.induce {v : α | v ≠ s}).Reachable ⟨x, hx⟩ ⟨y, hy⟩)
    (hu₀_min : ∀ v : α, v ≠ u₀ → secondSmallestDegree G ≤ G.degree v)
    (hcard_eq : Fintype.card α = 2 * secondSmallestDegree G + 2)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hmax : ∀ (x y : α) (q : G.Walk x y), q.IsPath → q.length ≤ p.length)
    (honly : ∀ v : α, v ≠ u₀ → v ∈ p.support)
    (hu₀_out : u₀ ∉ p.support)
    (ha_deg : G.degree a = secondSmallestDegree G)
    (hb_deg : G.degree b = secondSmallestDegree G) : False := by
  classical
  let σ := secondSmallestDegree G
  have hu₀s : u₀ ≠ s := (G.ne_of_adj hsu).symm
  -- Step 1: `O₂` (vertices of `α \ {u₀, s}` at odd distance from `s`) has card exactly `σ`.
  let C : Finset α := (Finset.univ.erase s).erase u₀
  let E₂ : Finset α := C.filter fun w => Even (G.dist s w)
  let O₂ : Finset α := C.filter fun w => ¬ Even (G.dist s w)
  have hnot_reach : ∀ {w : α} (hws : w ≠ s), w ≠ u₀ →
      ¬ (G.induce {v : α | v ≠ s}).Reachable ⟨u₀, hu₀s⟩ ⟨w, hws⟩ := by
    intro w hws hwu hr
    obtain ⟨q⟩ := hr
    cases q with
    | nil => exact hwu rfl
    | @cons _ v _ hadj _ => exact v.2 (huniq v.1 hadj)
  have hEO : E₂.card + O₂.card = C.card :=
    Finset.card_filter_add_card_filter_not (s := C) (p := fun w => Even (G.dist s w))
  have hC_card : C.card = 2 * σ := by
    have hu₀_in : u₀ ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hu₀s, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hu₀_in, Finset.card_erase_of_mem (Finset.mem_univ s),
      Finset.card_univ]
    omega
  have hE₂_le : E₂.card ≤ σ := by
    have hds := hσ s
    unfold distEven at hds
    have hsub : insert s E₂ ⊆ Finset.univ.filter fun w => Even (G.dist s w) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwE
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by simp [SimpleGraph.dist_self]⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwE).2⟩
    have hs_not : s ∉ E₂ := fun hsE =>
      (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hsE).1)).1 rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hs_not] at hle
    omega
  have hO₂_le : O₂.card ≤ σ := by
    have hdu := hσ u₀
    unfold distEven at hdu
    have hsub : insert u₀ O₂ ⊆ Finset.univ.filter fun w => Even (G.dist u₀ w) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hwO
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, by simp [SimpleGraph.dist_self]⟩⟩
      · have hwC := (Finset.mem_filter.mp hwO).1
        have hw_odd := (Finset.mem_filter.mp hwO).2
        have hwu : w ≠ u₀ := (Finset.mem_erase.mp hwC).1
        have hws : w ≠ s := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hwC)).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [dist_eq_one_add_dist_across_cut G h s hu₀s hws hsu (hnot_reach hws hwu)]
        rw [Nat.not_even_iff_odd] at hw_odd
        obtain ⟨k, hk⟩ := hw_odd
        exact ⟨k + 1, by omega⟩
    have hu_not : u₀ ∉ O₂ := fun huO =>
      (Finset.mem_erase.mp (Finset.mem_filter.mp huO).1).1 rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not] at hle
    omega
  have hO₂_card : O₂.card = σ := by omega
  -- Step 2: `p.length = 2 * σ`
  have hplen : p.length = 2 * σ := by
    have hsupp_eq : p.support.toFinset = Finset.univ.erase u₀ := by
      ext v
      simp only [List.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun hv hvu => hu₀_out (hvu ▸ hv), fun hvu => honly v hvu⟩
    have hlen1 : p.support.length = p.length + 1 := p.length_support
    have hlen2 : p.support.toFinset.card = p.support.length :=
      List.toFinset_card_of_nodup hp.support_nodup
    have hlen3 : (Finset.univ.erase u₀).card = Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ]
    rw [hsupp_eq] at hlen2
    omega
  -- Step 3: For ANY longest path `q : G.Walk x y` covering `α \ {u₀}`, BOTH endpoints are adjacent to `s`!
  have hend_adj_s : ∀ {x y : α} (q : G.Walk x y),
      q.IsPath → q.length = p.length → (∀ v, v ∈ q.support ↔ v ∈ p.support) →
      G.Adj x s ∧ G.Adj y s := by
    intro x y q hq hqlen hqsupp
    have hqmax : ∀ (u v : α) (w : G.Walk u v), w.IsPath → w.length ≤ q.length := fun u v w hw => by
      rw [hqlen]; exact hmax u v w hw
    have hu₀_q : u₀ ∉ q.support := fun hm => hu₀_out ((hqsupp u₀).mp hm)
    have hx_ne_s : x ≠ s := by
      intro hxs; subst hxs
      have hext : (Walk.cons hsu.symm q).IsPath := Walk.IsPath.cons hq hu₀_q
      have hle := hqmax u₀ y (Walk.cons hsu.symm q) hext
      simp at hle
    have hy_ne_s : y ≠ s := by
      intro hys; subst hys
      have hext : (q.concat hsu).IsPath := hq.concat hu₀_q hsu
      have hle := hqmax x u₀ (q.concat hsu) hext
      simp at hle
    have hx_ne_u₀ : x ≠ u₀ := fun hxu => hu₀_q (hxu ▸ Walk.start_mem_support q)
    have hy_ne_u₀ : y ≠ u₀ := fun hyu => hu₀_q (hyu ▸ Walk.end_mem_support q)
    have hnot_ham : ¬ q.IsHamiltonian := by
      intro hham
      have hc := hham u₀
      have h0 : q.support.count u₀ = 0 := List.count_eq_zero.mpr hu₀_q
      omega
    have ⟨hsum_xy, _⟩ := longest_path_degree_sum_le G h hq hqmax hnot_ham
    have hdeg_x_ge : σ ≤ G.degree x := hu₀_min x hx_ne_u₀
    have hdeg_y_ge : σ ≤ G.degree y := hu₀_min y hy_ne_u₀
    have hdeg_x_eq : G.degree x = σ := by omega
    have hdeg_y_eq : G.degree y = σ := by omega
    -- `s` is an interior vertex of `q`: `s = q.getVert m` with `1 ≤ m < q.length`
    have hs_in_q : s ∈ q.support := (hqsupp s).mpr (honly s hu₀s.symm)
    obtain ⟨m, hqm, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hs_in_q
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      rw [Walk.getVert_zero] at hqm
      exact hx_ne_s hqm
    have hm_lt : m < q.length := by
      by_contra hge
      have hmeq : m = q.length := by omega
      subst hmeq
      rw [Walk.getVert_length] at hqm
      exact hy_ne_s hqm
    have hqlen2 : 2 ≤ q.length := by omega
    -- Index subsets `Sx, Sy : Finset (Fin q.length)`
    let Sx : Finset (Fin q.length) := Finset.univ.filter fun i => G.Adj x (q.getVert (i.val + 1))
    let Sy : Finset (Fin q.length) := Finset.univ.filter fun i => G.Adj y (q.getVert i.val)
    have hdisj : Disjoint Sx Sy := by
      rw [Finset.disjoint_left]
      intro i hix hiy
      have hxa : G.Adj x (q.getVert (i.val + 1)) := (Finset.mem_filter.mp hix).2
      have hyb : G.Adj y (q.getVert i.val) := (Finset.mem_filter.mp hiy).2
      obtain ⟨c, hc, hclen, hcsupp⟩ := split_path_cross_cycle G hq i.isLt hqlen2 hxa hyb
      exact no_cycle_spanning_longest_path G h hqmax hu₀_q c hc hclen hcsupp
    have hcard_x : σ ≤ Sx.card := by
      rw [← hdeg_x_eq, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_surjOn (fun i : Fin q.length => q.getVert (i.val + 1)) ?_
      intro w hw
      have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hw
      have hwm : w ∈ q.support := adj_mem_support_of_longest_left G hq hqmax hxw
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwm
      have hj0 : j ≠ 0 := by intro h0; subst h0; simp at hxw
      refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Sx, Finset.mem_filter, Finset.mem_univ, true_and]
        have : j - 1 + 1 = j := by omega
        rwa [this]
      · have : j - 1 + 1 = j := by omega
        simp [this]
    have hcard_y : σ ≤ Sy.card := by
      rw [← hdeg_y_eq, ← G.card_neighborFinset_eq_degree]
      refine Finset.card_le_card_of_surjOn (fun i : Fin q.length => q.getVert i.val) ?_
      intro w hw
      have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp hw
      have hwm : w ∈ q.support := adj_mem_support_of_longest_right G hq hqmax hyw
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwm
      have hjl : j ≠ q.length := by intro hl; subst hl; simp [Walk.getVert_length] at hyw
      refine ⟨⟨j, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Sy, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hyw
    have hunion_univ : Sx ∪ Sy = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin]
      have hle_tot := Finset.card_le_univ (Sx ∪ Sy)
      rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle_tot
      omega
    -- `⟨m, hm_lt⟩ ∉ Sx` (otherwise left-rotation yields a longest path starting at `s`, extendable by `u₀`)
    have hm_not_Sx : ⟨m, hm_lt⟩ ∉ Sx := by
      intro hmem
      have hadj_x : G.Adj x (q.getVert (m + 1)) := (Finset.mem_filter.mp hmem).2
      obtain ⟨l, hl_path, hl_len, hl_supp⟩ := path_rotate_left G hq hm_lt hadj_x
      have hu₀_l : u₀ ∉ l.support := fun hu => hu₀_q ((hl_supp u₀).mp hu)
      have hsu_l : G.Adj u₀ (q.getVert m) := hqm.symm ▸ hsu.symm
      have hext : (Walk.cons hsu_l l).IsPath := Walk.IsPath.cons hl_path hu₀_l
      have hle := hqmax u₀ y (Walk.cons hsu_l l) hext
      simp [hl_len] at hle
    -- `⟨m - 1, _⟩ ∉ Sy` (otherwise right-rotation yields a longest path ending at `s`, extendable by `u₀`)
    have hm1_lt : m - 1 < q.length := by omega
    have hm1_not_Sy : ⟨m - 1, hm1_lt⟩ ∉ Sy := by
      intro hmem
      have hadj_y : G.Adj y (q.getVert (m - 1)) := (Finset.mem_filter.mp hmem).2
      obtain ⟨r, hr_path, hr_len, hr_supp⟩ := path_rotate_right G hq hm1_lt hadj_y
      have hu₀_r : u₀ ∉ r.support := fun hu => hu₀_q ((hr_supp u₀).mp hu)
      have hmeq : m - 1 + 1 = m := by omega
      have hsu_r : G.Adj (q.getVert (m - 1 + 1)) u₀ := by rw [hmeq, hqm]; exact hsu
      have hext : (r.concat hsu_r).IsPath := hr_path.concat hu₀_r hsu_r
      have hle := hqmax x u₀ (r.concat hsu_r) hext
      simp [hr_len] at hle
    -- Since `Sx ∪ Sy = univ`, we get `⟨m, _⟩ ∈ Sy` (so `y ~ s`) and `⟨m - 1, _⟩ ∈ Sx` (so `x ~ s`)!
    have hm_in_Sy : ⟨m, hm_lt⟩ ∈ Sy := by
      have : (⟨m, hm_lt⟩ : Fin q.length) ∈ Sx ∪ Sy := by rw [hunion_univ]; exact Finset.mem_univ _
      exact (Finset.mem_union.mp this).resolve_left hm_not_Sx
    have hm1_in_Sx : ⟨m - 1, hm1_lt⟩ ∈ Sx := by
      have : (⟨m - 1, hm1_lt⟩ : Fin q.length) ∈ Sx ∪ Sy := by rw [hunion_univ]; exact Finset.mem_univ _
      exact (Finset.mem_union.mp this).resolve_right hm1_not_Sy
    have hxs : G.Adj x s := by
      have h1 : G.Adj x (q.getVert (m - 1 + 1)) := (Finset.mem_filter.mp hm1_in_Sx).2
      have hmeq : m - 1 + 1 = m := by omega
      rwa [hmeq, hqm] at h1
    have hys : G.Adj y s := by
      have h1 : G.Adj y (q.getVert m) := (Finset.mem_filter.mp hm_in_Sy).2
      rwa [hqm] at h1
    exact ⟨hxs, hys⟩
  -- Step 4: Collect `a` plus all `p.getVert (j + 1)` for `j ∈ Sb` inside `O₂` -> `σ + 1 ≤ O₂.card = σ`!
  have hmem_O₂_of_adj : ∀ v : α, v ≠ u₀ → G.Adj v s → v ∈ O₂ := by
    intro v hvu hvs
    have hvs_ne : v ≠ s := G.ne_of_adj hvs
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hvu, Finset.mem_erase.mpr ⟨hvs_ne, Finset.mem_univ _⟩⟩, ?_⟩
    rw [G.dist_eq_one_iff_adj.mpr hvs.symm]
    exact Nat.not_even_one
  have ha_adj_s : G.Adj a s := (hend_adj_s p hp rfl (fun _ => Iff.rfl)).1
  have ha_ne_u₀ : a ≠ u₀ := fun hau => hu₀_out (hau ▸ Walk.start_mem_support p)
  have ha_in_O₂ : a ∈ O₂ := hmem_O₂_of_adj a ha_ne_u₀ ha_adj_s
  let Sb : Finset (Fin p.length) := Finset.univ.filter fun i => G.Adj b (p.getVert i.val)
  have hSb_ge : σ ≤ Sb.card := by
    change secondSmallestDegree G ≤ Sb.card
    rw [← hb_deg, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_surjOn (fun i : Fin p.length => p.getVert i.val) ?_
    intro w hw
    have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp hw
    have hwm : w ∈ p.support := adj_mem_support_of_longest_right G hp hmax hbw
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hwm
    have hjl : j ≠ p.length := by intro hl; subst hl; simp [Walk.getVert_length] at hbw
    refine ⟨⟨j, by omega⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Sb, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbw
  let Ub : Finset α := Sb.image (fun i : Fin p.length => p.getVert (i.val + 1))
  have hUb_card : Ub.card = Sb.card := by
    apply Finset.card_image_of_injOn
    intro i₁ _ i₂ _ heq
    have h1 := path_getVert_inj G hp (Nat.succ_le_of_lt i₁.isLt) (Nat.succ_le_of_lt i₂.isLt) heq
    exact Fin.ext (by omega)
  have ha_not_Ub : a ∉ Ub := by
    intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have h0 : p.getVert (i.val + 1) = p.getVert 0 := by rwa [Walk.getVert_zero]
    have := path_getVert_inj G hp (Nat.succ_le_of_lt i.isLt) (Nat.zero_le _) h0
    omega
  have hT_sub : insert a Ub ⊆ O₂ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hwUb
    · exact ha_in_O₂
    · obtain ⟨i, hiSb, rfl⟩ := Finset.mem_image.mp hwUb
      have hbi : G.Adj b (p.getVert i.val) := (Finset.mem_filter.mp hiSb).2
      obtain ⟨r, hr_path, hr_len, hr_supp⟩ := path_rotate_right G hp i.isLt hbi
      have hadj_s : G.Adj (p.getVert (i.val + 1)) s := (hend_adj_s r hr_path hr_len hr_supp).2
      have hne_u₀ : p.getVert (i.val + 1) ≠ u₀ := fun heq =>
        hu₀_out (heq ▸ Walk.getVert_mem_support p (i.val + 1))
      exact hmem_O₂_of_adj _ hne_u₀ hadj_s
  have hle := Finset.card_le_card hT_sub
  rw [Finset.card_insert_of_notMem ha_not_Ub, hUb_card] at hle
  omega

end PendantExclusion

end WrittenOnTheWallII.GraphConjecture189
