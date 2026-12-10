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

@[expose] public section

namespace Wow189Traceability.Core.M007

/-! Longest paths through a prescribed omitted vertex. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- Swapping the vertex at position i for an unused vertex is possible
whenever the replacement joins both incident path edges. -/
theorem exchange_path_vertex (G : SimpleGraph α) {a b z : α} (p : G.Walk a b)
    (hp : p.IsPath) (hz : z ∉ p.support) {i : ℕ} (hi : i ≤ p.length)
    (hl : 0 < i → G.Adj (p.getVert (i-1)) z)
    (hr : i < p.length → G.Adj z (p.getVert (i+1))) :
    ∃ (c d : α) (q : G.Walk c d), q.IsPath ∧ q.length = p.length ∧ z ∈ q.support := by
  let l := p.support.set i z
  have hlen : l.length = p.length + 1 := by simp [l, p.length_support]
  have hne : l ≠ [] := by intro e; simp [e] at hlen
  have hchain : l.IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro j hj
    have hj' : j + 1 ≤ p.length := by omega
    simp only [l, List.getElem_set]
    rw [← Walk.getVert_eq_support_getElem p (by omega : j ≤ p.length),
        ← Walk.getVert_eq_support_getElem p hj']
    by_cases h₁ : i = j
    · subst i
      simpa using hr (by omega)
    by_cases h₂ : i = j + 1
    · subst i
      simpa using hl (by omega)
    simp [h₁, h₂, p.adj_getVert_succ (by omega : j < p.length)]
  let q := Walk.ofSupport l hne hchain
  refine ⟨_, _, q, ?_, ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_ofSupport]
    exact hp.support_nodup.set hz
  · simp [q, Walk.length_ofSupport, hlen]
  · rw [Walk.support_ofSupport]
    have hi' : i < l.length := by omega
    have he : l[i] = z := by simp [l]
    exact he ▸ List.getElem_mem hi'

open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189

/-- Every path through the unique omitted vertex is strictly shorter. -/
theorem shorter_path_through_omitted [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    {a b c d z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support)
    (q : G.Walk c d) (hq : q.IsPath) (hzq : z ∈ q.support) : q.length < p.length := by
  classical
  by_contra! hle
  have heq := le_antisymm (hm c d q hq) hle
  have hc : p.support.toFinsetᶜ = {z} := by
    ext v
    by_cases hv : v = z <;> simp_all
  have heqc : q.support.toFinsetᶜ.card = p.support.toFinsetᶜ.card := by
    simp [Finset.card_compl, List.toFinset_card_of_nodup hp.support_nodup,
      List.toFinset_card_of_nodup hq.support_nodup, Walk.length_support, heq]
  rw [hc, Finset.card_singleton] at heqc
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp heqc
  have hmiss : ∀ v, v ∉ q.support ↔ v = w := by
    intro v
    simpa using (Finset.ext_iff.mp hw v)
  have := unique_omission_invariant G h hσ p q hp hq hm heq hz hall
    ((hmiss w).mpr rfl) (fun v hv => by by_contra hn; exact hv ((hmiss v).mp hn))
  exact ((hmiss z).mpr this) hzq

/-- Two neighbors of the unique omitted vertex cannot flank a single path vertex. -/
theorem no_two_step_contacts [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v : α, distEven G v ≤ 1 + secondSmallestDegree G)
    {a b z : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (x y : α) (r : G.Walk x y), r.IsPath → r.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support)
    {i : ℕ} (hi : i+2 ≤ p.length) (h₁ : G.Adj z (p.getVert i))
    (h₂ : G.Adj z (p.getVert (i+2))) : False := by
  obtain ⟨c,d,q,hq,he,hzq⟩ := exchange_path_vertex G p hp hz
    (i := i+1) (by omega) (fun _ => by simpa using h₁.symm) (fun _ => h₂)
  have := shorter_path_through_omitted G h hσ p hp hm hz hall q hq hzq
  omega

end WrittenOnTheWallII.GraphConjecture189
