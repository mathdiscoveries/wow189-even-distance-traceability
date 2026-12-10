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

@[expose] public section

namespace Wow189Traceability.Core.M040

/-! The distance layers of a uniquely omitted vertex at a triangle-free contact. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M031.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M034.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- If an edge from the unique omission lies in no triangle, its opposite endpoint misses
exactly one second neighbor of the omission. The omission has eccentricity at most three,
and every common distance-three vertex can meet the distance-two layer only there. -/
theorem unique_gateway_of_triangle_free_contact
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b z x : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (hz : z ∉ p.support) (hall : ∀ v, v ≠ z → v ∈ p.support) (hx : G.Adj z x)
    (free : ∀ v, G.Adj x v → ¬ G.Adj z v) :
    ∃ m, G.dist z m = 2 ∧ ¬ G.Adj x m ∧
      (univ.filter fun v => Even (G.dist z v)) = insert m (G.neighborFinset x) ∧
      (∀ t, G.dist z t ≤ 3) ∧
      (∀ t v, G.dist x t = 3 → G.Adj t v → G.dist z v = 2 → v = m) := by
  classical
  obtain ⟨y,m,hy,hym,hmz,hnz,hnx⟩ :=
    exists_missed_second_neighbor_of_unique_omission G h hσ p hp hm hz hall hx
  let E := univ.filter fun v => Even (G.dist z v)
  have short {y v : α} (hy : G.Adj z y) (hv : G.Adj y v) : G.dist z v ≤ 2 := by
    simpa using G.dist_le (Walk.cons hy (Walk.cons hv Walk.nil))
  have dm : G.dist z m = 2 := by
    have h2 := short hy hym
    have h0 : G.dist z m ≠ 0 := fun e => hmz (h.dist_eq_zero_iff.mp e).symm
    have h1 : G.dist z m ≠ 1 := fun e => hnz (G.dist_eq_one_iff_adj.mp e)
    omega
  have sub : insert m (G.neighborFinset x) ⊆ E := by
    intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hv with rfl | hv
    · simp [dm]
    have adj := (G.mem_neighborFinset _ _).mp hv
    by_cases eq : z = v
    · simp [eq]
    exact even_of_two_step_nonedge G hx adj eq (free v adj)
  have high : G.secondSmallestDegree ≤ G.degree x := by
    have low := degree_lt_second_of_unique_omission G h hσ p hp hm hz hall
    have hi := secondSmallestDegree_le_max_degree G hx.ne
    omega
  have exactE : E = insert m (G.neighborFinset x) := by
    symm
    apply eq_of_subset_of_card_le sub
    rw [card_insert_of_notMem (fun hv => hnx ((G.mem_neighborFinset _ _).mp hv)),
      G.card_neighborFinset_eq_degree]
    change G.distEven z ≤ _
    have := hσ z
    omega
  have never (v : α) : G.dist z v ≠ 4 := by
    intro hv
    have mem : v ∈ E := mem_filter.mpr ⟨mem_univ _,by rw [hv]; exact ⟨2,rfl⟩⟩
    rw [exactE] at mem
    rcases mem_insert.mp mem with rfl | adj
    · omega
    have := short hx ((G.mem_neighborFinset _ _).mp adj)
    omega
  have walkBound {v w : α} (q : G.Walk v w) : G.dist z w ≤ 3 → G.dist z v ≤ 3 := by
    induction q with
    | nil => exact id
    | @cons u v w edge q ih =>
      intro last
      have prev := ih last
      have step := dist_le_dist_add_one_of_adj G h edge z
      have eu : G.dist u z = G.dist z u := G.dist_comm
      have ev : G.dist v z = G.dist z v := G.dist_comm
      rw [eu,ev] at step
      have := never u
      omega
  refine ⟨m,dm,hnx,exactE,fun t => ?_,?_⟩
  · obtain ⟨q⟩ := h t z
    exact walkBound q (by simp)
  intro t v ht htv hv
  have hvE : v ∈ E := mem_filter.mpr ⟨mem_univ _,by simp [hv]⟩
  rw [exactE] at hvE
  rcases mem_insert.mp hvE with eq | adj
  · exact eq
  have ds := G.dist_le (Walk.cons ((G.mem_neighborFinset _ _).mp adj) (Walk.cons htv.symm Walk.nil))
  simp only [Walk.length_cons,Walk.length_nil] at ds
  omega

end WrittenOnTheWallII.GraphConjecture189
