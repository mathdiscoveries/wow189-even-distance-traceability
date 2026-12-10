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
public import Wow189Traceability.Core.M044
public import Wow189Traceability.Core.M045
public import Wow189Traceability.Core.M046
public import Wow189Traceability.Core.M047
public import Wow189Traceability.Core.M048
public import Wow189Traceability.Core.M049
public import Wow189Traceability.Core.M050
public import Wow189Traceability.Core.M051
public import Wow189Traceability.Core.M052
public import Wow189Traceability.Core.M053
public import Wow189Traceability.Core.M054
public import Wow189Traceability.Core.M055
public import Wow189Traceability.Core.M056
public import Wow189Traceability.Core.M057
public import Wow189Traceability.Core.M058
public import Wow189Traceability.Core.M059
public import Wow189Traceability.Core.M060
public import Wow189Traceability.Core.M061
public import Wow189Traceability.Core.M062

@[expose] public section

namespace Wow189Traceability.Core.M063

/-! A two-gate bound on the third distance sphere of an exterior root. -/

namespace ExteriorTwoGates

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M057.BoundaryEvenCover

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem short {G : SimpleGraph α} {x y z : α}
    (xy : G.Adj x y) (yz : G.Adj y z) : G.dist x z ≤ 2 := by
  simpa using G.dist_le (Walk.cons xy (Walk.cons yz Walk.nil))

/-- When every third-layer vertex is reached in two steps from one of two
gates, each gate missing such a vertex spends an even witness outside the
third layer. If a gate misses none, its budget alone bounds the whole layer. -/
theorem third_layer_two_gates (G : SimpleGraph α) {K : ℕ} (hk : 2 ≤ K)
    {r s t : α} (rs : G.Adj r s) (rt : G.Adj r t) (ne : s ≠ t)
    (bs : G.distEven s ≤ K+1) (bt : G.distEven t ≤ K+1)
    (cover : ∀ z, G.dist r z = 3 → ∃ f, (G.Adj s f ∨ G.Adj t f) ∧ G.Adj f z) :
    (univ.filter fun z => G.dist r z = 3).card + 2 ≤ 2*K := by
  classical
  let R := univ.filter fun z => G.dist r z = 3
  let W := fun u => R.filter fun z => Even (G.dist u z)
  have member {u z} (rz : G.dist r z = 3) (ru : G.Adj r u)
      {f} (uf : G.Adj u f) (fz : G.Adj f z) : z ∈ W u := by
    have nz : u ≠ z := by intro e; rw [← e,G.dist_eq_one_iff_adj.mpr ru] at rz; omega
    have non : ¬G.Adj u z := fun edge => (by have := short ru edge; omega)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rz⟩,even_of_two_step_nonedge G uf fz nz non⟩
  have union : R ⊆ W s ∪ W t := by
    intro z hz
    have rz := (mem_filter.mp hz).2
    obtain ⟨f,gs,fz⟩ := cover z rz
    exact gs.elim (fun e => mem_union_left _ (member rz rs e fz))
      (fun e => mem_union_right _ (member rz rt e fz))
  have per {u} (ru : G.Adj r u) (budget : G.distEven u ≤ K+1) :
      (W u).card ≤ K := by
    have fresh : u ∉ W u := by simp [W,R,G.dist_eq_one_iff_adj.mpr ru]
    have sub : insert u (W u) ⊆ univ.filter (fun v => Even (G.dist u v)) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · simp
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    have c := card_le_card sub
    rw [card_insert_of_notMem fresh] at c
    change (W u).card + 1 ≤ G.distEven u at c
    omega
  have strict {u v} (ru : G.Adj r u) (rv : G.Adj r v) (diff : u ≠ v)
      (budget : G.distEven u ≤ K+1)
      (cv : ∀ z, G.dist r z = 3 → ∃ f, (G.Adj u f ∨ G.Adj v f) ∧ G.Adj f z)
      {z} (rz : G.dist r z = 3) (miss : z ∉ W u) : (W u).card + 1 ≤ K := by
    obtain ⟨w,wu,far,ev⟩ : ∃ w, w ≠ u ∧ G.dist r w ≠ 3 ∧ Even (G.dist u w) := by
      by_cases uv : G.Adj u v
      · obtain ⟨f,hf,fz⟩ := cv z rz
        have vf := hf.resolve_left (fun uf => miss (member rz ru uf fz))
        have fu : f ≠ u := by
          intro eq
          have := short ru (eq ▸ fz)
          omega
        have nf : ¬ G.Adj u f := fun e => miss (member rz ru e fz)
        exact ⟨f,fu,by have := short rv vf; omega,even_of_two_step_nonedge G uv vf fu.symm nf⟩
      · exact ⟨v,diff.symm,by rw [G.dist_eq_one_iff_adj.mpr rv]; decide,
          even_of_two_step_nonedge G ru.symm rv diff uv⟩
    have fresh : w ∉ W u := by simp [W,R,far]
    have fresh' : u ∉ insert w (W u) := by simp [W,R,wu.symm,G.dist_eq_one_iff_adj.mpr ru]
    have sub : insert u (insert w (W u)) ⊆ univ.filter (fun v => Even (G.dist u v)) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · simp
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨mem_univ _,ev⟩
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    have c := card_le_card sub
    rw [card_insert_of_notMem fresh',card_insert_of_notMem fresh] at c
    change (W u).card + 1 + 1 ≤ G.distEven u at c
    omega
  change R.card + 2 ≤ 2*K
  by_cases ss : R ⊆ W s
  · have := card_le_card ss
    have := per rs bs
    omega
  by_cases tt : R ⊆ W t
  · have := card_le_card tt
    have := per rt bt
    omega
  obtain ⟨x,rx,mx⟩ := Finset.not_subset.mp ss
  obtain ⟨y,ry,my⟩ := Finset.not_subset.mp tt
  have sc := strict rs rt ne bs cover (mem_filter.mp rx).2 mx
  have tc := strict rt rs ne.symm bt (by
    intro z rz
    obtain ⟨f,hf,fz⟩ := cover z rz
    exact ⟨f,hf.symm,fz⟩) (mem_filter.mp ry).2 my
  have := (card_le_card union).trans (card_union_le _ _)
  omega

end ExteriorTwoGates

#print axioms ExteriorTwoGates.third_layer_two_gates
