/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case10

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189.PendantCase
open SimpleGraph
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M006.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M015.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M022.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- Every connected graph satisfying the even-distance bound
and having a vertex of degree one has a Hamiltonian path. -/
private theorem conjecture189_of_leaf (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (z : α) (hz : G.degree z = 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  have hbnd := distEven_le_of_max_le G hσ
  have hn := card_le_closed_degree_mul_even_bound G h z hbnd
  rw [hz] at hn
  have high {v : α} (hv : v ≠ z) : G.secondSmallestDegree ≤ G.degree v := by
    have he := secondSmallestDegree_le_max_degree G hv
    have hpos := h.preconnected.degree_pos_of_nontrivial v
    omega
  obtain ⟨a,b,p,hp,hm⟩ := exists_longest_path G
  refine ⟨a,b,p,?_⟩
  by_contra hnHam
  rcases _root_.Wow189Traceability.Core.M023.WrittenOnTheWallII.GraphConjecture189.longest_path_omission_alternatives G h hbnd p hp hm hnHam with ⟨v,hv,hs,_,_⟩ | ⟨hl,hmany⟩
  · have low := degree_lt_second_of_unique_omission G h hbnd p hp hm hv hs
    have he : v = z := by by_contra hne; exact (Nat.not_lt_of_ge (high hne)) low
    subst v
    have := two_le_degree_of_missed_vertex G h hbnd p hp hm hv
    omega
  · let D : Set α := {z}ᶜ
    let H := G.induce D
    have hD : Fintype.card D = Fintype.card α - 1 := by
      dsimp only [D]
      rw [Fintype.card_compl_set]
      simp
    let : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hH : H.Connected := h.induce_compl_singleton_of_degree_eq_one hz
    obtain ⟨x,y,q,hq,hqm⟩ := exists_longest_path H
    let emb := SimpleGraph.Embedding.induce (G := G) D
    have hlen := hm _ _ (q.map emb.toHom) (hq.map emb.injective)
    rw [Walk.length_map] at hlen
    by_cases hHam : q.IsHamiltonian
    · have := hHam.length_eq
      omega
    have hs := (longest_path_degree_sum_le H hH hq hqm hHam).1
    have hxy : x ≠ y := by
      intro e
      subst y
      have := longest_path_length_pos H hH hqm
      rw [(Walk.isPath_iff_nil.mp hq).eq_nil] at this
      simp at this
    obtain ⟨s,hsz,honly⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hz
    have hdeg (u : D) : G.degree u.val ≤ H.degree u + (if u.val = s then 1 else 0) := by
      have hmap := congrArg Finset.card (G.map_neighborFinset_induce (s := D) u)
      rw [Finset.card_map, H.card_neighborFinset_eq_degree] at hmap
      have hset : G.neighborFinset u.val ∩ D.toFinset = (G.neighborFinset u.val).erase z := by
        ext v
        simp [D,and_comm]
      rw [hset] at hmap
      by_cases hu : u.val = s
      · have := Finset.pred_card_le_card_erase (s := G.neighborFinset u.val) (a := z)
        rw [G.card_neighborFinset_eq_degree] at this
        simp only [hu,if_true]
        omega
      · have hnot : z ∉ G.neighborFinset u.val :=
          fun he => hu (honly _ ((G.mem_neighborFinset _ _).mp he).symm)
        simpa [hu,Finset.erase_eq_of_notMem hnot,G.card_neighborFinset_eq_degree] using hmap.ge
    have hx := high (v := x.val) x.property
    have hy := high (v := y.val) y.property
    have hdx := hdeg x
    have hdy := hdeg y
    have hne : x.val ≠ y.val := fun he => hxy (Subtype.ext he)
    split_ifs at hdx hdy <;> grind

end WrittenOnTheWallII.GraphConjecture189.PendantCase


namespace WrittenOnTheWallII.GraphConjecture189.CutEndpointCase
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M002.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M017.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M029.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M030.WrittenOnTheWallII.GraphConjecture189

/-- In a connected graph satisfying the even-distance bound, deleting
any vertex leaves every component containing an endpoint of any prescribed longest path. -/
private theorem longest_path_endpoints_cover_vertex_deletion
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (hm : ∀ (u v : α) (q : G.Walk u v), q.IsPath → q.length ≤ p.length)
    (c : α) (x : {v : α // v ≠ c}) :
    (∃ ha : a ≠ c, (G.induce {v | v ≠ c}).Reachable x ⟨a,ha⟩) ∨
    (∃ hb : b ≠ c, (G.induce {v | v ≠ c}).Reachable x ⟨b,hb⟩) := by
  classical
  let H := G.induce {v : α | v ≠ c}
  have he := distEven_le_of_max_le G hσ
  have meets : ∃ t ∈ p.support, ∃ ht : t ≠ c, H.Reachable x ⟨t,ht⟩ := by
    by_contra! miss
    have out {v} (hv : v ≠ c) (reach : H.Reachable x ⟨v,hv⟩) : v ∉ p.support :=
      fun hmem => miss v hmem hv reach
    by_cases hc : c ∈ p.support
    · let C := univ.filter fun v => ∃ hv : v ≠ c, H.Reachable x ⟨v,hv⟩
      have hx : x.val ∈ C := mem_filter.mpr ⟨mem_univ _, x.property, .rfl⟩
      have extend {u v : α} (hu : u ∈ C) (hv : v ≠ c) (edge : G.Adj u v) : v ∈ C := by
        obtain ⟨huc,reach⟩ := (mem_filter.mp hu).2
        have adj : H.Adj ⟨u,huc⟩ ⟨v,hv⟩ := edge
        exact mem_filter.mpr ⟨mem_univ _,hv,reach.trans adj.reachable⟩
      have outside (u) (hu : u ∈ C) : u ∉ p.support := by
        obtain ⟨huc,reach⟩ := (mem_filter.mp hu).2
        exact out huc reach
      exact no_single_attachment_off_path_component G h he p hp hm C ⟨_,hx⟩ outside
        (fun u hu v adj hv => extend hu (fun eq => hv (eq ▸ hc)) adj)
        c hc (fun u hu v hv adj => by by_contra ne; exact outside _ (extend hu ne adj) hv)
    · obtain ⟨u,hu,reach,edge⟩ := exists_adj_in_component_of_connected G h c x
      have upper := length_lt_twice_second_of_missed_cut G h he p hp hc (out hu reach) edge
        (fun t ht r => out (fun e => hc (e ▸ ht)) (reach.trans r) ht)
      by_cases leaf : ∃ v, G.degree v = 1
      · obtain ⟨v,hv⟩ := leaf
        obtain ⟨_,_,q,hq⟩ := PendantCase.conjecture189_of_leaf G h hσ v hv
        have bound := hm _ _ q hq.isPath
        have maxlen := isPath_length_lt_card G hp
        rw [hq.length_eq] at bound
        exact hc ((Walk.isHamiltonian_iff_isPath_and_length_eq.mpr ⟨hp,by omega⟩).mem_support c)
      have deg (v) : 2 ≤ G.degree v := by
        have := h.preconnected.degree_pos_of_nontrivial v
        have ne : G.degree v ≠ 1 := fun e => leaf ⟨v,e⟩
        omega
      have lower := twice_second_le_length_of_nonleaf_ends G h p hp hm
        (fun ham => hc (ham.mem_support c)) (deg a) (deg b)
      omega
  obtain ⟨t,ht,htc,rt⟩ := meets
  have ends {a b : α} (q : G.Walk a b) (path : q.IsPath) (mem : t ∈ q.support) :
      (∃ ha : a ≠ c, H.Reachable ⟨t,htc⟩ ⟨a,ha⟩) ∨
      (∃ hb : b ≠ c, H.Reachable ⟨t,htc⟩ ⟨b,hb⟩) := by
    induction q with
    | nil =>
      have eq : t = _ := List.mem_singleton.mp mem
      subst t
      exact Or.inl ⟨htc,.rfl⟩
    | @cons a v b edge q ih =>
      rcases List.mem_cons.mp mem with eq | mem
      · subst t
        exact Or.inl ⟨htc,.rfl⟩
      have nodup := List.nodup_cons.mp path.support_nodup
      rcases ih (by simpa only [Walk.isPath_def] using nodup.2) mem with ⟨hv,r⟩ | right
      · by_cases ha : a = c
        · have hc : c ∉ q.support := ha ▸ nodup.1
          have hb : b ≠ c := fun e => hc (e ▸ q.end_mem_support)
          apply Or.inr
          refine ⟨hb,r.trans ?_⟩
          by_contra bad
          exact hc (mem_support_of_not_reachable_induce G c hv hb bad q)
        · have adj : H.Adj ⟨v,hv⟩ ⟨a,ha⟩ := edge.symm
          exact Or.inl ⟨ha,r.trans adj.reachable⟩
      · exact Or.inr right
  rcases ends p hp ht with ⟨ha,r⟩ | ⟨hb,r⟩
  · exact Or.inl ⟨ha,rt.trans r⟩
  · exact Or.inr ⟨hb,rt.trans r⟩

end WrittenOnTheWallII.GraphConjecture189.CutEndpointCase

namespace WrittenOnTheWallII.GraphConjecture189.BlockGraphCase
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M002.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M008.WrittenOnTheWallII.GraphConjecture189

/-- A connected block graph satisfying the even-distance bound has a
Hamiltonian path. The block condition is stated as separation of each nonadjacent pair
by a third vertex. -/
theorem conjecture189_of_block_graph
    {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : (univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (sep : ∀ x y : α, x ≠ y → ¬ G.Adj x y →
      ∃ c : α, ∃ hx : x ≠ c, ∃ hy : y ≠ c,
        ¬ (G.induce {v | v ≠ c}).Reachable ⟨x,hx⟩ ⟨y,hy⟩) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨a,b,p,hp,hm⟩ := exists_longest_path G
  refine ⟨a,b,p,hp.isHamiltonian_of_mem ?_⟩
  intro z
  by_contra hz
  obtain ⟨s,r,hs,hr,sr⟩ := exists_adj_mem_notMem_of_connected G h p.support p.start_mem_support hz
  let H := G.induce {v : α | v ≠ s}
  have impossible {a b : α} (q : G.Walk a b) (path : q.IsPath)
      (maximal : ∀ (u v : α) (w : G.Walk u v), w.IsPath → w.length ≤ q.length)
      (hsq : s ∈ q.support) (hrq : r ∉ q.support)
      (ha : a ≠ s) (reach : H.Reachable ⟨r,sr.ne.symm⟩ ⟨a,ha⟩) : False := by
    obtain ⟨i,hi,hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hsq
    have pos : 0 < i := by
      by_contra! zero
      have iz : i = 0 := by omega
      exact ha (by simpa [iz] using hi)
    have diff {k : ℕ} (hk : k < i) : q.getVert k ≠ s := by
      intro eq
      have := path_getVert_inj G path (by omega : k ≤ q.length) hlen (eq.trans hi.symm)
      omega
    have along (k : ℕ) (hk : k < i) : H.Reachable ⟨a,ha⟩ ⟨q.getVert k,diff hk⟩ := by
      induction k with
      | zero => simp
      | succ k ih =>
        have lt : k < i := by omega
        have edge : H.Adj ⟨q.getVert k,diff lt⟩ ⟨q.getVert (k+1), diff hk⟩ :=
          q.adj_getVert_succ (by omega)
        exact (ih lt).trans edge.reachable
    let k := i-1
    have lt : k < i := by dsimp [k]; omega
    have next : k+1 = i := by dsimp [k]; omega
    have vs : G.Adj (q.getVert k) s := by
      simpa only [next,hi] using q.adj_getVert_succ (show k < q.length by omega)
    have non : ¬ G.Adj r (q.getVert k) :=
      fun adj => no_consecutive_contacts G q path maximal hrq (by omega : k < q.length)
        ⟨adj,by simpa only [next,hi] using sr.symm⟩
    have ne : r ≠ q.getVert k := fun eq => hrq (eq ▸ q.getVert_mem_support k)
    obtain ⟨c,hrc,hvc,cut⟩ := sep r _ ne non
    by_cases eq : c = s
    · subst c
      exact cut (reach.trans (along k lt))
    have left : (G.induce {v | v ≠ c}).Adj ⟨r,hrc⟩ ⟨s,Ne.symm eq⟩ := sr.symm
    have right : (G.induce {v | v ≠ c}).Adj ⟨s,Ne.symm eq⟩ ⟨q.getVert k,hvc⟩ := vs.symm
    exact cut (left.reachable.trans right.reachable)
  rcases CutEndpointCase.longest_path_endpoints_cover_vertex_deletion G h hσ p hp hm s
    ⟨r,sr.ne.symm⟩ with ⟨ha,reach⟩ | ⟨hb,reach⟩
  · exact impossible p hp hm hs hr ha reach
  · exact impossible p.reverse hp.reverse (by simpa using hm) (by simpa using hs)
      (by simpa using hr) hb reach

end WrittenOnTheWallII.GraphConjecture189.BlockGraphCase

end Wow189Traceability.Case10
