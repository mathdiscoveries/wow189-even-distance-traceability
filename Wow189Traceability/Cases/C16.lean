/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Core.Ledger

@[expose] public section

namespace Wow189Traceability.Case16

/-!
# Banked Special Cases for WoW #189 (`conjecture189`)

Standalone structural special cases proved with `0 sorry` and standard axioms only.
-/


namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M003.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M009.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M017.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- In a connected graph satisfying the even-distance bound, a path
whose deletion leaves a complete bipartite component K(m,n), with m,n ≥ 2,
can be replaced by a strictly longer path. -/
theorem exists_longer_path_of_biclique_exterior_component
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    {a b : α} (p : G.Walk a b) (hp : p.IsPath)
    (L R : Finset α) (dis : Disjoint L R) (size : 2 ≤ L.card) (sizeR : 2 ≤ R.card)
    (out : ∀ v ∈ L ∪ R, v ∉ p.support)
    (leftN : ∀ v ∈ L, (G.neighborFinset v).filter (· ∉ p.support) = R)
    (rightN : ∀ v ∈ R, (G.neighborFinset v).filter (· ∉ p.support) = L) :
    ∃ x y : α, ∃ q : G.Walk x y, q.IsPath ∧ p.length < q.length := by
  classical
  by_contra! hm
  let C := L ∪ R
  let A := fun v => (G.neighborFinset v).filter (· ∈ p.support)
  let E := fun v => univ.filter fun t => t ∉ p.support ∧ Even (G.dist v t)
  have highIn (S : Finset α) (hs : 2 ≤ S.card) : ∃ v ∈ S, G.secondSmallestDegree ≤ G.degree v := by
    obtain ⟨v,hv,w,hw,hvw⟩ := one_lt_card.mp hs
    have := secondSmallestDegree_le_max_degree G hvw
    by_cases hh : G.secondSmallestDegree ≤ G.degree v
    · exact ⟨v,hv,hh⟩
    · exact ⟨w,hw,by omega⟩
  obtain ⟨l,hl,hdl⟩ := highIn L size
  obtain ⟨r,hr,hdr⟩ := highIn R sizeR
  have lin {v} (hv : v ∈ L) : v ∈ C := mem_union_left _ hv
  have rin {v} (hv : v ∈ R) : v ∈ C := mem_union_right _ hv
  have cross {u v} (hu : u ∈ L) (hv : v ∈ R) : G.Adj u v := by
    rw [← leftN u hu] at hv
    exact (G.mem_neighborFinset _ _).mp (mem_filter.mp hv).1
  have own {S T : Finset α} {v w : α} (hv : v ∈ S) (_hw : w ∈ T)
      (separate : Disjoint S T) (ho : ∀ u ∈ S, u ∉ p.support)
      (N : ∀ u ∈ S, (G.neighborFinset u).filter (· ∉ p.support) = T)
      (edges : ∀ u ∈ S, G.Adj u w) : S ⊆ E v := by
    intro u hu
    refine mem_filter.mpr ⟨mem_univ _, ho u hu, ?_⟩
    by_cases eq : v = u
    · simp [eq]
    apply even_of_two_step_nonedge G (edges v hv) (edges u hu).symm eq
    intro edge
    have mem : u ∈ T := N v hv ▸ mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr edge, ho u hu⟩
    exact disjoint_left.mp separate hu mem
  have closed : ∀ v ∈ C, ∀ t, G.Adj v t → t ∉ p.support → t ∈ C := by
    intro v hv t ht hto
    have mem : t ∈ (G.neighborFinset v).filter (· ∉ p.support) :=
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ht,hto⟩
    rcases mem_union.mp hv with hv | hv
    · exact rin (leftN v hv ▸ mem)
    · exact lin (rightN v hv ▸ mem)
  have ha : a ∉ C := fun ha => out a ha p.start_mem_support
  obtain ⟨v,t,hv',ht',hvt⟩ := exists_adj_mem_notMem_of_connected G h C.toList
    (mem_toList.mpr (lin hl)) (by simpa using ha : a ∉ C.toList)
  have hv := mem_toList.mp hv'
  have ht : t ∈ p.support := by
    by_contra hn
    exact ht' (mem_toList.mpr (closed v hv t hvt hn))
  have amem {u t} (he : G.Adj u t) (ht : t ∈ p.support) : t ∈ A u :=
    mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr he,ht⟩
  have sides {S T : Finset α} {u : α} (hu : u ∈ S) (du : G.secondSmallestDegree ≤ G.degree u)
      (so : ∀ w ∈ S, w ∉ p.support)
      (localN : (G.neighborFinset u).filter (· ∉ p.support) = T)
      (ownE : ∀ w ∈ S, S ⊆ E w) (op : ∀ w ∈ T, G.Adj u w)
      (loc : v ∈ S ∨ v ∈ T) : S.card ≤ T.card := by
    by_contra! bigger
    have bound {w c} (hw : w ∈ S) (hc : c ∈ p.support) (hwc : G.Adj w c) :
        (A w).card + S.card ≤ G.secondSmallestDegree := by
      have hb := exterior_even_and_contacts_le G h p hp hm (so w hw) ⟨c,hc,hwc⟩
      change (A w).card + 1 + (E w).card ≤ _ at hb
      have := card_le_card (ownE w hw)
      have := hσ w
      omega
    have degU := card_filter_add_card_filter_not (s := G.neighborFinset u) (p := fun c => c ∈ p.support)
    rw [localN,G.card_neighborFinset_eq_degree] at degU
    change (A u).card + T.card = G.degree u at degU
    have emptyU : A u = ∅ := by
      by_contra hn
      obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr hn
      have := bound hu (mem_filter.mp hc).2 ((G.mem_neighborFinset _ _).mp (mem_filter.mp hc).1)
      omega
    rw [emptyU,card_empty] at degU
    have htN : ¬ G.Adj u t := fun hut => by
      have := amem hut ht
      rw [emptyU] at this
      exact notMem_empty _ this
    rcases loc with hvS | hvT
    · have := bound hvS ht hvt
      omega
    · let allE := univ.filter fun w => Even (G.dist u w)
      have sub : insert t S ⊆ allE := by
        intro w hw
        apply mem_filter.mpr
        refine ⟨mem_univ _, ?_⟩
        rcases mem_insert.mp hw with rfl | hw
        · exact even_of_two_step_nonedge G (op v hvT) hvt
            (fun eq => so u hu (eq.symm ▸ ht)) htN
        · exact (mem_filter.mp (ownE u hu hw)).2.2
      have cnt := card_le_card sub
      have htS : t ∉ S := fun hts => so t hts ht
      rw [card_insert_of_notMem htS] at cnt
      change S.card + 1 ≤ G.distEven u at cnt
      have := hσ u
      omega
  have leftE {w} (hw : w ∈ L) : L ⊆ E w := own hw hr dis (fun u hu => out u (lin hu))
    leftN (fun _ hu => cross hu hr)
  have rightE {w} (hw : w ∈ R) : R ⊆ E w := own hw hl dis.symm (fun u hu => out u (rin hu))
    rightN (fun _ hu => (cross hl hu).symm)
  have bal : L.card = R.card := Nat.le_antisymm
    (sides hl hdl (fun u hu => out u (lin hu)) (leftN l hl) (fun _ => leftE)
      (fun _ => cross hl) (mem_union.mp hv))
    (sides hr hdr (fun u hu => out u (rin hu)) (rightN r hr) (fun _ => rightE)
      (fun _ hu => (cross hu hr).symm) (mem_union.mp hv).symm)
  have evenSize {v} (hv : v ∈ C) : L.card ≤ (E v).card := by
    rcases mem_union.mp hv with hx | hx
    · exact card_le_card (leftE hx)
    · rw [bal]
      exact card_le_card (rightE hx)
  have extSize {v} (hv : v ∈ C) :
      ((G.neighborFinset v).filter (· ∉ p.support)).card = L.card := by
    rcases mem_union.mp hv with hv | hv
    · rw [leftN v hv, bal]
    · rw [rightN v hv]
  have deg {v} (hv : v ∈ C) : (A v).card + L.card = G.degree v := by
    have he := card_filter_add_card_filter_not (s := G.neighborFinset v) (p := fun t => t ∈ p.support)
    rwa [extSize hv, G.card_neighborFinset_eq_degree] at he
  have klt : L.card < G.secondSmallestDegree := by
    have hb := exterior_even_and_contacts_le G h p hp hm (out v hv) ⟨t,ht,hvt⟩
    change (A v).card + 1 + (E v).card ≤ _ at hb
    have := card_pos.mpr ⟨t,amem hvt ht⟩
    have := evenSize hv
    have := hσ v
    omega
  have att {u} (hu : u ∈ C) (hd : G.secondSmallestDegree ≤ G.degree u) : (A u).Nonempty := by
    apply card_pos.mp
    have := deg hu
    omega
  obtain ⟨s,hs⟩ := att (lin hl) hdl
  obtain ⟨q,hq⟩ := att (rin hr) hdr
  have eqAt {u v s t} (hu : u ∈ C) (hv : v ∈ C) (huv : G.Adj u v)
      (du : G.secondSmallestDegree ≤ G.degree u) (dv : G.secondSmallestDegree ≤ G.degree v)
      (hs : s ∈ A u) (ht : t ∈ A v) : s = t := by
    obtain ⟨i,hi,hilen⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_filter.mp hs).2
    obtain ⟨j,hj,jlen⟩ := Walk.mem_support_iff_exists_getVert.mp (mem_filter.mp ht).2
    have ordered {x y : α} (hx : x ∈ C) (hy : y ∈ C) (edge : G.Adj x y)
        (dx : G.secondSmallestDegree ≤ G.degree x) {i j : ℕ} (ij : i < j) (jl : j ≤ p.length)
        (xi : G.Adj x (p.getVert i)) (yj : G.Adj y (p.getVert j)) : False := by
      have hb := _root_.Wow189Traceability.Core.M014.WrittenOnTheWallII.GraphConjecture189.contacts_and_exterior_even_le_of_ordered_edge
        G h p hp hm (out x hx) (out y hy) edge ij jl xi yj
      change (A x).card + 2 + (E x).card ≤ _ at hb
      have := hσ x
      have := evenSize hx
      have := deg hx
      omega
    have us := (G.mem_neighborFinset _ _).mp (mem_filter.mp hs).1
    have vt := (G.mem_neighborFinset _ _).mp (mem_filter.mp ht).1
    subst s
    subst t
    rcases lt_trichotomy i j with ij | rfl | ji
    · exact (ordered hu hv huv du ij jlen us vt).elim
    · rfl
    · exact (ordered hv hu huv.symm dv ji hilen vt us).elim
  have base := eqAt (lin hl) (rin hr) (cross hl hr) hdl hdr hs hq
  have cap : (A l).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    exact (eqAt (lin hl) (rin hr) (cross hl hr) hdl hdr hu hq).trans
      (eqAt (lin hl) (rin hr) (cross hl hr) hdl hdr hv hq).symm
  have lim := deg (lin hl)
  apply no_single_attachment_off_path_component G h hσ p hp hm C ⟨l,lin hl⟩ out closed
    s (mem_filter.mp hs).2
  intro u hu t ht hut
  have hmemb := amem hut ht
  have hdu : G.secondSmallestDegree ≤ G.degree u := by
    have := card_pos.mpr ⟨t,hmemb⟩
    have := deg hu
    omega
  rcases mem_union.mp hu with hl' | hr'
  · exact (eqAt (lin hl') (rin hr) (cross hl' hr) hdu hdr hmemb hq).trans base.symm
  · exact eqAt (rin hr') (lin hl) (cross hl hr').symm hdu hdl hmemb hs

end WrittenOnTheWallII.GraphConjecture189

end Wow189Traceability.Case16
