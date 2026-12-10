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

@[expose] public section

namespace Wow189Traceability.Geodesic.M008

/- A degree-sum exchange restricted to the new edges of a supergraph. -/
/-! Relative degree-sum completion and a criterion using eccentricity-two vertices. -/

namespace RelativeOre

open SimpleGraph



variable {V : Type*} (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (k : ℕ)

private def miss (a b : V) : ℕ := if G.Adj a b then 0 else if H.Adj a b then 1 else k + 1

private theorem miss_symm (a b : V) : miss G H k a b = miss G H k b a := by
  simp only [miss, G.adj_comm b a, H.adj_comm b a]

private def cost (a : V) : List V → V → ℕ
  | [], b => miss G H k a b
  | x :: l, b => miss G H k a x + cost x l b

private lemma split_cost (a b c : V) (l r : List V) :
    cost G H k a (l ++ c :: r) b = cost G H k a l c + cost G H k c r b := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp [cost, ih, Nat.add_assoc]

private lemma reverse_cost (a b : V) (l : List V) :
    cost G H k a l.reverse b = cost G H k b l a := by
  induction l generalizing a b with
  | nil => exact miss_symm G H k a b
  | cons x xs ih => simp [List.reverse_cons, split_cost, cost, ih, miss_symm G H k x b, Nat.add_comm]

private lemma reroot (a b : V) (l r : List V) (h : 0 < cost G H k a l b) :
    ∃ u v m, ¬ G.Adj u v ∧ (u :: m ++ [v]).Perm (a :: l ++ b :: r) ∧
      cost G H k u m v + miss G H k v u = cost G H k a l b + cost G H k b r a := by
  induction l generalizing a r with
  | nil =>
    refine ⟨b,a,r,?_,?_,?_⟩
    · intro hab
      simp [cost,miss,hab.symm] at h
    · simpa using (List.perm_append_singleton a (b :: r))
    · simp [cost, Nat.add_comm]
  | cons x xs ih =>
    by_cases hax : G.Adj a x
    · have hx : 0 < cost G H k x xs b := by simpa [cost,miss,hax] using h
      obtain ⟨u,v,m,hu,hp,hc⟩ := ih x (r ++ [a]) hx
      refine ⟨u,v,m,hu,hp.trans ?_,?_⟩
      · simpa [List.append_assoc] using List.perm_append_singleton a (x :: xs ++ b :: r)
      · simpa [split_cost,cost,miss,hax,hax.symm] using hc
    · refine ⟨x,a,xs ++ b :: r,fun h => hax h.symm,?_,?_⟩
      · simpa [List.append_assoc] using List.perm_append_singleton a (x :: xs ++ b :: r)
      · simp [split_cost,cost]; omega

private lemma swap_edges (a b x y : V) (p q : List V)
    (hn : ¬ G.Adj a b) (hx : G.Adj b x) (hy : G.Adj a y) :
    ∃ m, (a :: m).Perm (a :: (p ++ x :: y :: q) ++ [b]) ∧
      cost G H k a m a < cost G H k a (p ++ x :: y :: q) b + miss G H k b a := by
  refine ⟨p ++ x :: b :: (q.reverse ++ [y]), ?_, ?_⟩
  · apply List.Perm.cons
    change (p ++ x :: b :: (q.reverse ++ [y])).Perm ((p ++ x :: y :: q) ++ [b])
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_reverse]
    simp only [← Multiset.singleton_add]
    ac_rfl
  · have hb : ¬ G.Adj b a := fun h => hn h.symm
    have hp : 0 < (if H.Adj b a then 1 else k + 1) := by split <;> omega
    simp [split_cost,cost,reverse_cost,miss,hx.symm,hy.symm,hb, Nat.add_assoc]
    omega

variable [Fintype V] [DecidableEq V]

private lemma improve (a b : V) (m : List V)
    (hdeg : Fintype.card V ≤ G.degree a + G.degree b)
    (hab : ¬ G.Adj a b) (hm : (a :: m ++ [b]).Perm Finset.univ.toList) :
    ∃ l, (a :: l).Perm Finset.univ.toList ∧ cost G H k a l a < cost G H k a m b + miss G H k b a := by
  have hba : ¬ G.Adj b a := fun h => hab h.symm
  have ha := _root_.Wow189Traceability.Geodesic.M002.Wow189Ore.degree_count G a _ hm
  have hb := _root_.Wow189Traceability.Geodesic.M002.Wow189Ore.degree_count G b _ hm
  have hl := hm.length_eq
  simp [hab,hba] at ha hb
  simp at hl
  have hs : m.length + 1 < (m.filter (fun w => decide (G.Adj b w))).length +
      (m.filter (fun w => decide (G.Adj a w))).length := by omega
  obtain ⟨p,x,y,q,he,hx,hy⟩ := _root_.Wow189Traceability.Geodesic.M002.Wow189Ore.count_pair m hs
  subst m
  obtain ⟨l,hl',hc⟩ := swap_edges G H k a b x y p q hab (of_decide_eq_true hx) (of_decide_eq_true hy)
  exact ⟨l,hl'.trans hm,hc⟩

private lemma zero_tour [Nontrivial V]
    (init : ∃ a l, (a :: l).Perm Finset.univ.toList ∧ cost G H k a l a ≤ k)
    (hd : ∀ a b : V, a ≠ b → H.Adj a b → ¬ G.Adj a b → Fintype.card V ≤ G.degree a + G.degree b) :
    ∃ a l, (a :: l).Perm Finset.univ.toList ∧ cost G H k a l a = 0 := by
  classical
  let Good (j : ℕ) := ∃ (a : V) (l : List V), (a :: l).Perm Finset.univ.toList ∧ cost G H k a l a = j
  obtain ⟨a₀,l₀,hp₀,hc₀⟩ := init
  have ex : ∃ j, Good j := ⟨_,a₀,l₀,hp₀,rfl⟩
  have hsmall : Nat.find ex ≤ k :=
    (Nat.find_min' ex (show Good _ from ⟨a₀,l₀,hp₀,rfl⟩)).trans hc₀
  obtain ⟨a,l,hp,hc⟩ := Nat.find_spec ex
  by_contra! hn
  have hpos : 0 < cost G H k a l a := by
    exact Nat.pos_of_ne_zero (hn a l hp)
  cases l with
  | nil =>
    have hh := hp.length_eq
    simp at hh
    have := Fintype.one_lt_card (α := V)
    omega
  | cons b r =>
    have rot : ∃ u v m, ¬ G.Adj u v ∧ (u :: m ++ [v]).Perm Finset.univ.toList ∧
        cost G H k u m v + miss G H k v u = cost G H k a (b :: r) a := by
      by_cases ht : 0 < cost G H k b r a
      · obtain ⟨u,v,m,h1,h2,h3⟩ := reroot G H k b a r [] ht
        refine ⟨u,v,m,h1,h2.trans ((List.perm_append_singleton a (b :: r)).trans hp),?_⟩
        simpa [cost,miss_symm G H k b a,Nat.add_comm] using h3
      · have hm : 0 < cost G H k a [] b := by simp only [cost] at hpos ⊢; omega
        obtain ⟨u,v,m,h1,h2,h3⟩ := reroot G H k a b [] r hm
        exact ⟨u,v,m,h1,h2.trans hp,h3⟩
    obtain ⟨u,v,m,h1,h2,h3⟩ := rot
    have huv : u ≠ v := by
      have hnd := h2.nodup_iff.mpr Finset.univ.nodup_toList
      exact fun he => (List.nodup_cons.mp hnd).1 (by simp [he])
    have hH : H.Adj u v := by
      by_contra hno
      have hG' : ¬ G.Adj v u := fun h => h1 h.symm
      have hH' : ¬ H.Adj v u := fun h => hno h.symm
      simp [miss, hG', hH'] at h3
      omega
    obtain ⟨l',hp',hc'⟩ := improve G H k u v m (hd u v huv hH h1) h1 h2
    have hmin := Nat.find_min' ex (show Good (cost G H k u l' u) from ⟨u,l',hp',rfl⟩)
    omega

private lemma rooted_zero [Nontrivial V] (z : V)
    (init : ∃ a l, (a :: l).Perm Finset.univ.toList ∧ cost G H k a l a ≤ k)
    (hd : ∀ a b : V, a ≠ b → H.Adj a b → ¬ G.Adj a b → Fintype.card V ≤ G.degree a + G.degree b) :
    ∃ l, (z :: l).Perm Finset.univ.toList ∧ cost G H k z l z = 0 := by
  obtain ⟨a,l,hp,hc⟩ := zero_tour G H k init hd
  by_cases ha : a = z
  · exact ha ▸ ⟨l,hp,hc⟩
  have hz : z ∈ a :: l := hp.mem_iff.mpr (by simp)
  obtain ⟨p,q,rfl⟩ := List.append_of_mem ((List.mem_cons.mp hz).resolve_left (Ne.symm ha))
  refine ⟨q ++ a :: p, ?_, ?_⟩
  · exact (show (z :: q ++ a :: p).Perm (a :: p ++ z :: q) by
      simpa only [List.cons_append] using (List.perm_append_comm (l₁ := z :: q) (l₂ := a :: p))).trans hp
  · rw [split_cost] at hc ⊢
    omega

omit [Fintype V] [DecidableEq V] in
private lemma chain_of_zero (a b : V) (l : List V) (h : cost G H k a l b = 0) :
    (a :: l).IsChain G.Adj := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [cost,Nat.add_eq_zero_iff] at h
    exact List.isChain_cons_cons.mpr ⟨by
      by_contra hn
      simp [miss, hn] at h
      split at h <;> omega, ih x h.2⟩



omit [Fintype V] [DecidableEq V] in
private lemma cost_le_of_chain (a b : V) (l : List V)
    (hc : (a :: l ++ [b]).IsChain H.Adj) : cost G H k a l b ≤ l.length + 1 := by
  induction l generalizing a with
  | nil =>
    have hab : H.Adj a b := by simpa using hc
    by_cases hg : G.Adj a b <;> simp [cost,miss,hab,hg]
  | cons x xs ih =>
    have ⟨hax, hxs⟩ := List.isChain_cons_cons.mp hc
    have h1 := ih x hxs
    have hm : miss G H k a x ≤ 1 := by by_cases hg : G.Adj a x <;> simp [miss,hax,hg]
    simp only [cost,List.length_cons]
    omega

/-- A spanning path transfers when all edges it may gain meet the degree-sum bound. -/
theorem path_transfer [Nontrivial V] (H : SimpleGraph V)
    (hd : ∀ a b : V, a ≠ b → H.Adj a b → ¬ G.Adj a b →
      Fintype.card V ≤ G.degree a + G.degree b + 1)
    (hH : ∃ a b : V, ∃ p : H.Walk a b, p.IsHamiltonian) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨a,b,p,hh⟩ := hH
  let n := Fintype.card V + 1
  have init : ∃ z l, (z :: l).Perm Finset.univ.toList ∧
      cost (_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone G) (_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone H) n z l z ≤ n := by
    refine ⟨none, p.support.map some, ?_, ?_⟩
    · apply List.perm_ext_iff_of_nodup
        (List.nodup_cons.mpr ⟨by simp, hh.isPath.support_nodup.map (Option.some_injective V)⟩)
        Finset.univ.nodup_toList |>.mpr
      rintro (_|x) <;> simp [hh.mem_support]
    · have hchain : ((none : Option V) :: p.support.map some ++ [none]).IsChain (_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone H).Adj := by
        have hp : (p.support.map some).IsChain (_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone H).Adj := by
          rw [List.isChain_map]
          exact p.isChain_adj_support
        rw [List.cons_append, List.isChain_cons, List.isChain_append]
        refine ⟨?_, hp, by simp, ?_⟩
        · cases hl : p.support with
          | nil => exact False.elim (p.support_ne_nil hl)
          | cons x xs => simp only [List.map_cons, List.cons_append, List.head?_cons, Option.mem_some_iff]; rintro _ rfl; trivial
        · intro x hx y hy
          have hy' : none = y := by simpa using hy
          subst y
          cases x with
          | none =>
            have hx' := List.mem_of_mem_getLast? hx
            simp at hx'
          | some x => trivial
      have hb := cost_le_of_chain (_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone G) (_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone H) n _ _ _ hchain
      simpa [n,hh.length_support] using hb
  obtain ⟨l,hp,hc⟩ := rooted_zero (_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone G) (_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone H) n none init (by
    rintro (_|x) (_|y) hn hH ha
    · exact (hn rfl).elim
    · exact (ha trivial).elim
    · exact (ha trivial).elim
    · have := hd x y (by simpa using hn) hH ha
      simp only [Fintype.card_option,_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone_degree]
      omega)
  have hn := hp.nodup_iff.mpr Finset.univ.nodup_toList
  obtain ⟨r,rfl⟩ := _root_.Wow189Traceability.Geodesic.M002.Wow189Ore.list_of_some l (List.nodup_cons.mp hn).1
  have hall (x : V) : x ∈ r := by
    have hh := hp.mem_iff.mpr (show some x ∈ Finset.univ.toList by simp)
    simpa using hh
  have hne : r ≠ [] := fun he => by simpa [he] using hall (Classical.arbitrary V)
  have hchain := (chain_of_zero (_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone G) (_root_.Wow189Traceability.Geodesic.M002.Wow189Ore.cone H) _ _ _ _ hc).of_cons
  have hr : r.IsChain G.Adj := by rw [List.isChain_map] at hchain; exact hchain
  refine ⟨_,_,Walk.ofSupport r hne hr,?_⟩
  intro x
  rw [Walk.support_ofSupport]
  have hnd : r.Nodup := List.Nodup.of_map _ (List.nodup_cons.mp hn).2
  exact le_antisymm (List.nodup_iff_count_le_one.mp hnd x) (List.count_pos_iff.mpr (hall x))


end RelativeOre

namespace Wow189Bulk
open SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/-- If at least floor(n/2) vertices meet the degree threshold n-1-σ,
two rounds of degree-sum completion give a spanning path. -/
theorem traceable_of_many_high (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (T : Finset α)
    (hh : ∀ v ∈ T, Fintype.card α ≤ G.degree v + G.secondSmallestDegree + 1)
    (hn : Fintype.card α ≤ 2 * T.card + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨x,_,hmin⟩ := Finset.exists_min_image Finset.univ (fun v : α => G.degree v) Finset.univ_nonempty
  by_cases hx : x ∈ T
  · apply _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.traceable_of_degree_bound_aux G
    intro w
    have := hmin w (Finset.mem_univ w)
    have := hh x hx
    omega
  have min' (a : α) (ha : a ≠ x) : G.secondSmallestDegree ≤ G.degree a := by
    have H := _root_.Wow189Traceability.Geodesic.M002.WrittenOnTheWallII.GraphConjecture189.sigma_le_max_degree G ha.symm
    simpa [max_eq_right (hmin a (Finset.mem_univ a))] using H
  let H : SimpleGraph α := {
    Adj := fun a b => G.Adj a b ∨ (a ≠ x ∧ b ≠ x ∧ a ≠ b ∧ (a ∈ T ∨ b ∈ T))
    symm.symm := fun {a b} e => e.elim (fun q => Or.inl q.symm)
      (fun q => Or.inr ⟨q.2.1,q.1,q.2.2.1.symm,q.2.2.2.symm⟩)
    loopless := ⟨fun v e => e.elim (G.loopless.irrefl v) (fun q => q.2.2.1 rfl)⟩ }
  apply RelativeOre.path_transfer G H
  · intro a b _ hab no
    obtain ⟨ha,hb,_,ht⟩ := hab.resolve_left no
    rcases ht with hT | hT
    · have := hh a hT
      have := min' b hb
      omega
    · have := hh b hT
      have := min' a ha
      omega
  let K : SimpleGraph α := {
    Adj := fun a b => G.Adj a b ∨ (a ≠ x ∧ b ≠ x ∧ a ≠ b)
    symm.symm := fun {a b} e => e.elim (fun q => Or.inl q.symm)
      (fun q => Or.inr ⟨q.2.1,q.1,q.2.2.symm⟩)
    loopless := ⟨fun v e => e.elim (G.loopless.irrefl v) (fun q => q.2.2 rfl)⟩ }
  apply RelativeOre.path_transfer H K
  · intro a b ab hab no
    have ng : ¬ G.Adj a b := fun e => no (Or.inl e)
    obtain ⟨ha,hb,_⟩ := hab.resolve_left ng
    have nt : ¬ (a ∈ T ∨ b ∈ T) := fun e => no (Or.inr ⟨ha,hb,ab,e⟩)
    have count (w : α) (hw : w ≠ x) (hT : w ∉ T) : T.card ≤ H.degree w := by
      rw [← H.card_neighborFinset_eq_degree]
      apply Finset.card_le_card
      intro z hz
      exact (H.mem_neighborFinset _ _).mpr (Or.inr ⟨hw,fun e => hx (e ▸ hz),
        fun e => hT (e ▸ hz), Or.inr hz⟩)
    have := count a ha (fun e => nt (Or.inl e))
    have := count b hb (fun e => nt (Or.inr e))
    omega
  · obtain ⟨y,hxy⟩ := h.preconnected.exists_adj_of_nontrivial x
    let rest := ((Finset.univ.erase x).erase y).toList
    have hall (v : α) : v ∈ x :: y :: rest := by
      simp [rest]
      tauto
    have hnd : (x :: y :: rest).Nodup := by
      simp [rest, hxy.ne, hxy.ne.symm, Finset.nodup_toList]
    have hout (z : α) (hz : z ∈ y :: rest) : z ≠ x := by
      intro e
      exact (List.nodup_cons.mp hnd).1 (e ▸ hz)
    have hc : (y :: rest).Pairwise K.Adj :=
      (List.nodup_cons.mp hnd).2.imp_of_mem fun ha hb hne =>
        Or.inr ⟨hout _ ha, hout _ hb, hne⟩
    have hchain : (x :: y :: rest).IsChain K.Adj :=
      List.isChain_cons_cons.mpr ⟨Or.inl hxy,hc.isChain⟩
    refine ⟨_,_,Walk.ofSupport (x :: y :: rest) (by simp) hchain,?_⟩
    intro v
    rw [Walk.support_ofSupport]
    exact le_antisymm (List.nodup_iff_count_le_one.mp hnd v)
      (List.count_pos_iff.mpr (hall v))

/-- Enough vertices of eccentricity at most two guarantee a Hamiltonian path
under the original even-distance bound. -/
theorem traceable_of_many_centres (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (T : Finset α) (hc : ∀ v ∈ T, ∀ w, G.dist v w ≤ 2)
    (hn : Fintype.card α ≤ 2 * T.card + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  exact traceable_of_many_high G h T (fun v hv =>
    _root_.Wow189Traceability.Geodesic.M001.WrittenOnTheWallII.GraphConjecture189.degree_bound_at_radius_two G hs v (hc v hv)) hn

end Wow189Bulk
