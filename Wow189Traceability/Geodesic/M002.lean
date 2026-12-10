/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Geodesic.M001

@[expose] public section

namespace Wow189Traceability.Geodesic.M002

/-! Ore-type Hamiltonian path theorem (exchange argument) and the
    degree-bound regime of conjecture 189 (all eccentricities at most two). -/
namespace Wow189Ore

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

def miss (a b : V) : ℕ := if G.Adj a b then 0 else 1

private theorem miss_symm (a b : V) : miss G a b = miss G b a := by
  simp only [miss, G.adj_comm b a]

def cost (a : V) : List V → V → ℕ
  | [], b => miss G a b
  | x :: l, b => miss G a x + cost x l b

private lemma split_cost (a b c : V) (l r : List V) :
    cost G a (l ++ c :: r) b = cost G a l c + cost G c r b := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih => simp [cost, ih, Nat.add_assoc]

private lemma reverse_cost (a b : V) (l : List V) :
    cost G a l.reverse b = cost G b l a := by
  induction l generalizing a b with
  | nil => exact miss_symm G a b
  | cons x xs ih => simp [List.reverse_cons, split_cost, cost, ih, miss_symm G x b, Nat.add_comm]

private lemma scan_pair {P Q : V → Bool} (a : V) (l : List V)
    (h : l.length + 1 < (P a).toNat + (l.filter P).length + (l.filter Q).length) :
    ∃ p x y q, a :: l = p ++ x :: y :: q ∧ P x ∧ Q y := by
  induction l generalizing a with
  | nil => cases hv : P a <;> simp [hv] at h
  | cons b r ih =>
    by_cases cross : P a ∧ Q b
    · exact ⟨[],a,b,r,rfl,cross⟩
    · have hc : (P a).toNat + (Q b).toNat ≤ 1 := by
        cases ha : P a <;> cases hb : Q b <;> simp_all
      have count (T : V → Bool) : ((b :: r).filter T).length =
          (T b).toNat + (r.filter T).length := by
        cases ht : T b <;> simp [ht, Nat.add_comm]
      simp only [List.length_cons, count] at h
      obtain ⟨p,x,y,q,he,hx,hy⟩ := ih b (by omega)
      exact ⟨a::p,x,y,q,congrArg (a :: ·) he,hx,hy⟩

lemma count_pair {P Q : V → Bool} (l : List V)
    (h : l.length + 1 < (l.filter P).length + (l.filter Q).length) :
    ∃ p x y q, l = p ++ x :: y :: q ∧ P x ∧ Q y := by
  cases l with
  | nil => simp at h
  | cons a r =>
    apply scan_pair a r
    cases hp : P a <;> cases hq : Q a <;>
      simp [hp, hq] at h ⊢ <;> omega

private lemma reroot (a b : V) (l r : List V) (h : 0 < cost G a l b) :
    ∃ u v m, ¬ G.Adj u v ∧ (u :: m ++ [v]).Perm (a :: l ++ b :: r) ∧
      cost G u m v + miss G v u = cost G a l b + cost G b r a := by
  induction l generalizing a r with
  | nil =>
    refine ⟨b,a,r,?_,?_,?_⟩
    · intro hab
      simp [cost,miss,hab.symm] at h
    · simpa using (List.perm_append_singleton a (b :: r))
    · simp [cost, Nat.add_comm]
  | cons x xs ih =>
    by_cases hax : G.Adj a x
    · have hx : 0 < cost G x xs b := by simpa [cost,miss,hax] using h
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
      cost G a m a < cost G a (p ++ x :: y :: q) b + miss G b a := by
  refine ⟨p ++ x :: b :: (q.reverse ++ [y]), ?_, ?_⟩
  · apply List.Perm.cons
    change (p ++ x :: b :: (q.reverse ++ [y])).Perm ((p ++ x :: y :: q) ++ [b])
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.coe_reverse]
    simp only [← Multiset.singleton_add]
    ac_rfl
  · have hb : ¬ G.Adj b a := fun h => hn h.symm
    simp [split_cost,cost,reverse_cost,miss,hx.symm,hy.symm,hb, Nat.add_assoc]
    omega

variable [Fintype V] [DecidableEq V]

lemma degree_count (u : V) (l : List V) (hl : l.Perm Finset.univ.toList) :
    (l.filter (fun x => decide (G.Adj u x))).length = G.degree u := by
  rw [(hl.filter _).length_eq, ← List.toFinset_card_of_nodup
    (Finset.univ.nodup_toList.filter _), List.toFinset_filter, Finset.toList_toFinset,
    ← G.card_neighborFinset_eq_degree]
  congr 1
  ext x
  simp

private lemma improve (a b : V) (m : List V)
    (hdeg : Fintype.card V ≤ G.degree a + G.degree b)
    (hab : ¬ G.Adj a b) (hm : (a :: m ++ [b]).Perm Finset.univ.toList) :
    ∃ l, (a :: l).Perm Finset.univ.toList ∧ cost G a l a < cost G a m b + miss G b a := by
  have hba : ¬ G.Adj b a := fun h => hab h.symm
  have ha := degree_count G a _ hm
  have hb := degree_count G b _ hm
  have hl := hm.length_eq
  simp [hab,hba] at ha hb
  simp at hl
  obtain ⟨p,x,y,q,he,hx,hy⟩ := count_pair
    (P := fun w => decide (G.Adj b w)) (Q := fun w => decide (G.Adj a w)) m (by omega)
  subst m
  obtain ⟨l,hl',hc⟩ := swap_edges G a b x y p q hab (of_decide_eq_true hx) (of_decide_eq_true hy)
  exact ⟨l,hl'.trans hm,hc⟩

private lemma zero_tour [Nontrivial V]
    (hd : ∀ a b : V, a ≠ b → ¬ G.Adj a b → Fintype.card V ≤ G.degree a + G.degree b) :
    ∃ a l, (a :: l).Perm Finset.univ.toList ∧ cost G a l a = 0 := by
  classical
  let Good (k : ℕ) := ∃ (a : V) (l : List V), (a :: l).Perm Finset.univ.toList ∧ cost G a l a = k
  have ex : ∃ k, Good k := by
    cases he : (Finset.univ : Finset V).toList with
    | nil => have := Finset.univ_nonempty (α := V); simp_all
    | cons a l => exact ⟨_, a, l, by rw [he], rfl⟩
  obtain ⟨a,l,hp,hc⟩ := Nat.find_spec ex
  by_contra! hn
  have hpos : 0 < cost G a l a := by
    exact Nat.pos_of_ne_zero (hn a l hp)
  cases l with
  | nil =>
    have hh := hp.length_eq
    simp at hh
    have := Fintype.one_lt_card (α := V)
    omega
  | cons b r =>
    have rot : ∃ u v m, ¬ G.Adj u v ∧ (u :: m ++ [v]).Perm Finset.univ.toList ∧
        cost G u m v + miss G v u = cost G a (b :: r) a := by
      by_cases ht : 0 < cost G b r a
      · obtain ⟨u,v,m,h1,h2,h3⟩ := reroot G b a r [] ht
        refine ⟨u,v,m,h1,h2.trans ((List.perm_append_singleton a (b :: r)).trans hp),?_⟩
        simpa [cost,miss_symm G b a,Nat.add_comm] using h3
      · have hm : 0 < cost G a [] b := by simp only [cost] at hpos ⊢; omega
        obtain ⟨u,v,m,h1,h2,h3⟩ := reroot G a b [] r hm
        exact ⟨u,v,m,h1,h2.trans hp,h3⟩
    obtain ⟨u,v,m,h1,h2,h3⟩ := rot
    have huv : u ≠ v := by
      have hnd := h2.nodup_iff.mpr Finset.univ.nodup_toList
      exact fun he => (List.nodup_cons.mp hnd).1 (by simp [he])
    obtain ⟨l',hp',hc'⟩ := improve G u v m (hd u v huv h1) h1 h2
    have hmin := Nat.find_min' ex (show Good (cost G u l' u) from ⟨u,l',hp',rfl⟩)
    omega

lemma rooted_zero [Nontrivial V] (z : V)
    (hd : ∀ a b : V, a ≠ b → ¬ G.Adj a b → Fintype.card V ≤ G.degree a + G.degree b) :
    ∃ l, (z :: l).Perm Finset.univ.toList ∧ cost G z l z = 0 := by
  obtain ⟨a,l,hp,hc⟩ := zero_tour G hd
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
lemma chain_of_zero (a b : V) (l : List V) (h : cost G a l b = 0) :
    (a :: l).IsChain G.Adj := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [cost,Nat.add_eq_zero_iff] at h
    exact List.isChain_cons_cons.mpr ⟨by simpa [miss] using h.1, ih x h.2⟩

def cone : SimpleGraph (Option V) where
  Adj
    | some x, some y => G.Adj x y
    | none, none => False
    | _, _ => True
  symm.symm := by rintro (_|x) (_|y) <;> simp_all [G.adj_comm]
  loopless.irrefl := by rintro (_|x) <;> simp

lemma cone_degree (x : V) [DecidableRel (cone G).Adj] :
    (cone G).degree (some x) = G.degree x + 1 := by
  classical
  have eqn : (cone G).neighborFinset (some x) =
      insert none ((G.neighborFinset x).map Function.Embedding.some) := by
    ext z
    rw [SimpleGraph.mem_neighborFinset]
    cases z <;> simp [cone]
  rw [← SimpleGraph.card_neighborFinset_eq_degree,eqn,Finset.card_insert_of_notMem (by simp),
    Finset.card_map,G.card_neighborFinset_eq_degree]

omit [Fintype V] [DecidableEq V] in
lemma list_of_some (l : List (Option V)) (h : none ∉ l) :
    ∃ r : List V, l = r.map some := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons a t ih =>
    cases a with
    | none => simp at h
    | some x =>
      obtain ⟨r,hr⟩ := ih (by simpa using h)
      exact ⟨x::r,by simp [hr]⟩

theorem ore_path [Nontrivial V]
    (hd : ∀ a b : V, a ≠ b → ¬ G.Adj a b → Fintype.card V ≤ G.degree a + G.degree b + 1) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨l,hp,hc⟩ := rooted_zero (cone G) none (by
    rintro (_|x) (_|y) hn ha
    · exact (hn rfl).elim
    · exact (ha trivial).elim
    · exact (ha trivial).elim
    · have := hd x y (by simpa using hn) ha
      simp only [Fintype.card_option,cone_degree]
      omega)
  have hn := hp.nodup_iff.mpr Finset.univ.nodup_toList
  obtain ⟨r,rfl⟩ := list_of_some l (List.nodup_cons.mp hn).1
  have hall (x : V) : x ∈ r := by
    have hh := hp.mem_iff.mpr (show some x ∈ Finset.univ.toList by simp)
    simpa using hh
  have hne : r ≠ [] := fun he => by simpa [he] using hall (Classical.arbitrary V)
  have hchain := (chain_of_zero (cone G) _ _ _ hc).of_cons
  have hr : r.IsChain G.Adj := by simpa [List.isChain_map,cone] using hchain
  refine ⟨_,_,Walk.ofSupport r hne hr,?_⟩
  intro x
  rw [Walk.support_ofSupport]
  have hnd : r.Nodup := List.Nodup.of_map _ (List.nodup_cons.mp hn).2
  exact le_antisymm (List.nodup_iff_count_le_one.mp hnd x) (List.count_pos_iff.mpr (hall x))

end Wow189Ore

namespace WrittenOnTheWallII.GraphConjecture189

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma sigma_le_max_degree [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    {a b : α} (hab : a ≠ b) :
    secondSmallestDegree G ≤ max (G.degree a) (G.degree b) := by
  by_contra! h
  set s := secondSmallestDegree G
  set ds := degreeSequence G with hds_def
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := α))
  obtain ⟨x, y, t, hds⟩ : ∃ x y t, ds = x :: y :: t := by
    rcases h1 : ds with _ | ⟨x, _ | ⟨y, t⟩⟩
    · simp [h1] at hlen
    · simp [h1] at hlen
    · exact ⟨x, y, t, rfl⟩
  have hy : y = s := by simp [s, secondSmallestDegree, ← hds_def, hds]
  have hsorted : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [hds] at hsorted
  have ht : ∀ z ∈ t, y ≤ z := (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1
  -- count of entries below `s` in the sorted sequence is at most one
  have hcnt : (ds.filter (fun d => decide (d < s))).length ≤ 1 := by
    rw [hds]
    have h2 : (t.filter (fun d => decide (d < s))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro z hz
      have := ht z hz
      simp; omega
    simp only [List.filter_cons]
    have : ¬ (y < s) := by omega
    simp [this, h2]
    split <;> simp
  have hco : (↑ds : Multiset ℕ) = Finset.univ.val.map (fun v : α => G.degree v) := by
    simp [ds, degreeSequence]
  have hm : (Multiset.filter (fun d => d < s) (Finset.univ.val.map (fun v : α => G.degree v))).card
      ≤ 1 := by
    rw [← hco, Multiset.filter_coe, Multiset.coe_card]
    simpa using hcnt
  rw [Multiset.filter_map, Multiset.card_map] at hm
  have hsub : ({a, b} : Finset α) ⊆ Finset.univ.filter (fun v => G.degree v < s) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> simp <;> omega
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at this
  have h3 : (Finset.univ.filter (fun v => G.degree v < s)).card ≤ 1 := by
    exact hm
  omega


/-- Degree-bound traceability criterion: `n ≤ deg v + σ + 1` for every `v` gives a
Hamiltonian path, since two distinct vertices have degree sum at least `min + σ ≥ n - 1`. -/
lemma traceable_of_degree_bound_aux [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hd : ∀ v, Fintype.card α ≤ G.degree v + secondSmallestDegree G + 1) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  apply Wow189Ore.ore_path
  intro a b hab _
  have hm := sigma_le_max_degree G hab
  have ha := hd a
  have hb := hd b
  rcases le_total (G.degree a) (G.degree b) with h | h
  · rw [max_eq_right h] at hm; omega
  · rw [max_eq_left h] at hm; omega

/-- Conjecture 189 holds whenever every vertex has eccentricity at most two. -/
theorem conjecture189_of_radius_two [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ : (Finset.univ.image (distEven G)).max' (by simp) ≤ 1 + secondSmallestDegree G)
    (hd : ∀ v w, G.dist v w ≤ 2) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian :=
  traceable_of_degree_bound_aux G fun v =>
    _root_.Wow189Traceability.Geodesic.M001.WrittenOnTheWallII.GraphConjecture189.degree_bound_at_radius_two
      G hσ v (hd v)

end WrittenOnTheWallII.GraphConjecture189
