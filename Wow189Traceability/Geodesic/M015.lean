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
public import Wow189Traceability.Geodesic.M008
public import Wow189Traceability.Geodesic.M009
public import Wow189Traceability.Geodesic.M011
public import Wow189Traceability.Geodesic.M012
public import Wow189Traceability.Geodesic.M013
public import Wow189Traceability.Geodesic.M014

@[expose] public section

namespace Wow189Traceability.Geodesic.M015

/-! Splicing at a distant pair of degree sum at least the order minus two. -/
open _root_.Wow189Traceability.Geodesic.M013.Wow189DistantEdge


namespace Wow189DistantEdge
open SimpleGraph
variable {V : Type*} (G : SimpleGraph V)

theorem splice {L R : List V} {a b : V} (ab : G.Adj a b)
    (ha : CanStart G L a) (hb : CanStart G R b) :
    ∃ t : List V, t.Perm (L ++ R) ∧ t.IsChain G.Adj := by
  obtain ⟨l,pl,cl⟩ := ha
  obtain ⟨r,pr,cr⟩ := hb
  refine ⟨(a :: l).reverse ++ b :: r,
    ((List.reverse_perm _).trans pl).append pr, (reverse_chain G cl).append cr ?_⟩
  intro x hx y hy
  have ax : a = x := by simpa only [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff] using hx
  have by' : b = y := by simpa using hy
  exact ax ▸ by' ▸ ab

/-- Two complementary paths rooted at a dominating pair can be spliced in a connected graph. -/
theorem join_paths (h : G.Connected) (v w : V) (l r : List V)
    (cl : (v :: l).IsChain G.Adj) (cr : (w :: r).IsChain G.Adj)
    (dis : ∀ x ∈ v :: l, x ∉ w :: r)
    (all : ∀ x, x ∈ v :: l ∨ x ∈ w :: r)
    (cov : ∀ x, x ≠ v → x ≠ w → G.Adj v x ∨ G.Adj w x)
    (vl : v ∉ l) (wr : w ∉ r) :
    ∃ t : List V, t.Perm ((v :: l) ++ w :: r) ∧ t.IsChain G.Adj := by
  classical
  have lv := endpoint_alternative G v w l cl (by
    intro x hx
    exact cov x (fun e => vl (e ▸ hx)) (fun e =>
      dis x (List.mem_cons_of_mem _ hx) (e ▸ List.mem_cons_self)))
  have rv := endpoint_alternative G w v r cr (by
    intro x hx
    exact (cov x (fun e => dis v List.mem_cons_self (e ▸ List.mem_cons_of_mem _ hx))
      (fun e => wr (e ▸ hx))).symm)
  rcases lv with ⟨x,wx,hx⟩ | lv
  · exact splice G wx.symm hx ⟨r,List.Perm.refl _,cr⟩
  rcases rv with ⟨y,vy,hy⟩ | rv
  · exact splice G vy ⟨l,List.Perm.refl _,cl⟩ hy
  have cross : ∃ x ∈ v :: l, ∃ y ∈ w :: r, G.Adj x y := by
    by_contra no
    obtain ⟨p⟩ := h.preconnected v w
    have keep {a b : V} (q : G.Walk a b) (ha : a ∈ v :: l) : b ∈ v :: l := by
      induction q with
      | nil => exact ha
      | @cons a t b e _ ih =>
        exact ih ((all t).resolve_right (fun ht => no ⟨a,ha,t,ht,e⟩))
    exact dis w (keep p List.mem_cons_self) List.mem_cons_self
  obtain ⟨x,hx,y,hy,e⟩ := cross
  exact splice G e (lv x hx) (rv y hy)

theorem dominates_of_degree_sum [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (h : G.Connected) {v w : V} (far : 2 < G.dist v w)
    (hs : Fintype.card V ≤ G.degree v + G.degree w + 2) :
    ∀ x, x ≠ v → x ≠ w → G.Adj v x ∨ G.Adj w x := by
  classical
  have ne : v ≠ w := by rintro rfl; simp at far
  have nw : ¬ G.Adj v w := fun e => by rw [dist_eq_one_iff_adj.mpr e] at far; omega
  have dis : Disjoint (G.neighborFinset v) (G.neighborFinset w) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have ht := h.dist_triangle (u := v) (v := x) (w := w)
    rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hx),
      dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp hy).symm] at ht
    omega
  intro x xv xw
  by_contra! miss
  have sub : G.neighborFinset v ∪ G.neighborFinset w ⊆ ({x,v,w} : Finset V)ᶜ := by
    intro y hy
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
    simp only [Finset.mem_union, mem_neighborFinset] at hy
    rintro (rfl | rfl | rfl) <;> grind [SimpleGraph.adj_comm, SimpleGraph.irrefl]
  have sz := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, G.card_neighborFinset_eq_degree,
    G.card_neighborFinset_eq_degree, Finset.card_compl] at sz
  have three : ({x,v,w} : Finset V).card = 3 := by simp [xv,xw,ne]
  have card := Finset.card_le_univ ({x,v,w} : Finset V)
  omega

end Wow189DistantEdge

namespace Wow189DistantEdge
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A distant pair at degree sum n-2 can be completed without changing traceability. -/
theorem remove_distant_edge_at_degree_sum (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.Connected) (v w : V) (far : 2 < G.dist v w)
    (sum : Fintype.card V ≤ G.degree v + G.degree w + 2)
    (path : ∃ a b : V, ∃ p : (G ⊔ fromEdgeSet {s(v,w)}).Walk a b, p.IsHamiltonian) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨_,_,p,hp⟩ := path
  let H := G ⊔ fromEdgeSet {s(v,w)}
  have added {x y : V} (e : H.Adj x y) : G.Adj x y ∨ s(x,y) = s(v,w) :=
    e.elim Or.inl (fun t => Or.inr t.1)
  have finish (t : List V) (perm : t.Perm p.support) (ch : t.IsChain G.Adj) :
      ∃ a b : V, ∃ q : G.Walk a b, q.IsHamiltonian := by
    have ne : t ≠ [] := fun e => by simpa [e] using perm.mem_iff.mpr (hp.mem_support v)
    refine ⟨_, _, Walk.ofSupport t ne ch, ?_⟩
    intro z
    rw [Walk.support_ofSupport, perm.count_eq]
    exact hp z
  by_cases ok : p.support.IsChain G.Adj
  · exact finish _ (.refl _) ok
  rw [List.isChain_iff_forall_rel_of_append_cons_cons] at ok
  push Not at ok
  obtain ⟨a,b,q,r,eq,bad⟩ := ok
  have old : (q ++ a :: b :: r).IsChain H.Adj := eq ▸ p.isChain_adj_support
  obtain ⟨cL,edge,cR⟩ := List.isChain_append_cons_cons.mp old
  have pair := (added edge).resolve_left bad
  let L := a :: q.reverse
  let R := b :: r
  have lp : L.Perm (q ++ [a]) := by simpa [L] using List.reverse_perm (q ++ [a])
  have perm : (L ++ R).Perm p.support := by
    rw [eq]
    simpa [R] using lp.append_right R
  have nd := List.nodup_append.mp (perm.nodup_iff.mpr hp.isPath.support_nodup)
  have dis (x : V) (hx : x ∈ L) (hy : x ∈ R) := nd.2.2 x hx x hy rfl
  have aL : a ∈ L := List.mem_cons_self
  have bR : b ∈ R := List.mem_cons_self
  have left : L.IsChain G.Adj := by
    have src : L.IsChain H.Adj := by simpa [L] using reverse_chain H cL
    apply src.imp_of_mem_imp
    intro x y hx hy e
    rcases added e with orig | ex
    · exact orig
    · rcases Sym2.eq_iff.mp (ex.trans pair.symm) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (dis _ hy bR).elim
      · exact (dis _ hx bR).elim
  have right : R.IsChain G.Adj := by
    apply cR.imp_of_mem_imp
    intro x y hx hy e
    rcases added e with orig | ex
    · exact orig
    · rcases Sym2.eq_iff.mp (ex.trans pair.symm) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (dis _ aL hx).elim
      · exact (dis _ aL hy).elim
  have cov := dominates_of_degree_sum G h far sum
  have dom : ∀ x, x ≠ a → x ≠ b → G.Adj a x ∨ G.Adj b x := by
    rcases Sym2.eq_iff.mp pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cov
    · exact fun x hx hy => (cov x hy hx).symm
  have all (x : V) : x ∈ L ∨ x ∈ R := List.mem_append.mp (perm.mem_iff.mpr (hp.mem_support x))
  obtain ⟨t,pt,ct⟩ := join_paths G h a b q.reverse r left right dis all dom
    (List.nodup_cons.mp nd.1).1 (List.nodup_cons.mp nd.2.1).1
  exact finish t (pt.trans perm) ct

#print axioms remove_distant_edge_at_degree_sum
end Wow189DistantEdge
