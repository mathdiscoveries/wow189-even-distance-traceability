/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Wow189Traceability.Defs
public import Wow189Traceability.Geodesic.Ledger
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace Wow189Traceability.Case25

/-! Counting even distances along a shortest path. -/


/- Diameter split for the traceability conjecture. -/



/-! Bridges and complementary distance parities. -/


/-! Equality in the cardinal bound for a side of a cut. -/


/-! End-layer saturation on a geodesic of length five. -/

open SimpleGraph
open _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow (low_unique)
open _root_.Wow189Traceability.Geodesic.M025.Wow189FiveFar (low_far_neighbor)
open _root_.Wow189Traceability.Geodesic.M028.Wow189EvenSpheres (sphere_two_four_card_le)
open _root_.Wow189Traceability.Geodesic.M030.Wow189ThinLayer (two_le_internal_sphere eccentric_low_deficit)
open _root_.Wow189Traceability.Geodesic.M031.Wow189FarLayer (far_layer_internal_degree near_layer_size far_layer_size)


open SimpleGraph
namespace Wow189PathContacts

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private def Insertable (G : SimpleGraph V) (x : V) (p : List V) : Prop :=
  ∃ q : List V, q.Perm (x :: p) ∧ q.IsChain G.Adj

private def Blocked (G : SimpleGraph V) (x a b : V) : Prop :=
  G.Adj a b ∧ ¬ (G.Adj x a ∧ G.Adj x b)

private theorem internal_slot (x a : V) (t : List V) (ch : (a :: t).IsChain G.Adj) :
    (a :: t).IsChain (Blocked G x) ∨
      ∃ r : List V, r.Perm (x :: t) ∧ (a :: r).IsChain G.Adj := by
  induction t generalizing a with
  | nil => exact Or.inl (by simp)
  | cons b t ih =>
    obtain ⟨ab, tail⟩ := List.isChain_cons_cons.mp ch
    by_cases pair : G.Adj x a ∧ G.Adj x b
    · exact Or.inr ⟨x :: b :: t, .refl _, List.isChain_cons_cons.mpr
        ⟨pair.1.symm, List.isChain_cons_cons.mpr ⟨pair.2, tail⟩⟩⟩
    rcases ih b tail with good | ⟨r, perm, chain⟩
    · exact Or.inl (List.isChain_cons_cons.mpr ⟨⟨ab, pair⟩, good⟩)
    · exact Or.inr ⟨b :: r, (perm.cons b).trans (List.Perm.swap _ _ _),
        List.isChain_cons_cons.mpr ⟨ab, chain⟩⟩

private theorem at_two (h : G.Connected) {x a b : V} (xa : G.Adj x a)
    (ab : G.Adj a b) (xb : ¬ G.Adj x b) (ne : x ≠ b) : G.dist x b = 2 := by
  have tri := h.dist_triangle (u := x) (v := a) (w := b)
  rw [dist_eq_one_iff_adj.mpr xa, dist_eq_one_iff_adj.mpr ab] at tri
  have pos : G.dist x b ≠ 0 := fun e => ne (h.dist_eq_zero_iff.mp e)
  have one : G.dist x b ≠ 1 := fun eq => xb (dist_eq_one_iff_adj.mp eq)
  omega

private def contacts (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (p : List V) :=
  p.countP (fun a => decide (G.Adj x a))

private noncomputable def seconds (G : SimpleGraph V) (x : V) (p : List V) :=
  p.countP (fun a => decide (G.dist x a = 2))

private theorem weak_count (h : G.Connected) (x : V) (p : List V)
    (miss : x ∉ p) (bl : p.IsChain (Blocked G x))
    (last : ∀ b ∈ p.getLast?, ¬ G.Adj x b) : contacts G x p ≤ seconds G x p := by
  match p with
  | [] => simp [contacts, seconds]
  | [a] =>
    have ha := last a (by simp)
    simp [contacts, seconds, ha, List.countP_cons]
  | a :: b :: t =>
    obtain ⟨⟨ab, pair⟩, tail⟩ := List.isChain_cons_cons.mp bl
    have last' : ∀ w ∈ (b :: t).getLast?, ¬ G.Adj x w := by simpa using last
    have miss' : x ∉ b :: t := fun hx => miss (List.mem_cons_of_mem _ hx)
    by_cases xa : G.Adj x a
    · have xb : ¬ G.Adj x b := fun e => pair ⟨xa,e⟩
      have d := at_two h xa ab xb (fun e => miss' (by simp [e]))
      have last'' : ∀ w ∈ t.getLast?, ¬ G.Adj x w := by
        cases t with
        | nil => simp
        | cons c t => simpa using last'
      have smaller := weak_count h x t (fun hx => miss' (List.mem_cons_of_mem _ hx))
        (List.isChain_cons.mp tail).2 last''
      simp only [contacts, seconds, List.countP_cons] at *
      simp [xa, xb, d] <;> omega
    · have smaller := weak_count h x (b :: t) miss' tail last'
      simpa +arith [contacts, seconds, List.countP_cons, xa] using
        (Nat.le_trans smaller (Nat.le_add_right _ (if G.dist x a = 2 then 1 else 0)))
termination_by p.length

private theorem strict_count (h : G.Connected) (x a : V) (t : List V)
    (miss : x ∉ a :: t) (bl : (a :: t).IsChain (Blocked G x))
    (first : ¬ G.Adj x a) (last : ∀ b ∈ (a :: t).getLast?, ¬ G.Adj x b)
    (hit : ∃ b ∈ a :: t, G.Adj x b) : contacts G x (a :: t) < seconds G x (a :: t) := by
  induction t generalizing a with
  | nil => simpa [first] using hit
  | cons b t ih =>
    obtain ⟨⟨ab, _⟩, tail⟩ := List.isChain_cons_cons.mp bl
    have last' : ∀ w ∈ (b :: t).getLast?, ¬ G.Adj x w := by simpa using last
    have miss' : x ∉ b :: t := fun hx => miss (List.mem_cons_of_mem _ hx)
    have lhs : contacts G x (a :: b :: t) = contacts G x (b :: t) := by
      simp [contacts, List.countP_cons, first]
    rw [lhs]
    by_cases xb : G.Adj x b
    · have d := at_two h xb ab.symm first (fun eq => miss (by simp [eq]))
      have smaller := weak_count h x (b :: t) miss' tail last'
      have rhs : seconds G x (a :: b :: t) = seconds G x (b :: t) + 1 := by
        simp [seconds, List.countP_cons, d]
      omega
    · have hit' : ∃ w ∈ b :: t, G.Adj x w := by
        obtain ⟨w, hw, xw⟩ := hit
        exact ⟨w, (List.mem_cons.mp hw).resolve_left (fun e => first (e ▸ xw)), xw⟩
      have smaller := ih b miss' tail xb last' hit'
      have rhs : seconds G x (b :: t) ≤ seconds G x (a :: b :: t) := by
        simp [seconds, List.countP_cons]
      omega

private theorem local_count (h : G.Connected) (x : V) (p : List V)
    (miss : x ∉ p) (ch : p.IsChain G.Adj) (ni : ¬ Insertable G x p)
    (hit : ∃ b ∈ p, G.Adj x b) : contacts G x p < seconds G x p := by
  cases p with
  | nil => simp at hit
  | cons a t =>
    have first : ¬ G.Adj x a := fun xa => ni
      ⟨x :: a :: t, .refl _, List.isChain_cons_cons.mpr ⟨xa,ch⟩⟩
    have last : ∀ b ∈ (a :: t).getLast?, ¬ G.Adj x b := by
      intro b hb xb
      apply ni
      refine ⟨(a :: t) ++ [x], ?_, List.isChain_append.mpr ⟨ch, by simp, ?_⟩⟩
      · exact List.perm_append_singleton _ _
      · intro c hc d hd
        have e : c = b := Option.mem_unique hc hb
        have ed : d = x := by simpa [eq_comm] using hd
        exact e ▸ ed ▸ xb.symm
    rcases internal_slot x a t ch with bl | ⟨r, perm, chain⟩
    · exact strict_count h x a t miss bl first last hit
    · exact False.elim (ni ⟨a :: r, (perm.cons a).trans (List.Perm.swap _ _ _), chain⟩)

/-- A simple path can absorb an omitted vertex if it meets at least as many
of its neighbors as vertices in its second sphere and contains a neighbor. -/
private theorem insert_of_contact_count (h : G.Connected) (x : V) (p : List V)
    (nd : p.Nodup) (ch : p.IsChain G.Adj) (miss : x ∉ p)
    (hit : ∃ a ∈ p, G.Adj x a)
    (bound : (p.toFinset.filter (fun a => G.dist x a = 2)).card ≤
      (p.toFinset.filter (fun a => G.Adj x a)).card) :
    ∃ q : List V, q.Perm (x :: p) ∧ q.IsChain G.Adj := by
  by_contra ni
  have lt := local_count h x p miss ch ni hit
  have cnt (P : V → Prop) [DecidablePred P] :
      p.countP (fun a => decide (P a)) = (p.toFinset.filter P).card := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nd.filter _),
      List.toFinset_filter]
    simp
  unfold contacts seconds at lt
  rw [cnt, cnt] at lt
  exact (Nat.not_lt_of_ge bound) lt

/-- Under the even-distance bound, any omitted vertex of degree at least
the second-smallest degree can be absorbed if all its neighbors lie on the path. -/
private theorem insert_high_isolated (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (x : V) (p : List V) (nd : p.Nodup) (ch : p.IsChain G.Adj) (miss : x ∉ p)
    (inside : ∀ a, G.Adj x a → a ∈ p) (high : G.secondSmallestDegree ≤ G.degree x) :
    ∃ q : List V, q.Perm (x :: p) ∧ q.IsChain G.Adj := by
  obtain ⟨a, xa⟩ := h.preconnected.exists_adj_of_nontrivial x
  apply insert_of_contact_count h x p nd ch miss ⟨a, inside a xa, xa⟩
  have alln : p.toFinset.filter (fun a => G.Adj x a) = G.neighborFinset x := by
    ext w
    simpa using inside w
  rw [alln, G.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
    ((_root_.Wow189Traceability.Geodesic.M004.EvenDistanceBounds.sphere_two_card_le G hs x).trans high)

/-- If a simple path has independent complement and contains every vertex of degree
below the second-smallest degree, then `G` has a Hamiltonian path. -/
theorem traceable_of_independent_high_exterior (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (p : List V) (nd : p.Nodup) (ch : p.IsChain G.Adj)
    (indep : ∀ x ∉ p, ∀ y ∉ p, ¬ G.Adj x y)
    (high : ∀ x ∉ p, G.secondSmallestDegree ≤ G.degree x) :
    ∃ a b : V, ∃ w : G.Walk a b, w.IsHamiltonian := by
  classical
  by_cases cover : ∀ x : V, x ∈ p
  · have ne : p ≠ [] := fun e => by simpa [e] using cover (Classical.arbitrary V)
    refine ⟨_, _, Walk.ofSupport p ne ch, ?_⟩
    intro x
    rw [Walk.support_ofSupport]
    exact le_antisymm (List.nodup_iff_count_le_one.mp nd x)
      (List.count_pos_iff.mpr (cover x))
  push_neg at cover
  obtain ⟨x,hx⟩ := cover
  obtain ⟨q,perm,cq⟩ := insert_high_isolated h hs x p nd ch hx
    (fun a xa => Classical.byContradiction (fun ha => indep x hx a ha xa)) (high x hx)
  have ndq := perm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hx, nd⟩)
  have mono {a : V} (ha : a ∈ p) : a ∈ q :=
    perm.mem_iff.mpr (List.mem_cons_of_mem x ha)
  exact traceable_of_independent_high_exterior h hs q ndq cq
    (fun a ha b hb => indep a (fun e => ha (mono e)) b (fun e => hb (mono e)))
    (fun a ha => high a (fun e => ha (mono e)))
termination_by Fintype.card V - p.length
decreasing_by
  have lim := List.Nodup.length_le_card ndq
  have grow := perm.length_eq
  simp only [List.length_cons] at grow
  omega

end Wow189PathContacts


/-! Degree bounds from the distance profiles of witnesses to a five-edge geodesic. -/


/- Degree bounds from the distance profiles of witnesses to a five-edge geodesic. -/


/-! Endpoint restrictions for a tight second sphere. -/


/-! High vertices at distance at least three. -/

end Wow189Traceability.Case25
