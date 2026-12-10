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

@[expose] public section

namespace Wow189Traceability.Core.M035

/-! Shortest odd walks and neighborhoods on induced odd cycles. -/

namespace WrittenOnTheWallII.GraphConjecture189
open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M001.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189
variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

omit [Nontrivial α] in
/-- In a triangle-free graph, a high-degree target on an induced three-edge
path inherits the neighbors of the middle vertex two steps away, except for
the initial vertex of the path. -/
theorem transfer_neighbor_on_induced_arc (G : SimpleGraph α) [DecidableRel G.Adj]
    (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (ht : ∀ x y t, G.Adj x y → G.Adj y t → ¬ G.Adj x t)
    {a b c d w : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (had : ¬ G.Adj a d) (hwb : G.Adj w b) (hwa : w ≠ a)
    (hd : G.secondSmallestDegree ≤ G.degree d) : G.Adj w d := by
  classical
  let E := univ.filter fun v => Even (G.dist c v)
  have two {x y : α} (hcx : G.Adj c x) (hxy : G.Adj x y) : y ∈ E := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_cases e : c = y
    · simp [e]
    exact even_of_two_step_nonedge G hcx hxy e (ht _ _ _ hcx hxy)
  by_contra hwd
  have sub : insert w (insert a (G.neighborFinset d)) ⊆ E := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact two hbc.symm hwb.symm
    rcases mem_insert.mp hv with rfl | hv
    · exact two hbc.symm hab.symm
    · exact two hcd ((G.mem_neighborFinset _ _).mp hv)
  have hc := card_le_card sub
  rw [card_insert_of_notMem (by simp [hwa,mt Adj.symm hwd]),
    card_insert_of_notMem (by simp [mt Adj.symm had]),G.card_neighborFinset_eq_degree] at hc
  have he : E.card = G.distEven c := rfl
  have := hσ c
  omega

private def arcWalk {G : SimpleGraph α} (f : ℕ → α) (edge : ∀ i, G.Adj (f i) (f (i+1)))
    (i : ℕ) : (l : ℕ) → G.Walk (f i) (f (i+l))
  | 0 => .nil
  | l+1 => (arcWalk f edge i l).concat (edge (i+l))

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
private theorem arc_length {G : SimpleGraph α} (f : ℕ → α) (edge : ∀ i, G.Adj (f i) (f (i+1)))
    (i l : ℕ) : (arcWalk f edge i l).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [arcWalk,ih]

omit [Fintype α] [DecidableEq α] [Nontrivial α] in
/-- A shortest odd closed walk cannot repeat a vertex before it closes,
and it has no chord. The indices refer to its periodic traversal. -/
private theorem odd_arc_simple {G : SimpleGraph α} {n : ℕ} (hn : n % 2 = 1)
    (minimal : ∀ (v : α) (q : G.Walk v v), q.length % 2 = 1 → n ≤ q.length)
    (f : ℕ → α) (per : ∀ i, f (i+n) = f i) (edge : ∀ i, G.Adj (f i) (f (i+1)))
    (i d : ℕ) (hd : 0 < d) (hlt : d < n) :
    f i ≠ f (i+d) ∧ (1 < d → d+1 < n → ¬ G.Adj (f i) (f (i+d))) := by
  let left := arcWalk f edge i d
  let right := arcWalk f edge (i+d) (n-d)
  have stop : f (i+d+(n-d)) = f i := by rw [show i+d+(n-d) = i+n by omega,per]
  have lL : left.length = d := arc_length _ _ _ _
  have lR : right.length = n-d := arc_length _ _ _ _
  constructor
  · intro eq
    by_cases odd : d % 2 = 1
    · let q := left.copy rfl eq.symm
      have hl : q.length = d := by simpa [q] using lL
      have := minimal _ q (by omega)
      omega
    · let q := right.copy rfl (stop.trans eq)
      have hl : q.length = n-d := by simpa [q] using lR
      have := minimal _ q (by omega)
      omega
  · intro lo hi adj
    by_cases odd : d % 2 = 1
    · let q := (right.copy rfl stop).concat adj
      have hl : q.length = n-d+1 := by simp [q,lR]
      have := minimal _ q (by omega)
      omega
    · let q := left.concat adj.symm
      have hl : q.length = d+1 := by simp [q,lL]
      have := minimal _ q (by omega)
      omega

/-- When the second degree is at least three, the parity bound forces
every connected triangle-free graph to be bipartite. -/
theorem bipartite_of_triangle_free_of_three_le_second (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hσ : ∀ v, G.distEven v ≤ 1 + G.secondSmallestDegree)
    (ht : ∀ x y t, G.Adj x y → G.Adj y t → ¬ G.Adj x t)
    (hdeg : 3 ≤ G.secondSmallestDegree) :
    ∃ c : α → Bool, ∀ u v, G.Adj u v → c u ≠ c v := by
  classical
  obtain ⟨z,_,high,_⟩ := exists_min_vertex_and_secondSmallestDegree G
  by_contra hn
  let color := fun v => decide (G.dist z v % 2 = 0)
  have bad : ¬ ∀ u v, G.Adj u v → color u ≠ color v := fun H => hn ⟨color,H⟩
  push Not at bad
  obtain ⟨x,y,hxy,hcol⟩ := bad
  obtain ⟨qx,lx⟩ := (h z x).exists_walk_length_eq_dist
  obtain ⟨qy,ly⟩ := (h z y).exists_walk_length_eq_dist
  let loop := (qx.concat hxy).append qy.reverse
  have lopen : loop.length % 2 = 1 := by
    simp only [color,decide_eq_decide] at hcol
    simp [loop,lx,ly]
    omega
  let P := fun m : ℕ => ∃ (v : α) (q : G.Walk v v), q.length = m ∧ m % 2 = 1
  have ex : ∃ m, P m := ⟨loop.length,z,loop,rfl,lopen⟩
  let n := Nat.find ex
  obtain ⟨v,q,ql,odd⟩ := Nat.find_spec ex
  change q.length = n at ql
  change n % 2 = 1 at odd
  have pos : 0 < n := by omega
  have minimal (u : α) (w : G.Walk u u) (hw : w.length % 2 = 1) : n ≤ w.length :=
    Nat.find_min' ex (show P w.length from ⟨u,w,rfl,hw⟩)
  let g := fun i => q.getVert (i % n)
  have gper (i : ℕ) : g (i+n) = g i := by simp [g]
  have gedge (i : ℕ) : G.Adj (g i) (g (i+1)) := by
    have hi := Nat.mod_lt i pos
    have e := q.adj_getVert_succ (show i % n < q.length by omega)
    by_cases last : i % n + 1 = n
    · have zero : (i+1) % n = 0 := by rw [← Nat.mod_add_mod,last,Nat.mod_self]
      change G.Adj (q.getVert (i % n)) (q.getVert ((i+1) % n))
      rw [zero,Walk.getVert_zero]
      rw [last] at e
      have hstop : q.getVert n = v := ql ▸ q.getVert_length
      rwa [hstop] at e
    · have small : i % n + 1 < n := by omega
      have eq : (i+1) % n = i % n + 1 := by
        rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt small]
      simpa [g,eq] using e
  have start : ∃ k, ∀ i, 0 < i → i < n → g (k+i) ≠ z := by
    by_cases hz : ∃ k, g k = z
    · obtain ⟨k,hk⟩ := hz
      exact ⟨k,fun i hi hn eq => (odd_arc_simple odd minimal g gper gedge k i hi hn).1 (hk.trans eq.symm)⟩
    · exact ⟨0,fun i _ _ eq => hz ⟨0+i,eq⟩⟩
  obtain ⟨k,hk⟩ := start
  let f := fun i => g (k+i)
  have per (i : ℕ) : f (i+n) = f i := by simpa [f,Nat.add_assoc] using gper (k+i)
  have edge (i : ℕ) : G.Adj (f i) (f (i+1)) := by simpa [f,Nat.add_assoc] using gedge (k+i)
  have hiDeg (i : ℕ) (hi : 0 < i) (hn : i < n) : G.secondSmallestDegree ≤ G.degree (f i) :=
    high _ (hk i hi hn)
  have wrap : f n = f 0 := by simpa using per 0
  have five : 5 ≤ n := by
    by_contra! small
    have cases : n = 1 ∨ n = 3 := by omega
    rcases cases with one | three
    · exact (edge 0).ne (by simpa [one] using wrap.symm)
    · exact ht _ _ _ (edge 0) (edge 1) (by simpa [← three,wrap] using (edge 2).symm)
  have chord := fun i d (hd : 0 < d) (hn : d < n) => (odd_arc_simple odd minimal f per edge i d hd hn).2
  have pair (i : ℕ) (hi : i < n) (adj : G.Adj (f 2) (f i)) : i = 1 ∨ i = 3 := by
    by_contra! ne
    by_cases iz : i = 0
    · subst i
      exact chord 0 2 (by omega) (by omega) (by omega) (by omega) adj.symm
    by_cases it : i = 2
    · subst i
      exact adj.ne rfl
    have gap : 1 < i-2 := by omega
    exact chord 2 (i-2) (by omega) (by omega) gap (by omega) (by simpa [show 2+(i-2)=i by omega] using adj)
  have extra : ∃ w, G.Adj w (f 2) ∧ ∀ i < n, w ≠ f i := by
    by_contra! none
    have sub : G.neighborFinset (f 2) ⊆ {f 1,f 3} := by
      intro w hw
      have adj := (G.mem_neighborFinset _ _).mp hw
      obtain ⟨i,hi,rfl⟩ := none w adj.symm
      obtain rfl | rfl := pair i hi adj <;> simp
    have cnt := Finset.card_le_card sub
    have ub := Finset.card_insert_le (f 1) ({f 3} : Finset α)
    rw [G.card_neighborFinset_eq_degree] at cnt
    rw [Finset.card_singleton] at ub
    have := hiDeg 2 (by omega) (by omega)
    omega
  obtain ⟨w,hw,ext⟩ := extra
  have step (i : ℕ) (hi : 0 < i) (hbound : i < n) (has : G.Adj w (f i))
      (hd : G.secondSmallestDegree ≤ G.degree (f (i+2))) : G.Adj w (f (i+2)) := by
    have e : i-1+1 = i := by omega
    have a := edge (i-1)
    rw [e] at a
    have nd := chord (i-1) 3 (by omega) (by omega) (by omega) (by omega)
    rw [show i-1+3 = i+2 by omega] at nd
    exact transfer_neighbor_on_induced_arc G hσ ht a (edge i) (edge (i+1)) nd has
      (ext (i-1) (by omega)) hd
  have reach (j : ℕ) (hj : 2*j+2 < n) : G.Adj w (f (2*j+2)) := by
    induction j with
    | zero => exact hw
    | succ j ih =>
      have eq : 2*(j+1)+2 = (2*j+2)+2 := by omega
      rw [eq] at hj ⊢
      exact step _ (by omega) (by omega) (ih (by omega)) (hiDeg _ (by omega) hj)
  have atEnd : G.Adj w (f (n-1)) := by
    have eq : 2*((n-3)/2)+2 = n-1 := by omega
    simpa [eq] using reach ((n-3)/2) (by omega)
  have turn : f (n-1+2) = f 1 := by rw [show n-1+2 = 1+n by omega,per]
  have atOne := step (n-1) (by omega) (by omega) atEnd (by rw [turn]; exact hiDeg 1 (by omega) (by omega))
  rw [turn] at atOne
  exact ht _ _ _ atOne (edge 1) hw

end WrittenOnTheWallII.GraphConjecture189
