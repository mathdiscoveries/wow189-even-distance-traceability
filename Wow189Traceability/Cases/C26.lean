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

namespace Wow189Traceability.Case26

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
/-! Degree bounds from the distance profiles of witnesses to a five-edge geodesic. -/


/- Degree bounds from the distance profiles of witnesses to a five-edge geodesic. -/


namespace Wow189OddCycle
open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two triangle-free edges at a common vertex allow at most one neighbor
of the first endpoint to miss a high-degree second endpoint. -/
private theorem transfer_contact (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {a b c d w : V} (ba : G.Adj b a) (bc : G.Adj b c)
    (abare : ∀ t, G.Adj a t → ¬ G.Adj b t)
    (cbare : ∀ t, G.Adj c t → ¬ G.Adj b t)
    (ad : G.Adj a d) (cd : ¬ G.Adj c d)
    (aw : G.Adj a w) (dw : d ≠ w) (high : G.secondSmallestDegree ≤ G.degree c) :
    G.Adj c w := by
  classical
  by_contra cw
  let E := Finset.univ.filter (fun t => Even (G.dist b t))
  have member {u t : V} (bu : G.Adj b u) (ut : G.Adj u t) (bt : ¬ G.Adj b t) : t ∈ E := by
    have tri := h.dist_triangle (u := b) (v := u) (w := t)
    rw [dist_eq_one_iff_adj.mpr bu, dist_eq_one_iff_adj.mpr ut] at tri
    have ne : G.dist b t ≠ 1 := fun eq => bt (dist_eq_one_iff_adj.mp eq)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.even_iff).mpr (by omega)⟩
  have sub : insert d (insert w (G.neighborFinset c)) ⊆ E := by
    apply Finset.insert_subset (member ba ad (abare _ ad))
    apply Finset.insert_subset (member ba aw (abare _ aw))
    intro t ht
    have ct := (G.mem_neighborFinset _ _).mp ht
    exact member bc ct (cbare _ ct)
  have bound := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem (by simpa [dw] using cd),
      Finset.card_insert_of_notMem (by simpa using cw), G.card_neighborFinset_eq_degree] at bound
  have cap := (Finset.le_max' _ _ (Finset.mem_image_of_mem G.distEven (Finset.mem_univ b))).trans hs
  change E.card ≤ _ at cap
  omega

/-- An edge whose endpoints have no common neighbor. -/
def Bare (G : SimpleGraph V) (a b : V) : Prop :=
  G.Adj a b ∧ ∀ w, G.Adj a w → ¬ G.Adj b w

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
private theorem bare_symm {a b : V} (e : Bare G a b) : Bare G b a :=
  ⟨e.1.symm, fun w hw ha => e.2 w ha hw⟩

/-- If an outside contact disappears along a sequence of two-step moves,
the first missed vertex has degree below the second-smallest degree. -/
private theorem blocker (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    (x : ℤ → V) (edge : ∀ i, Bare G (x i) (x (i+1)))
    (chord : ∀ i, ¬ G.Adj (x i) (x (i+3)))
    {w : V} (outside : ∀ i, x i ≠ w) (start : G.Adj (x 0) w)
    (k : ℕ) (stop : ¬ G.Adj (x (2*(k:ℤ))) w) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ G.degree (x (2*(j:ℤ))) < G.secondSmallestDegree := by
  induction k with
  | zero => exact (stop (by simpa using start)).elim
  | succ k ih =>
    by_cases hit : G.Adj (x (2*(k:ℤ))) w
    · refine ⟨k+1, by omega, le_rfl, ?_⟩
      by_contra! high
      let i : ℤ := 2*k
      have prev := edge (i-1)
      have next := edge (i+1)
      have long := chord (i-1)
      have hv : i - 1 + 1 = i := by omega
      have ht : i - 1 + 3 = i+1+1 := by omega
      rw [hv] at prev
      rw [ht] at long
      have heq : 2*((k+1:ℕ):ℤ) = i+1+1 := by dsimp [i]; omega
      rw [heq] at high stop
      exact stop (transfer_contact h hs (edge i).1.symm next.1 (edge i).2
        (bare_symm next).2 prev.1.symm (fun e => long e.symm) hit (outside _) high)
    · obtain ⟨j,hj,le,low⟩ := ih hit
      exact ⟨j,hj,by omega,low⟩

/-- A simple odd cycle with triangle-free edges and no three-step chords
contains every vertex of a connected graph satisfying the even-distance bound. -/
theorem bare_odd_cycle_spans (h : G.Connected)
    (hs : (Finset.univ.image G.distEven).max' (by simp) ≤ 1 + G.secondSmallestDegree)
    {k : ℕ} (x : ℤ → V)
    (per : ∀ i, x (i + (2*(k:ℤ)+1)) = x i)
    (inj : ∀ i j : ℤ, i < j → j < i + (2*(k:ℤ)+1) → x i ≠ x j)
    (edge : ∀ i, Bare G (x i) (x (i+1)))
    (chord : ∀ i, ¬ G.Adj (x i) (x (i+3))) :
    Function.Surjective x := by
  have closed {u w : V} (uw : G.Adj u w) (uOn : ∃ r, x r = u) : ∃ r, x r = w := by
    obtain ⟨r,rfl⟩ := uOn
    by_contra! outside
    let n : ℤ := 2*k+1
    have turn : x (r+n) = x r := per r
    have fwd (i : ℤ) : Bare G (x (r+i)) (x (r+(i+1))) := by
      simpa only [add_assoc] using edge (r+i)
    have fc (i : ℤ) : ¬ G.Adj (x (r+i)) (x (r+(i+3))) := by
      simpa only [add_assoc] using chord (r+i)
    have back (i : ℤ) : Bare G (x (r+n-i)) (x (r+n-(i+1))) := by
      have e := bare_symm (edge (r+n-(i+1)))
      rwa [show r+n-(i+1)+1 = r+n-i by omega] at e
    have bc (i : ℤ) : ¬ G.Adj (x (r+n-i)) (x (r+n-(i+3))) := by
      have e := chord (r+n-(i+3))
      rw [show r+n-(i+3)+3 = r+n-i by omega] at e
      exact fun t => e t.symm
    have last := edge (r+2*(k:ℤ))
    rw [show r+2*(k:ℤ)+1 = r+n by dsimp [n]; omega, turn] at last
    obtain ⟨a,ha,hak,alow⟩ := blocker h hs (fun i => x (r+i)) fwd fc
      (fun i => outside _) (by simpa using uw) k (fun e => last.2 w e uw)
    have endEq : r+n-2*(k:ℤ) = r+1 := by dsimp [n]; omega
    obtain ⟨b,hb,hbk,blow⟩ := blocker h hs (fun i => x (r+n-i)) back bc
      (fun i => outside _) (by simpa [turn] using uw) k
      (by rw [endEq]; exact (edge r).2 w uw)
    have same := _root_.Wow189Traceability.Geodesic.M024.Wow189FiveLow.low_unique alow blow
    change x (r+2*(a:ℤ)) = x (r+n-2*(b:ℤ)) at same
    dsimp [n] at same
    rcases lt_trichotomy (r+2*(a:ℤ)) (r+(2*(k:ℤ)+1)-2*(b:ℤ)) with lt | eq | gt
    · exact inj _ _ lt (by omega) same
    · omega
    · exact inj _ _ gt (by omega) same.symm
  have walk {u v : V} (p : G.Walk u v) : (∃ i, x i = u) → ∃ i, x i = v := by
    induction p with
    | nil => exact id
    | cons e p ih => exact fun hu => ih (closed e hu)
  intro v
  exact walk (h.preconnected (x 0) v).some ⟨0,rfl⟩

end Wow189OddCycle


/-! Endpoint restrictions for a tight second sphere. -/


/-! High vertices at distance at least three. -/

end Wow189Traceability.Case26
