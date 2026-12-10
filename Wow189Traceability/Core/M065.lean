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
public import Wow189Traceability.Core.M063
public import Wow189Traceability.Core.M064

@[expose] public section

namespace Wow189Traceability.Core.M065

/-! Even-distance reservations at a full set of exterior contacts. -/

namespace ExteriorGateReservations

open SimpleGraph Finset
open _root_.Wow189Traceability.Core.M004.WrittenOnTheWallII.GraphConjecture189
open _root_.Wow189Traceability.Core.M012.WrittenOnTheWallII.GraphConjecture189

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- At saturation, a gate cannot see a path vertex outside the gates and
their flanks. This includes the endpoint and every second successor. -/
theorem saturated_positions (G : SimpleGraph α) {a b r : α}
    (p : G.Walk a b) (hp : p.IsPath) (out : r ∉ p.support) (I : Finset ℕ)
    (room : ∀ i ∈ I, 2 ≤ i ∧ i+2 ≤ p.length)
    (apart : ∀ i ∈ I, ∀ j ∈ I, i < j → i+4 ≤ j)
    (ports : ∀ n ≤ p.length, G.Adj r (p.getVert n) ↔ n ∈ I)
    (cap : G.distEven r ≤ 2*I.card+1) :
    ∀ n ≤ p.length, n ∉ I → (∀ i ∈ I, n ≠ i-1 ∧ n ≠ i+1) →
    ∀ j ∈ I, ¬G.Adj (p.getVert j) (p.getVert n) := by
  classical
  let L := I.image (fun i => i-1)
  let R := I.image (fun i => i+1)
  let F := L ∪ R
  have memF {n} : n ∈ F ↔ ∃ i ∈ I, n=i-1 ∨ n=i+1 := by
    simp [F,L,R,eq_comm,exists_or,and_or_left]
  have spaced {i j} (hi : i ∈ I) (hj : j ∈ I) : i=j ∨ i+4 ≤ j ∨ j+4 ≤ i := by
    rcases lt_trichotomy i j with h | e | h
    · exact Or.inr (Or.inl (apart _ hi _ hj h))
    · exact Or.inl e
    · exact Or.inr (Or.inr (apart _ hj _ hi h))
  have sz : F.card = 2*I.card := by
    have ds : Disjoint L R := Finset.disjoint_left.mpr (by
      intro n hl hr
      obtain ⟨i,hi,e⟩ := mem_image.mp hl
      obtain ⟨j,hj,e'⟩ := mem_image.mp hr
      have := spaced hi hj
      have := (room _ hi).1
      change i-1=n at e
      change j+1=n at e'
      omega)
    have il : Set.InjOn (fun i : ℕ => i-1) I := by
      intro i hi j hj e
      have := (room _ hi).1
      have := (room _ hj).1
      dsimp at e
      omega
    have ir : Set.InjOn (fun i : ℕ => i+1) I := fun _ _ _ _ e => Nat.add_right_cancel e
    simp only [F,card_union_of_disjoint ds,L,R,card_image_of_injOn il,card_image_of_injOn ir]
    omega
  have fd {n} (hn : n ∈ F) :
      n ≤ p.length ∧ n ∉ I ∧ Even (G.dist r (p.getVert n)) := by
    obtain ⟨i,hi,eq⟩ := memF.mp hn
    have rm := room i hi
    have le : n ≤ p.length := by omega
    have ni : n ∉ I := fun hn => by have := spaced hi hn; omega
    have ri := (ports i (by omega)).2 hi
    have edge : G.Adj (p.getVert i) (p.getVert n) := by
      rcases eq with rfl | rfl
      · simpa [show i-1+1=i by omega] using (p.adj_getVert_succ (i := i-1) (by omega)).symm
      · exact p.adj_getVert_succ (by omega)
    exact ⟨le,ni,even_of_two_step_nonedge G ri edge (fun e => out (e ▸ p.getVert_mem_support n))
      (fun e => ni ((ports _ le).1 e))⟩
  let V := F.image p.getVert
  have inj : Set.InjOn p.getVert F := fun _ hk _ hl => path_getVert_inj G hp (fd hk).1 (fd hl).1
  have vc : V.card = 2*I.card := (card_image_of_injOn inj).trans sz
  have fresh : r ∉ V := by
    intro hr
    obtain ⟨n,_,e⟩ := mem_image.mp hr
    exact out (e ▸ p.getVert_mem_support n)
  let E := univ.filter (fun t => Even (G.dist r t))
  have sub : insert r V ⊆ E := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [E]
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(fd hn).2.2⟩
  have eq : insert r V = E := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem fresh,vc]
    exact cap)
  intro n le non miss j hj edge
  have rj := (ports j (by have := room j hj; omega)).2 hj
  have ev := even_of_two_step_nonedge G rj edge (fun e => out (e ▸ p.getVert_mem_support n))
    (fun e => non ((ports n le).1 e))
  have hit : p.getVert n ∈ insert r V := eq.symm ▸ mem_filter.mpr ⟨mem_univ _,ev⟩
  rcases mem_insert.mp hit with h | hit
  · exact out (h ▸ p.getVert_mem_support n)
  obtain ⟨k,hk,e⟩ := mem_image.mp hit
  have same := path_getVert_inj G hp (fd hk).1 le e
  obtain ⟨i,hi,opt⟩ := memF.mp hk
  have := miss i hi
  omega

/-- For each gate reserve a distinct even witness for every gate. The
remaining path vertices have to fit into the remaining even budgets. -/
theorem reserve_at_every_gate (G : SimpleGraph α) {a b r : α}
    (p : G.Walk a b) (hp : p.IsPath) (out : r ∉ p.support) (I : Finset ℕ)
    (room : ∀ i ∈ I, 2 ≤ i ∧ i+2 ≤ p.length)
    (apart : ∀ i ∈ I, ∀ j ∈ I, i < j → i+4 ≤ j)
    (ports : ∀ n ≤ p.length, G.Adj r (p.getVert n) ↔ n ∈ I)
    (cap : ∀ v, G.distEven v ≤ 2*I.card+1)
    (cover : ∀ v ∈ p.support, ¬Even (G.dist r v) → v ∉ I.image p.getVert →
      ∃ j ∈ I, Even (G.dist (p.getVert j) v)) :
    p.length+1 ≤ 4*I.card + I.card*I.card ∧ ∀ j ∈ I, ¬G.Adj a (p.getVert j) := by
  classical
  have spaced {i j} (hi : i ∈ I) (hj : j ∈ I) : i=j ∨ i+4 ≤ j ∨ j+4 ≤ i := by
    rcases lt_trichotomy i j with h | e | h
    · exact Or.inr (Or.inl (apart _ hi _ hj h))
    · exact Or.inl e
    · exact Or.inr (Or.inr (apart _ hj _ hi h))
  have forbid := saturated_positions G p hp out I room apart ports (cap r)
  have blocked {i j} (hi : i ∈ I) (hj : j ∈ I) :
      ¬G.Adj (p.getVert j) (p.getVert (i+2)) := by
    apply forbid _ (room _ hi).2 _ _ _ hj
    · intro h; have := spaced hi h; omega
    · intro k hk; have := spaced hi hk; have := room k hk; omega
  have port {i} (hi : i ∈ I) := (ports i (by have := room i hi; omega)).2 hi
  have flank {i} (hi : i ∈ I) : Even (G.dist r (p.getVert (i+1))) := by
    have rm := room i hi
    apply even_of_two_step_nonedge G (port hi) (p.adj_getVert_succ (by omega))
      (fun e => out (e ▸ p.getVert_mem_support _))
    intro edge
    have := spaced hi ((ports _ (by omega)).1 edge)
    omega
  let E := (univ.filter fun v => Even (G.dist r v)).erase r
  let S := I.image p.getVert
  let B := I.image (fun i => p.getVert (i+2))
  let K := E ∪ S ∪ B
  let W := fun j => (p.support.toFinset \ K).filter fun z => Even (G.dist (p.getVert j) z)
  have boundW (j) (hj : j ∈ I) : (W j).card ≤ I.card := by
    let idx := fun i => if i ≠ j ∧ ¬G.Adj (p.getVert j) (p.getVert i) then i
      else if ¬G.Adj (p.getVert j) (p.getVert (i+1)) then i+1 else i+2
    have bounds (i) : i ≤ idx i ∧ idx i ≤ i+2 := by dsimp [idx]; split <;> (try split) <;> omega
    have datum {i} (hi : i ∈ I) : idx i ≠ j ∧ p.getVert (idx i) ∈ K ∧
        Even (G.dist (p.getVert j) (p.getVert (idx i))) := by
      have rm := room i hi
      have rj := room j hj
      have sp := spaced hi hj
      have vert {k} (hk : k ≤ p.length) (ne : j ≠ k) : p.getVert j ≠ p.getVert k :=
        fun e => ne (path_getVert_inj G hp (by omega) hk e)
      have toE {v} (ev : Even (G.dist r v)) (onp : v ∈ p.support) : v ∈ K :=
        mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨fun e => out (e ▸ onp),
          mem_filter.mpr ⟨mem_univ _,ev⟩⟩))
      dsimp only [idx]
      split
      next h =>
        refine ⟨h.1,mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hi)),?_⟩
        exact even_of_two_step_nonedge G (port hj).symm (port hi) (vert (by omega) h.1.symm) h.2
      next h =>
        split
        next nf =>
          have ji : G.Adj (p.getVert j) (p.getVert i) := by
            by_cases e : i=j
            · subst i; exact (nf (p.adj_getVert_succ (by omega))).elim
            · exact Classical.byContradiction fun no => h ⟨e,no⟩
          exact ⟨by omega,toE (flank hi) (p.getVert_mem_support _),
            even_of_two_step_nonedge G ji (p.adj_getVert_succ (by omega)) (vert (by omega) (by omega)) nf⟩
        next yes =>
          exact ⟨by omega,mem_union_right _ (mem_image_of_mem (fun i => p.getVert (i+2)) hi),
            even_of_two_step_nonedge G (Classical.not_not.mp yes) (p.adj_getVert_succ (by omega))
              (vert (by omega) (by omega)) (blocked hi hj)⟩
    let A := I.image (fun i => p.getVert (idx i))
    have inj : Set.InjOn (fun i => p.getVert (idx i)) I := by
      intro i hi l hl e
      have bi := bounds i
      have bl := bounds l
      have ri := room i hi
      have rl := room l hl
      have := path_getVert_inj G hp (by omega : idx i ≤ p.length) (by omega : idx l ≤ p.length) e
      have := spaced hi hl
      omega
    have dis : Disjoint A (W j) := Finset.disjoint_left.mpr (by
      intro z hz hw
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (mem_sdiff.mp (mem_filter.mp hw).1).2 (datum hi).2.1)
    have fresh : p.getVert j ∉ A ∪ W j := by
      intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨i,hi,e⟩ := mem_image.mp h
        have := room i hi
        have := bounds i
        have := room j hj
        exact (datum hi).1 (path_getVert_inj G hp (by omega) (by omega) e)
      · exact (mem_sdiff.mp (mem_filter.mp h).1).2
          (mem_union_left _ (mem_union_right _ (mem_image_of_mem p.getVert hj)))
    have sub : insert (p.getVert j) (A ∪ W j) ⊆ univ.filter (fun z => Even (G.dist (p.getVert j) z)) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · simp
      rcases mem_union.mp hz with hz | hz
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
        exact mem_filter.mpr ⟨mem_univ _,(datum hi).2.2⟩
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    have cnt := card_le_card sub
    rw [card_insert_of_notMem fresh,card_union_of_disjoint dis,show A.card = I.card from card_image_of_injOn inj] at cnt
    change I.card+(W j).card+1 ≤ G.distEven (p.getVert j) at cnt
    have := cap (p.getVert j)
    omega
  have sub : p.support.toFinset ⊆ K ∪ I.biUnion W := by
    intro v hv
    by_cases hit : v ∈ K
    · exact mem_union_left _ hit
    have onp := List.mem_toFinset.mp hv
    have odd : ¬Even (G.dist r v) := fun ev => hit (mem_union_left _ (mem_union_left _
      (mem_erase.mpr ⟨fun e => out (e ▸ onp),mem_filter.mpr ⟨mem_univ _,ev⟩⟩)))
    obtain ⟨j,hj,ev⟩ := cover v onp odd (fun mem => hit (mem_union_left _ (mem_union_right _ mem)))
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,hit⟩,ev⟩⟩)
  have es : E.card ≤ 2*I.card := by
    have self : r ∈ univ.filter (fun v => Even (G.dist r v)) := by simp
    have := cap r
    change (univ.filter fun v => Even (G.dist r v)).card ≤ _ at this
    simp only [E,card_erase_of_mem self]
    omega
  have sc : S.card ≤ I.card := card_image_le
  have bc : B.card ≤ I.card := card_image_le
  have ks := card_union_le E S
  have ks' := card_union_le (E ∪ S) B
  have ker : K.card ≤ 4*I.card := by dsimp [K]; omega
  have sum := Finset.sum_le_sum boundW
  simp only [sum_const,nsmul_eq_mul] at sum
  have ub := card_biUnion_le (s := I) (t := W)
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  rw [List.toFinset_card_of_nodup hp.support_nodup,Walk.length_support] at cnt
  refine ⟨cnt.trans (Nat.add_le_add ker (ub.trans sum)),?_⟩
  intro j hj edge
  have bad := forbid 0 (Nat.zero_le _) (by intro h; have := room _ h; omega)
    (by intro i hi; have := room i hi; omega) j hj
  exact bad (by simpa using edge.symm)

end ExteriorGateReservations

#print axioms ExteriorGateReservations.reserve_at_every_gate
