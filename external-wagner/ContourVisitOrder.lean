import ContourProjection

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm SimpleGraph

/-- A fixed dart strictly increases the visit index of every later dart. -/
theorem contourVisit_strict_of_fixed {D : Type} {m : Nat}
    (rank : D ≃ Fin m) (pair : Perm D) {d e : D}
    (fix : pair d = d) (lt : rank d < rank e) :
    contourVisit rank pair d < contourVisit rank pair e := by
  classical
  unfold contourVisit
  apply Nat.add_lt_add_left
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
  · intro j h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at h ⊢
    exact ⟨h.1,h.2.trans lt⟩
  · intro h
    have right : rank d ∈ (fixedRanks rank pair).filter (· < rank e) := by
      simp [fix,lt]
    rw [← h] at right
    simpa using right

/-- A dart that leaves the contour at the same vertex contributes no extra
visit between its rank and the next rank. A fixed dart contributes exactly one. -/
theorem contourVisit_next {D : Type} {m : Nat} (rank : D ≃ Fin m)
    (pair : Perm D) [DecidableEq D] {d e : D} (next : (rank e).val = (rank d).val + 1) :
    contourVisit rank pair e =
      contourVisit rank pair d + (if pair d = d then 1 else 0) := by
  classical
  let before := (fixedRanks rank pair).filter (· < rank d)
  let after := (fixedRanks rank pair).filter (· < rank e)
  change 1 + after.card = 1 + before.card + _
  have ltOrEq (j : Fin m) : j < rank e ↔ j < rank d ∨ j = rank d := by
    change j.val < (rank e).val ↔ j.val < (rank d).val ∨ j = rank d
    rw [Fin.ext_iff]
    omega
  by_cases fixed : pair d = d
  · have eq : after = insert (rank d) before := by
      ext j
      simp only [after,before,Finset.mem_filter,mem_fixedRanks,Finset.mem_insert,ltOrEq]
      constructor
      · rintro ⟨h,lt | rfl⟩
        · exact Or.inr ⟨h,lt⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨h,lt⟩)
        · exact ⟨by simpa using fixed,Or.inr rfl⟩
        · exact ⟨h,Or.inl lt⟩
    rw [eq,Finset.card_insert_of_notMem (by simp [before]),if_pos fixed,Nat.add_assoc]
  · have eq : after = before := by
      ext j
      simp only [after,before,Finset.mem_filter,mem_fixedRanks,ltOrEq]
      constructor
      · rintro ⟨h,lt | rfl⟩
        · exact ⟨h,lt⟩
        · exact (fixed (by simpa using h)).elim
      · rintro ⟨h,lt⟩
        exact ⟨h,Or.inl lt⟩
    simp [eq,fixed]

/-- Every dart collapsed to a single visit has the same tail. This allows
contour slots to be represented by one vertex at each compressed index. -/
theorem contour_tail_unique {V : Type} {G : SimpleGraph V} {m : Nat}
    (rank : G.Dart ≃ Fin m) (σ pair : Perm G.Dart)
    (succRank : ∀ d, (rank (σ d)).val = ((rank d).val + 1) % m)
    (holdTail : ∀ d : G.Dart, pair d ≠ d → (σ d).fst = d.fst)
    (a b : G.Dart) (same : contourVisit rank pair a = contourVisit rank pair b) :
    a.fst = b.fst := by
  classical
  have ascend (d e : G.Dart) (le : rank d ≤ rank e)
      (equal : contourVisit rank pair d = contourVisit rank pair e) : d.fst = e.fst := by
    have aux (k : Nat) : ∀ (d e : G.Dart), rank d ≤ rank e →
        (rank e).val - (rank d).val = k →
        contourVisit rank pair d = contourVisit rank pair e → d.fst = e.fst := by
      induction k with
      | zero =>
        intro d e le bound _
        have val : (rank d).val = (rank e).val := by
          change (rank d).val ≤ (rank e).val at le
          omega
        exact congrArg (fun z : G.Dart => z.fst) (rank.injective (Fin.ext val))
      | succ k ih =>
        intro d e le hk equal
        have less : rank d < rank e := by
          change (rank d).val < (rank e).val
          omega
        have nextLt : (rank d).val + 1 < m := Nat.lt_of_le_of_lt less (rank e).isLt
        have next : (rank (σ d)).val = (rank d).val + 1 := by
          rw [succRank,Nat.mod_eq_of_lt nextLt]
        have move : pair d ≠ d := fun h =>
          (Nat.ne_of_lt (contourVisit_strict_of_fixed rank pair h less)) equal
        have step := contourVisit_next rank pair next
        rw [if_neg move,Nat.add_zero] at step
        exact (holdTail d move).symm.trans (ih (σ d) e (by change (rank (σ d)).val ≤ _; omega)
          (by omega) (step.trans equal))
    exact aux _ d e le rfl equal
  rcases le_total (rank a) (rank b) with h | h
  · exact ascend a b h same
  · exact (ascend b a h same.symm).symm

#print axioms contourVisit_next
#print axioms contour_tail_unique
end K5Audit.Local.ExternalWagner
