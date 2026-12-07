import ContourVisitOrder
import Mathlib.Order.Interval.Finset.Fin

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm SimpleGraph

/-- Each departure in the compressed contour comes from a distinct fixed
dart. Its visit number is its rank among just the fixed darts, plus one. -/
theorem fixed_visit_numbering {D : Type} {m : Nat}
    (rank : D ≃ Fin m) (pair : Perm D) :
    let F := fixedRanks rank pair
    ∀ i : Fin F.card,
      let d := rank.symm (F.orderIsoOfFin rfl i).val
      pair d = d ∧ contourVisit rank pair d = i.val + 1 := by
  classical
  intro F i d
  let e := F.orderIsoOfFin rfl
  have er : rank d = (e i).val := rank.apply_symm_apply _
  have mem : rank d ∈ F := er ▸ (e i).property
  have fix : pair d = d := by
    have := (mem_fixedRanks rank pair (rank d)).mp mem
    rwa [rank.symm_apply_apply] at this
  have count : (F.filter (· < rank d)).card = i.val := by
    rw [← Fin.card_Iio i]
    apply Finset.card_bij (fun j (h : j ∈ F.filter (· < rank d)) =>
      e.symm ⟨j,(Finset.mem_filter.mp h).1⟩)
    · intro j h
      rw [Finset.mem_Iio,← e.lt_iff_lt,e.apply_symm_apply]
      exact ((Finset.mem_filter.mp h).2).trans_eq er
    · intro j hj k hk eq
      exact congrArg Subtype.val (e.symm.injective eq)
    · intro j hj
      have jLt := Finset.mem_Iio.mp hj
      have lt : (e j).val < rank d := by
        rw [er]
        exact e.strictMono jLt
      exact ⟨(e j).val,Finset.mem_filter.mpr ⟨(e j).property,lt⟩,e.symm_apply_apply j⟩
  exact ⟨fix,by change 1 + (F.filter (· < rank d)).card = i.val+1; rw [count,Nat.add_comm]⟩

/-- The nonterminal visit indices are in bijection with the fixed darts. -/
theorem fixed_dart_at_visit {D : Type} {m : Nat}
    (rank : D ≃ Fin m) (pair : Perm D)
    {i : Nat} (start : 1 ≤ i) (stop : i ≤ (fixedRanks rank pair).card) :
    ∃! d : D, pair d = d ∧ contourVisit rank pair d = i := by
  classical
  let F := fixedRanks rank pair
  let j : Fin F.card := ⟨i-1,by dsimp [F]; omega⟩
  let d := rank.symm (F.orderIsoOfFin rfl j).val
  have h := fixed_visit_numbering rank pair j
  have index : j.val + 1 = i := by change i-1+1=i; omega
  have here : pair d = d ∧ contourVisit rank pair d = i := ⟨h.1,h.2.trans index⟩
  refine ⟨d,here,?_⟩
  intro e he
  by_contra neq
  have different : rank e ≠ rank d := fun h => neq (rank.injective h)
  rcases lt_or_gt_of_ne different with before | after
  · have less := contourVisit_strict_of_fixed rank pair he.1 before
    omega
  · have less := contourVisit_strict_of_fixed rank pair here.1 after
    omega

#print axioms fixed_dart_at_visit
end K5Audit.Local.ExternalWagner

namespace K5Audit.Local.ExternalWagner
open Equiv Equiv.Perm SimpleGraph

/-- The compressed indices describe an actual closed walk. Its nonterminal
transitions are indexed by the fixed darts without omission or repetition. -/
theorem exists_compressed_closed_walk {V : Type} {G : SimpleGraph V}
    {m : Nat} (rank : G.Dart ≃ Fin m) (σ pair : Perm G.Dart) (pos : 0 < m)
    (successor : ∀ d, (rank (σ d)).val = ((rank d).val + 1) % m)
    (stay : ∀ d : G.Dart, pair d ≠ d → (σ d).fst = d.fst)
    (leave : ∀ d : G.Dart, pair d = d → (σ d).fst = d.snd) :
    let k := (fixedRanks rank pair).card
    ∃ visit : Nat → V, visit 1 = visit (k+1) ∧
      (∀ d : G.Dart, visit (contourVisit rank pair d) = d.fst) ∧
      ∀ i, 1 ≤ i → i ≤ k → ∃! d : G.Dart, pair d = d ∧
        contourVisit rank pair d = i ∧ d.fst = visit i ∧ d.snd = visit (i+1) := by
  classical
  intro k
  let first := rank.symm ⟨0,pos⟩
  let last := rank.symm ⟨m-1,by omega⟩
  have rfirst : (rank first).val = 0 := by simp [first]
  have rlast : (rank last).val = m-1 := by simp [last]
  have turn : σ last = first := by
    apply rank.injective
    apply Fin.ext
    rw [successor,rlast,rfirst]
    have eq : m-1+1 = m := by omega
    rw [eq,Nat.mod_self]
  have fixedCap (d : G.Dart) : contourVisit rank pair d ≤ k+1 := by
    unfold contourVisit
    have := Finset.card_filter_le (fixedRanks rank pair) (· < rank d)
    dsimp [k]
    omega
  have lessIfFixed (d : G.Dart) (h : pair d = d) : contourVisit rank pair d ≤ k := by
    have less : ((fixedRanks rank pair).filter (· < rank d)).card < k := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _,fun eq => ?_⟩
      have m : rank d ∈ fixedRanks rank pair := by simp [h]
      have m' := eq.symm ▸ m
      simpa using m'
    change 1 + ((fixedRanks rank pair).filter (· < rank d)).card ≤ k
    omega
  have nonzero (d : G.Dart) : 1 ≤ contourVisit rank pair d := by
    unfold contourVisit; omega
  have firstAt : contourVisit rank pair first = 1 := by
    have h : (fixedRanks rank pair).filter (· < rank first) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have lt := (Finset.mem_filter.mp hj).2
      change j.val < (rank first).val at lt
      omega
    simp [contourVisit,h]
  let visit (i : Nat) : V :=
    if h : ∃ d : G.Dart, pair d = d ∧ contourVisit rank pair d = i
    then (Classical.choose h).fst else first.fst
  have ofFixed {d : G.Dart} (h : pair d = d) :
      visit (contourVisit rank pair d) = d.fst := by
    let i := contourVisit rank pair d
    have found : ∃ e : G.Dart, pair e = e ∧ contourVisit rank pair e = i := ⟨d,h,rfl⟩
    rw [show visit (contourVisit rank pair d) = (Classical.choose found).fst by simp [visit,i,found]]
    exact contour_tail_unique rank σ pair successor stay _ d (Classical.choose_spec found).2
  have ofFinal (d : G.Dart) (h : contourVisit rank pair d = k+1) : d.fst = first.fst := by
    have le : rank d ≤ rank last := by
      change (rank d).val ≤ (rank last).val
      have := (rank d).isLt
      omega
    have atLast := contourVisit_mono rank pair le
    have eq : contourVisit rank pair last = k+1 := by
      have := fixedCap last
      omega
    have terminal := contour_tail_unique rank σ pair successor stay _ _ (h.trans eq.symm)
    have notFixed : pair last ≠ last := fun h => by have := lessIfFixed last h; omega
    have tail := stay last notFixed
    rw [turn] at tail
    exact terminal.trans tail.symm
  have final : visit (k+1) = first.fst := by
    have h : ¬ ∃ d : G.Dart, pair d = d ∧ contourVisit rank pair d = k+1 := by
      rintro ⟨d,hd,hi⟩
      have := lessIfFixed d hd
      omega
    simp [visit,h]
  have every (d : G.Dart) : visit (contourVisit rank pair d) = d.fst := by
    by_cases stop : contourVisit rank pair d ≤ k
    · obtain ⟨e,⟨he,eq⟩,_⟩ := fixed_dart_at_visit rank pair (nonzero d) stop
      have same := contour_tail_unique rank σ pair successor stay e d eq
      rw [← eq,ofFixed he,same]
    · have eq : contourVisit rank pair d = k+1 := by
        have := fixedCap d
        omega
      rw [eq,final,ofFinal d eq]
  have target (d : G.Dart) (fix : pair d = d) :
      d.snd = visit (contourVisit rank pair d + 1) := by
    by_cases step : (rank d).val + 1 < m
    · have h : (rank (σ d)).val = (rank d).val + 1 := by
        rw [successor,Nat.mod_eq_of_lt step]
      have vstep := contourVisit_next rank pair h
      rw [if_pos fix] at vstep
      exact (leave d fix).symm.trans (by rw [← vstep,every])
    · have rankEq : (rank d).val = (rank last).val := by
        have := (rank d).isLt
        omega
      have eq : d = last := rank.injective (Fin.ext rankEq)
      have vi : contourVisit rank pair d = k := by
        let F := fixedRanks rank pair
        have mem : rank d ∈ F := by simp [F,fix]
        have before : F.filter (· < rank d) = F.erase (rank d) := by
          ext i
          simp only [Finset.mem_filter,Finset.mem_erase]
          constructor
          · rintro ⟨hi,hlt⟩
            exact ⟨ne_of_lt hlt,hi⟩
          · rintro ⟨hne,hi⟩
            refine ⟨hi,?_⟩
            have valNe : i.val ≠ (rank d).val := fun e => hne (Fin.ext e)
            change i.val < (rank d).val
            have := i.isLt
            omega
        change 1 + (F.filter (· < rank d)).card = F.card
        rw [before,Finset.card_erase_of_mem mem]
        have := Finset.card_pos.mpr ⟨rank d,mem⟩
        omega
      rw [vi,final,← turn,← eq,leave d fix]
  refine ⟨visit,?_,every,?_⟩
  · rw [final,← firstAt,every]
  · intro i start stop
    obtain ⟨d,⟨h,eq⟩,unique⟩ := fixed_dart_at_visit rank pair start stop
    refine ⟨d,⟨h,eq,?_,?_⟩,fun e he => unique e ⟨he.1,he.2.1⟩⟩
    · rw [← eq,every]
    · exact eq ▸ target d h

#print axioms exists_compressed_closed_walk
end K5Audit.Local.ExternalWagner
