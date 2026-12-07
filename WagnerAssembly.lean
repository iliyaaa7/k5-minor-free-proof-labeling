import RepairIteration

namespace K5Audit.Local.WagnerRepair

open Target

/-- The planarity model recognizes the supplied crossing-free two-page
drawings on up to eight vertices, with isolated ambient vertices allowed. -/
def EightVertexBookPlanarity (P : BagPlanarity) : Prop :=
  ∀ {n : Nat} (H : SimpleGraph (Fin n)) (S : Fin n → Prop) (e : Fin 8 ↪ Fin n)
    (edge : Fin 8 → Fin 8 → Bool) (rank : Fin 8 → Fin 8) (page : Fin 8 → Fin 8 → Bool),
    (∀ v, S v → v ∈ Set.range e) →
    (∀ u v, H.Adj (e u) (e v) → edge u v = true) →
    (∀ ⦃u v⦄, H.Adj u v → S u ∧ S v) →
    Function.Injective rank → NoCrossing edge rank page → P H S

theorem finite_planarity_of_books {P : BagPlanarity} (books : EightVertexBookPlanarity P) :
    FiniteWagnerPlanarity P where
  cutCycle := by
    intro n H S e a b vertices cycle bound support
    have build (o : Fin 8) (aligned : ∀ u v, H.Adj (e (rotateVertex o u)) (e (rotateVertex o v)) →
          deleteEdge (rotateVertex o 0) (rotateVertex o 1) (rotateVertex o u) (rotateVertex o v) = true) :
        P H S := by
      let f : Fin 8 ↪ Fin n := ⟨e ∘ rotateVertex o,e.injective.comp (rotate_bijective o).1⟩
      refine books H S f (deleteEdge 0 1) cycleDeletionRank cycleDeletionPage ?_ ?_ support
        cycleDeletionRank_injective cycleDeletion_noncrossing
      · intro x hx
        obtain ⟨i,eq⟩ := vertices x hx
        obtain ⟨j,rot⟩ := (rotate_bijective o).2 i
        exact ⟨j,(congrArg e rot).trans eq⟩
      · intro u v h
        simpa only [rotate_delete] using aligned u v h
    rcases cycle_rotation a b cycle with ⟨first,last⟩ | ⟨first,last⟩
    · apply build a
      intro u v h
      simpa only [first,last] using bound _ _ h
    · apply build b
      intro u v h
      have swap : ∀ a b u v : Fin 8, deleteEdge b a u v = deleteEdge a b u v := by
        intro a b u v
        simp only [deleteEdge,sameEdge,Bool.or_comm,Bool.and_comm]
      simpa only [first,last,swap b a] using bound _ _ h
  twoChords := by
    intro n H S e a b vertices edges support
    exact books H S e _ id _ vertices edges support (fun _ _ h => h)
      (twoChords_noncrossing (chordStart a) (chordEnd a) (chordStart b) (chordEnd b))
  newPiece := by
    intro n H S e i vertices edges support
    exact books H S e _ id _ (fun v m => by
      obtain ⟨u,_,h⟩ := vertices v m
      exact ⟨u,h⟩) edges support (fun _ _ h => h) (pieces_noncrossing i)

/-- The structural normalization no longer needs a separate existence
assumption. It follows from Wagner's clique-sum certificate and the
listed properties of the chosen planar model. -/
theorem logarithmicK5PLS_of_wagner_and_plane_model (P : BagPlanarity)
    (restrict : PlanarityRestriction P)
    (source : WagnerSourceExistence P)
    (books : EightVertexBookPlanarity P)
    (gluing : PlanarGlueLaws P)
    (unfolding : ∀ {n : Nat} (H : SimpleGraph (Fin n)) (S : Fin n → Prop),
      P H S → ContourPlanarity H S) : logarithmicK5PLS :=
  logarithmicK5PLS_of_plane_model P gluing
    (sane_of_wagner_source P restrict (finite_planarity_of_books books) source) unfolding

#print axioms finite_planarity_of_books
#print axioms logarithmicK5PLS_of_wagner_and_plane_model
end K5Audit.Local.WagnerRepair
