import ContourPlacements
import ContourSpanningTree

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm SimpleGraph LeanPool.K5MinorFreeChoosability

/-- The ranks of the darts whose edges were contracted. -/
noncomputable def fixedRanks {D : Type} {m : Nat}
    (rank : D ≃ Fin m) (pair : Perm D) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun z => pair (rank.symm z) = rank.symm z)

@[simp] theorem mem_fixedRanks {D : Type} {m : Nat}
    (rank : D ≃ Fin m) (pair : Perm D) (z : Fin m) :
    z ∈ fixedRanks rank pair ↔ pair (rank.symm z) = rank.symm z := by
  classical
  simp [fixedRanks]

/-- Compress a linear dart order to its contour visits. Passing a tree dart
starts the next visit. The final visit duplicates the start of the cyclic tour. -/
noncomputable def contourVisit {D : Type} {m : Nat}
    (rank : D ≃ Fin m) (pair : Perm D) (d : D) : Nat :=
  1 + ((fixedRanks rank pair).filter (· < rank d)).card

theorem contourVisit_mono {D : Type} {m : Nat}
    (rank : D ≃ Fin m) (pair : Perm D) {d e : D} (le : rank d ≤ rank e) :
    contourVisit rank pair d ≤ contourVisit rank pair e := by
  classical
  unfold contourVisit
  apply Nat.add_le_add_left
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
  exact ⟨hz.1,hz.2.trans_le le⟩

/-- A monotone compression preserves noncrossing of the remaining chords.
The tour must assign each compressed position to the tail that owns it. -/
noncomputable def contourChords_of_numbered_darts
    {V : Type} [Fintype V] {G : SimpleGraph V} (T : TourTree V)
    {m : Nat} (rank : G.Dart ≃ Fin m) (pair : Perm G.Dart)
    (pairReversed : ∀ d : G.Dart, d.snd ∉ T.children d.fst →
      d.fst ∉ T.children d.snd → pair d = d.symm)
    (ownership : ∀ d : G.Dart, contourVisit rank pair d ∈ T.slots d.fst)
    (noCross : ∀ a b c d : G.Dart, rank a < rank b → rank b < rank c → rank c < rank d →
      pair a = c → pair b = d → False) : ContourChords G T := by
  classical
  let position (u v : V) := if h : G.Adj u v then contourVisit rank pair ⟨(u,v),h⟩ else 0
  have posOf (d : G.Dart) : position d.fst d.snd = contourVisit rank pair d := by
    rcases d with ⟨⟨u,v⟩,h⟩
    simp [position,h]
  have position_order {a b : G.Dart}
      (greater : position a.fst a.snd < position b.fst b.snd) : rank a < rank b := by
    by_contra! h
    have le := contourVisit_mono rank pair h
    rw [posOf,posOf] at greater
    exact (Nat.not_le_of_lt greater) le
  refine ⟨position,?_,?_⟩
  · intro v u adj _ _
    let d : G.Dart := ⟨(v,u),adj⟩
    change position d.fst d.snd ∈ T.slots d.fst
    rw [posOf]
    exact ownership d
  · rintro i j k l ⟨ij,jk,kl,⟨u,v,uv,notUV,notVU,hi,hk⟩,⟨w,z,wz,notWZ,notZW,hj,hl⟩⟩
    let a : G.Dart := ⟨(u,v),uv⟩
    let b : G.Dart := ⟨(w,z),wz⟩
    have ab : rank a < rank b := position_order (hi.symm ▸ hj.symm ▸ ij)
    have bc : rank b < rank a.symm := position_order (hj.symm ▸ hk.symm ▸ jk)
    have cd : rank a.symm < rank b.symm := position_order (hk.symm ▸ hl.symm ▸ kl)
    exact noCross a b a.symm b.symm ab bc cd
      (pairReversed a notUV notVU) (pairReversed b notWZ notZW)

/-- Only the construction of the ordered tree contour and the ownership of
its visits are required once the contraction has been linearly numbered. -/
noncomputable def draw_of_numbered_darts {V : Type} [Fintype V] {G : SimpleGraph V}
    (T : TourTree V) {m : Nat} (rank : G.Dart ≃ Fin m) (pair : Perm G.Dart)
    (treeEdge : ∀ v u, u ∈ T.children v → G.Adj v u)
    (pairReversed : ∀ d : G.Dart, d.snd ∉ T.children d.fst →
      d.fst ∉ T.children d.snd → pair d = d.symm)
    (ownership : ∀ d : G.Dart, contourVisit rank pair d ∈ T.slots d.fst)
    (noCross : ∀ a b c d : G.Dart, rank a < rank b → rank b < rank c → rank c < rank d →
      pair a = c → pair b = d → False) : DrawnTour G :=
  (contourChords_of_numbered_darts T rank pair pairReversed ownership noCross).toDrawnTour treeEdge

#print axioms draw_of_numbered_darts
end K5Audit.Local.ExternalWagner
