import TourCodec
import OuterplanarCompleteness

namespace K5Audit.Local

/-- Supply the path-stage information to the executable checker for one
original vertex. The edge packets may be retrieved in any neighbor order. -/
theorem rankedTourVerifier_accepts_contour {adj : Nat → Nat → Prop} {I : Nat → Nat × Nat}
    (size id : Nat) (P : PathChecks (2*size-1) adj I)
    (ranges : ∀ u, 0 < u → u ≤ 2*size-1 → (I u).1 < u ∧ u < (I u).2)
    (data : Nat → PathLabel) (intervalEq : ∀ u, (data u).interval = I u)
    (extrema : ∀ u v, adj u v →
      adj u (data u).least ∧ adj u (data u).greatest ∧
        (data u).least ≤ v ∧ v ≤ (data u).greatest)
    (own : TourLabel) (neighbors : List (Nat × TourLabel)) (slots : List Nat)
    (incident : List VisitEdge)
    (cap : own.packets.length ≤ 5) (neighborCap : ∀ p ∈ neighbors, p.2.packets.length ≤ 5)
    (rec : recoverTour size id own.mark (neighbors.map (fun p => (p.1,p.2.mark))) = some slots)
    (collect : collectTourEdges id own neighbors = some incident)
    (belongs : ∀ e ∈ incident, e.1.1 ∈ slots ∧ e.1.2 = data e.1.1)
    (range : ∀ i ∈ slots, 0 < i ∧ i ≤ 2*size-1)
    (isolated : ∀ i ∈ slots, visitLinks incident i = [] → own.isolated = data i)
    (view : ∀ i ∈ slots, ∀ j c,
      (j,c) ∈ (visitLinks incident i).map Prod.snd ↔ adj i j ∧ c = data j) :
    rankedTourVerifier size id (encodeTourLabel own)
      (neighbors.map (fun p => (p.1,encodeTourLabel p.2))) = true := by
  rw [rankedTourVerifier_on_encoded size id own neighbors cap neighborCap]
  have inSlots : incident.all (fun e => slots.contains e.1.1) = true := by
    apply List.all_eq_true.mpr
    intro e mem
    simpa using (belongs e mem).1
  have checkSlots : slots.all (visitOK (2*size-1) own.isolated incident) = true := by
    apply List.all_eq_true.mpr
    intro i im
    have ownCode (e : VisitEdge) (em : e ∈ visitLinks incident i) : e.1.2 = data i := by
      have h : e ∈ incident ∧ e.1.1 = i := by simpa [visitLinks] using em
      exact (belongs e h.1).2.trans (congrArg data h.2)
    have localLabel : visitLabel own.isolated (visitLinks incident i) = data i := by
      cases run : visitLinks incident i with
      | nil => exact isolated i im run
      | cons e es =>
        exact ownCode e (by rw [run]; simp)
    have localOK := pathVertexCheck_complete P ranges data intervalEq extrema i
      (range i im).1 (range i im).2 _ (view i im)
    simp only [visitOK,localLabel,localOK,Bool.and_true]
    exact List.all_eq_true.mpr (fun e em => decide_eq_true_eq.mpr (ownCode e em))
  simp only [rankedTourCheck,gt_iff_lt,if_neg (Nat.not_lt.mpr cap),rec,collect,pure,bind,Option.bind,Option.getD_some,inSlots,checkSlots,Bool.and_self]

#print axioms rankedTourVerifier_accepts_contour
end K5Audit.Local
