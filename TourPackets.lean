import TourVerifier
import OuterplanarVerifier

namespace K5Audit.Local
open Target

abbrev Visit := Nat × PathLabel
abbrev VisitEdge := Visit × Visit

/-- Every graph edge describes one lifted edge, or two for a traversal out
and back along a tree edge. Endpoints are stored in increasing rank order. -/
structure TourPacket where
  remote : Nat
  edge : VisitEdge
  returning : Option VisitEdge
  deriving DecidableEq

structure TourLabel where
  mark : TourMark
  isolated : PathLabel
  packets : List TourPacket
  deriving DecidableEq

def TourPacket.edges (p : TourPacket) : List VisitEdge := p.edge :: p.returning.toList

def packetFor (lo hi : Nat) (left right : TourLabel) : Option TourPacket :=
  match left.packets.filter (fun p => p.remote == hi) ++
        right.packets.filter (fun p => p.remote == lo) with
  | [p] => some p
  | _ => none

def resolvePackets (u v : Nat) (own other : TourLabel) : Option (List VisitEdge) :=
  if u < v then (packetFor u v own other).map TourPacket.edges
  else if v < u then (packetFor v u other own).map (fun p => p.edges.map Prod.swap)
  else none

theorem resolvePackets_swap (u v : Nat) (own other : TourLabel) :
    resolvePackets v u other own =
      (resolvePackets u v own other).map (List.map Prod.swap) := by
  by_cases lt : u < v
  · simp [resolvePackets,lt,show ¬ v < u by omega,Option.map_map,Function.comp_def]
  · by_cases gt : v < u
    · cases h : packetFor v u other own <;>
        simp [resolvePackets,lt,gt,h,List.map_map,Function.comp_def]
    · simp [resolvePackets,lt,gt]

theorem resolvePackets_nonempty {u v : Nat} {own other : TourLabel} {es : List VisitEdge}
    (h : resolvePackets u v own other = some es) : es ≠ [] := by
  unfold resolvePackets at h
  split at h
  · cases hp : packetFor u v own other <;> simp [hp] at h
    subst es
    simp [TourPacket.edges]
  · split at h
    · cases hp : packetFor v u other own <;> simp [hp] at h
      subst es
      simp [TourPacket.edges]
    · simp at h

def visitLinks (edges : List VisitEdge) (i : Nat) : List VisitEdge :=
  edges.filter (fun e => e.1.1 == i)

def visitLabel (noneLabel : PathLabel) (es : List VisitEdge) : PathLabel :=
  (es.head?.map (fun e => e.1.2)).getD noneLabel

def visitOK (length : Nat) (noneLabel : PathLabel) (edges : List VisitEdge) (i : Nat) : Bool :=
  let es := visitLinks edges i
  let own := visitLabel noneLabel es
  es.all (fun e => decide (e.1.2 = own)) &&
    pathVertexCheck length i own (es.map Prod.snd)

def collectTourEdges (id : Nat) (own : TourLabel) (neighbors : List (Nat × TourLabel)) :
    Option (List VisitEdge) :=
  (neighbors.mapM (fun p => resolvePackets id p.1 own p.2)).map List.flatten

theorem collectTourEdges_spec {id : Nat} {own : TourLabel} {neighbors : List (Nat × TourLabel)}
    {es : List VisitEdge} (h : collectTourEdges id own neighbors = some es) :
    (∀ p ∈ neighbors, ∃ ls, resolvePackets id p.1 own p.2 = some ls) ∧
    ∀ e, e ∈ es ↔ ∃ p ∈ neighbors, ∃ ls, resolvePackets id p.1 own p.2 = some ls ∧ e ∈ ls := by
  let resolve (p : Nat × TourLabel) := resolvePackets id p.1 own p.2
  have spec : ∃ groups, neighbors.mapM resolve = some groups ∧ groups.flatten = es := by
    unfold collectTourEdges at h
    change (neighbors.mapM resolve).map List.flatten = some es at h
    cases run : neighbors.mapM resolve with
    | none => simp [run] at h
    | some groups => exact ⟨groups,rfl,by simpa [run] using h⟩
  obtain ⟨groups,run,rfl⟩ := spec
  refine ⟨?_,?_⟩
  · intro p mem
    have all {L : List (Nat × TourLabel)} {R : List (List VisitEdge)}
        (r : L.mapM resolve = some R) : ∀ p ∈ L, ∃ ls, resolve p = some ls := by
      induction L generalizing R with
      | nil => simp
      | cons q tail ih =>
        intro p mem
        cases head : resolve q with
        | none => simp [List.mapM_cons,head,bind,Option.bind] at r
        | some first =>
          cases runTail : tail.mapM resolve with
          | none => simp [List.mapM_cons,head,runTail,bind,Option.bind] at r
          | some rest =>
            rcases List.mem_cons.mp mem with eq | hm
            · exact ⟨first,eq.symm ▸ head⟩
            · exact ih runTail p hm
    exact all run p mem
  · intro e
    rw [List.mem_flatten]
    constructor
    · rintro ⟨ls,mem,edge⟩
      obtain ⟨p,pm,found⟩ := (mapM_members _ _ _ run ls).mp mem
      exact ⟨p,pm,ls,found,edge⟩
    · rintro ⟨p,pm,ls,found,edge⟩
      exact ⟨ls,(mapM_members _ _ _ run ls).mpr ⟨p,pm,found⟩,edge⟩

/-- Typed entry point. The packet count is checked locally, regardless of
the degree of the vertex donating or reading the packet. -/
def rankedTourCheck (size id : Nat) (own : TourLabel)
    (neighbors : List (Nat × TourLabel)) : Bool :=
  (do
    if own.packets.length > 5 then none else pure ()
    let slots ← recoverTour size id own.mark (neighbors.map (fun (p : Nat × TourLabel) => (p.1,p.2.mark)))
    let es ← collectTourEdges id own neighbors
    return es.all (fun e => slots.contains e.1.1) &&
      slots.all (visitOK (2*size-1) own.isolated es)).getD false

theorem rankedTourCheck_spec {size id : Nat} {own : TourLabel}
    {neighbors : List (Nat × TourLabel)} (ok : rankedTourCheck size id own neighbors = true) :
    ∃ (slots : List Nat) (es : List VisitEdge),
      recoverTour size id own.mark (neighbors.map (fun (p : Nat × TourLabel) => (p.1,p.2.mark))) = some slots ∧
      collectTourEdges id own neighbors = some es ∧
      (∀ e ∈ es, e.1.1 ∈ slots) ∧
      ∀ i ∈ slots, visitOK (2*size-1) own.isolated es i = true := by
  by_cases big : 5 < own.packets.length
  · simp [rankedTourCheck,big,bind,Option.bind] at ok
  · cases rs : recoverTour size id own.mark (neighbors.map (fun (p : Nat × TourLabel) => (p.1,p.2.mark))) with
    | none => simp [rankedTourCheck,big,rs,pure,bind,Option.bind] at ok
    | some slots =>
      cases re : collectTourEdges id own neighbors with
      | none => simp [rankedTourCheck,big,rs,re,pure,bind,Option.bind] at ok
      | some es =>
        have yes : (es.all (fun e => slots.contains e.1.1) = true) ∧
            slots.all (visitOK (2*size-1) own.isolated es) = true := by
          simpa only [rankedTourCheck,gt_iff_lt,if_neg big,rs,re,pure,bind,Option.bind,
            Option.getD_some,Bool.and_eq_true_iff] using ok
        exact ⟨slots,es,rfl,rfl,fun e mem => by simpa using List.all_eq_true.mp yes.1 e mem,
          List.all_eq_true.mp yes.2⟩

#print axioms resolvePackets_swap
#print axioms collectTourEdges_spec
#print axioms rankedTourCheck_spec

end K5Audit.Local
