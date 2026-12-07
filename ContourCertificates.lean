import PacketDonation
import TourCompleteness

namespace K5Audit.Local
open Target

/-- The copies seen at an endpoint, using the common rank orientation
to read the packet and putting this endpoint's visit first. -/
def endpointCopies {V : Type} (rank : V → Nat) (copies : V → V → EdgeCopies)
    (v u : V) : List VisitEdge :=
  if rank v < rank u then (copies v u).list else (copies u v).list.map Prod.swap

/-- Compile honest contour data into short certificates for the executable
verifier. The view may use any ordering of the actual neighbors. -/
theorem rankedTourVerifier_certificates_of_contour {V : Type} [DecidableEq V]
    (neighbors : V → Finset V) (rank order : V → Nat) (size : Nat)
    (rankInj : Function.Injective rank) (orderInj : Function.Injective order)
    (reciprocal : ∀ v u, u ∈ neighbors v → v ≠ u ∧ v ∈ neighbors u)
    (cap : ∀ v, (PacketDonation.assigned neighbors order v).card ≤ 5)
    (marks : V → TourMark) (slots : V → List Nat) (copies : V → V → EdgeCopies)
    (isolated : V → PathLabel)
    (recover : ∀ v (xs : List V), xs.Nodup → (∀ u, u ∈ xs ↔ u ∈ neighbors v) →
      recoverTour size (rank v) (marks v) (xs.map (fun u => (rank u,marks u))) = some (slots v))
    (fit : ∀ v x, x ∈ tourFields (PacketDonation.label neighbors rank order copies marks isolated v) →
      x ≤ 2*size+1)
    (range : ∀ v i, i ∈ slots v → 0 < i ∧ i ≤ 2*size-1)
    (adj : Nat → Nat → Prop) (I : Nat → Nat × Nat)
    (P : PathChecks (2*size-1) adj I)
    (intervalBounds : ∀ i, 0 < i → i ≤ 2*size-1 → (I i).1 < i ∧ i < (I i).2)
    (data : Nat → PathLabel) (intervalEq : ∀ i, (data i).interval = I i)
    (extrema : ∀ i j, adj i j → adj i (data i).least ∧ adj i (data i).greatest ∧
      (data i).least ≤ j ∧ j ≤ (data i).greatest)
    (faithful : ∀ v u, u ∈ neighbors v → ∀ e ∈ endpointCopies rank copies v u,
      e.1.1 ∈ slots v ∧ e.1.2 = data e.1.1 ∧ e.2.2 = data e.2.1)
    (completeView : ∀ v i, i ∈ slots v → ∀ j, adj i j ↔
      ∃ u ∈ neighbors v, ∃ e ∈ endpointCopies rank copies v u, e.1.1 = i ∧ e.2.1 = j)
    (isolatedLabel : ∀ v i, i ∈ slots v → (∀ j, ¬ adj i j) → isolated v = data i) :
    ∃ code : V → Bits, ∀ v,
      (code v).length ≤ 590 * (Nat.log2 (size+1) + 1) ∧
      ∀ xs : List V, xs.Nodup → (∀ u, u ∈ xs ↔ u ∈ neighbors v) →
      rankedTourVerifier size (rank v) (code v) (xs.map (fun u => (rank u,code u))) = true := by
  let certificate := PacketDonation.label neighbors rank order copies marks isolated
  let code v := encodeTourLabel (certificate v)
  have fits v : (certificate v).packets.length ≤ 5 :=
    PacketDonation.cap neighbors rank order copies marks isolated v (cap v)
  refine ⟨code,fun v => ⟨encodeTourLabel_length _ size (fits v) (fit v),?_⟩⟩
  intro xs nodup trueN
  let view := xs.map (fun u => (rank u,certificate u))
  let edges := xs.flatMap (endpointCopies rank copies v)
  have source (u : V) (mem : u ∈ xs) : v ≠ u ∧ u ∈ neighbors v ∧ v ∈ neighbors u := by
    have h := (trueN u).mp mem
    obtain ⟨ne,other⟩ := reciprocal v u h
    exact ⟨ne,h,other⟩
  have compiled : collectTourEdges (rank v) (certificate v) view = some edges :=
    PacketDonation.collect_on_neighbors neighbors rank order copies marks isolated rankInj orderInj v xs source
  have edge_origin (e : VisitEdge) (mem : e ∈ edges) :
      e.1.1 ∈ slots v ∧ e.1.2 = data e.1.1 ∧ e.2.2 = data e.2.1 := by
    obtain ⟨u,um,hm⟩ := List.mem_flatMap.mp mem
    exact faithful v u ((trueN u).mp um) e hm
  have portView (i : Nat) (slot : i ∈ slots v) (j : Nat) (c : PathLabel) :
      (j,c) ∈ (visitLinks edges i).map Prod.snd ↔ adj i j ∧ c = data j := by
    constructor
    · intro entry
      obtain ⟨e,em,eq⟩ := List.mem_map.mp entry
      have actual : e ∈ edges ∧ e.1.1 = i := by simpa [visitLinks] using em
      obtain ⟨u,um,hm⟩ := List.mem_flatMap.mp actual.1
      have jEq := congrArg Prod.fst eq
      have codeEq := congrArg Prod.snd eq
      exact ⟨(completeView v i slot j).mpr ⟨u,(trueN u).mp um,e,hm,actual.2,jEq⟩,
        codeEq.symm.trans ((edge_origin e actual.1).2.2.trans (congrArg data jEq))⟩
    · rintro ⟨he,rfl⟩
      obtain ⟨u,um,e,hm,ii,jj⟩ := (completeView v i slot j).mp he
      have actual : e ∈ edges := List.mem_flatMap.mpr ⟨u,(trueN u).mpr um,hm⟩
      exact List.mem_map.mpr ⟨e,by simp [visitLinks,actual,ii],
        Prod.ext jj ((edge_origin e actual).2.2.trans (congrArg data jj))⟩
  have decoded : recoverTour size (rank v) (certificate v).mark
      (view.map (fun p => (p.1,p.2.mark))) = some (slots v) := by
    simpa only [view,List.map_map,Function.comp_def] using recover v xs nodup trueN
  have check := rankedTourVerifier_accepts_contour size (rank v) P intervalBounds data intervalEq extrema
    (certificate v) view (slots v) edges (fits v) (fun p pm => by
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp pm
      exact fits u) decoded compiled (fun e em => ⟨(edge_origin e em).1,(edge_origin e em).2.1⟩)
    (range v) (fun i im empty => isolatedLabel v i im (fun j e => by
      have h := (portView i im j (data j)).mpr ⟨e,rfl⟩
      simp [empty] at h)) portView
  simpa only [code,view,List.map_map,Function.comp_def] using check

#print axioms rankedTourVerifier_certificates_of_contour
end K5Audit.Local
