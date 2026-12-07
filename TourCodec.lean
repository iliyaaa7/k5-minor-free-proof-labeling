import TourReconstruction

namespace K5Audit.Local
open Target

private def encodeFields (xs : List Nat) : Bits :=
  xs.flatMap Codec.encode

private def parseFields : Nat → Bits → Option (List Nat × Bits)
  | 0, bs => some ([],bs)
  | k+1, bs => do
    let (x,tail) ← Codec.parse bs
    let (xs,last) ← parseFields k tail
    return (x::xs,last)

private theorem parseFields_encoded (xs : List Nat) (rest : Bits) :
    parseFields xs.length (encodeFields xs ++ rest) = some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    simp only [encodeFields,List.flatMap_cons,List.cons_append,List.length_cons,List.append_assoc,
      parseFields,Codec.parse_encode,bind,Option.bind,pure]
    rw [show parseFields t.length (t.flatMap Codec.encode ++ rest) = some (t,rest) from ih]

private def labelFields (l : PathLabel) : List Nat :=
  [l.lower,l.upper,l.least,l.greatest]

private def edgeFields (e : VisitEdge) : List Nat :=
  e.1.1 :: (labelFields e.1.2 ++ e.2.1 :: labelFields e.2.2)

private def parseVisitEdge (bs : Bits) : Option (VisitEdge × Bits) := do
  let ([i,lo,hi,a,b,j,lo',hi',a',b'],rest) ← parseFields 10 bs | none
  return (((i,⟨lo,hi,a,b⟩),(j,⟨lo',hi',a',b'⟩)),rest)

private theorem parseVisitEdge_encoded (e : VisitEdge) (tail : Bits) :
    parseVisitEdge (encodeFields (edgeFields e) ++ tail) = some (e,tail) := by
  rcases e with ⟨⟨i,⟨lo,hi,a,b⟩⟩,⟨j,⟨lo',hi',a',b'⟩⟩⟩
  have h : parseFields 10 (encodeFields [i,lo,hi,a,b,j,lo',hi',a',b'] ++ tail) =
      some ([i,lo,hi,a,b,j,lo',hi',a',b'],tail) :=
    parseFields_encoded [i,lo,hi,a,b,j,lo',hi',a',b'] tail
  simp [parseVisitEdge,edgeFields,labelFields,h,bind,Option.bind,pure]

private def encodePacket (p : TourPacket) : Bits :=
  encodeFields [p.remote,if p.returning.isSome then 1 else 0] ++
    encodeFields (edgeFields p.edge) ++
    (p.returning.toList.flatMap (fun e => encodeFields (edgeFields e)))

private def parsePacket (bs : Bits) : Option (TourPacket × Bits) := do
  let ([rank,flag],rest) ← parseFields 2 bs | none
  let (e,tail) ← parseVisitEdge rest
  if flag = 0 then some (⟨rank,e,none⟩,tail)
  else if flag = 1 then do
    let (f,last) ← parseVisitEdge tail
    return (⟨rank,e,some f⟩,last)
  else none

private theorem parsePacket_encoded (p : TourPacket) (tail : Bits) :
    parsePacket (encodePacket p ++ tail) = some (p,tail) := by
  rcases p with ⟨r,e,ret⟩
  cases ret with
  | none =>
    have pre : parseFields 2 (encodeFields [r,0] ++ (encodeFields (edgeFields e) ++ tail)) =
        some ([r,0],encodeFields (edgeFields e) ++ tail) := parseFields_encoded [r,0] (encodeFields (edgeFields e) ++ tail)
    simp [parsePacket,encodePacket,List.append_assoc,pre,parseVisitEdge_encoded,bind,Option.bind]
  | some f =>
    let rest := encodeFields (edgeFields e) ++ (encodeFields (edgeFields f) ++ tail)
    have pre : parseFields 2 (encodeFields [r,1] ++ rest) = some ([r,1],rest) :=
      parseFields_encoded [r,1] rest
    dsimp only [rest] at pre
    simp [parsePacket,encodePacket,List.append_assoc,pre,parseVisitEdge_encoded,bind,Option.bind,pure]

private def parsePackets : Nat → Bits → Option (List TourPacket × Bits)
  | 0, bs => some ([],bs)
  | k+1, bs => do
    let (p,tail) ← parsePacket bs
    let (ps,rest) ← parsePackets k tail
    return (p::ps,rest)

private theorem parsePackets_encoded (ps : List TourPacket) (tail : Bits) :
    parsePackets ps.length (ps.flatMap encodePacket ++ tail) = some (ps,tail) := by
  induction ps with
  | nil => rfl
  | cons head rest ih =>
    simp [parsePackets,parsePacket_encoded,List.append_assoc,ih,bind,Option.bind,pure]

private def header (c : TourLabel) : List Nat :=
  [c.mark.first,c.mark.last,c.mark.parent] ++ labelFields c.isolated ++ [c.packets.length]

def encodeTourLabel (c : TourLabel) : Bits :=
  encodeFields (header c) ++ c.packets.flatMap encodePacket

private def packetFields (p : TourPacket) : List Nat :=
  [p.remote,if p.returning.isSome then 1 else 0] ++ edgeFields p.edge ++
    p.returning.toList.flatMap edgeFields

def tourFields (c : TourLabel) : List Nat :=
  header c ++ c.packets.flatMap packetFields

def PathLabel.Fits (b : Nat) (p : PathLabel) : Prop :=
  ∀ x ∈ labelFields p, x ≤ b

def VisitEdgeFits (b : Nat) (e : VisitEdge) : Prop :=
  e.1.1 ≤ b ∧ e.1.2.Fits b ∧ e.2.1 ≤ b ∧ e.2.2.Fits b

theorem pathLabel_fits {b : Nat} {p : PathLabel} (l : p.lower ≤ b) (r : p.upper ≤ b)
    (a : p.least ≤ b) (z : p.greatest ≤ b) : p.Fits b := by
  intro x h
  simp only [labelFields,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> assumption

theorem tourFields_fit {c : TourLabel} {b : Nat} (positive : 0 < b)
    (mark : c.mark.first ≤ b ∧ c.mark.last ≤ b ∧ c.mark.parent ≤ b)
    (isolated : c.isolated.Fits b) (count : c.packets.length ≤ b)
    (packets : ∀ p ∈ c.packets, p.remote ≤ b ∧ ∀ e ∈ p.edges, VisitEdgeFits b e) :
    ∀ x ∈ tourFields c, x ≤ b := by
  have edge (e : VisitEdge) (ok : VisitEdgeFits b e) (x : Nat) (h : x ∈ edgeFields e) : x ≤ b := by
    simp only [edgeFields,List.mem_cons,List.mem_append] at h
    rcases h with rfl | h | rfl | h
    · exact ok.1
    · exact ok.2.1 x h
    · exact ok.2.2.1
    · exact ok.2.2.2 x h
  intro x h
  rw [tourFields,List.mem_append] at h
  rcases h with h | h
  · simp only [header,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with ((rfl | rfl | rfl) | h) | rfl
    · exact mark.1
    · exact mark.2.1
    · exact mark.2.2
    · exact isolated x h
    · exact count
  · obtain ⟨p,pm,hp⟩ := List.mem_flatMap.mp h
    obtain ⟨remote,body⟩ := packets p pm
    simp only [packetFields,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with ((rfl | rfl) | hp) | hp
    · exact remote
    · split <;> omega
    · exact edge p.edge (body p.edge (by simp [TourPacket.edges])) x hp
    · obtain ⟨e,em,he⟩ := List.mem_flatMap.mp hp
      exact edge e (body e (List.mem_cons_of_mem _ em)) x he

theorem encodeTourLabel_fields (c : TourLabel) :
    encodeTourLabel c = encodeFields (tourFields c) := by
  have packet (p : TourPacket) : encodePacket p = encodeFields (packetFields p) := by
    rcases p with ⟨r,e,ret⟩
    cases ret <;> simp [encodePacket,packetFields,encodeFields,List.append_assoc]
  have all (ps : List TourPacket) :
      ps.flatMap encodePacket = encodeFields (ps.flatMap packetFields) := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [packet,encodeFields] at ih ⊢
                      exact ih
  simp [encodeTourLabel,tourFields,encodeFields,all]

theorem encodeTourLabel_length (c : TourLabel) (size : Nat)
    (cap : c.packets.length ≤ 5) (valid : ∀ x ∈ tourFields c, x ≤ 2*size+1) :
    (encodeTourLabel c).length ≤ 590 * (Nat.log2 (size+1) + 1) := by
  have fieldCount (p : TourPacket) : (packetFields p).length ≤ 22 := by
    rcases p with ⟨r,e,ret⟩
    cases ret <;> simp [packetFields,edgeFields,labelFields]
  have packetsCount (ps : List TourPacket) : (ps.flatMap packetFields).length ≤ 22 * ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      have h := fieldCount p
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  have count : (tourFields c).length ≤ 118 := by
    have h := packetsCount c.packets
    simp only [tourFields,header,labelFields,List.length_append,List.length_cons,List.length_nil]
    omega
  let log := (size+1).log2
  have fieldBits (x : Nat) (bound : x ≤ 2*size+1) : (Codec.encode x).length ≤ 5 * (log+1) := by
    have logBound : x.log2 ≤ log+1 := by
      by_cases z : x = 0
      · simp [z]
      · have top : size+1 < 2 ^ (log+1) := Nat.lt_log2_self
        have xTop : x < 2 ^ ((log+1)+1) := by
          rw [Nat.pow_succ]
          omega
        have := (Nat.log2_lt z).mpr xTop
        omega
    have := Codec.length_encode x
    omega
  have bound (xs : List Nat) (fit : ∀ x ∈ xs, x ≤ 2*size+1) :
      (encodeFields xs).length ≤ xs.length * (5 * (log+1)) := by
    induction xs with
    | nil => simp [encodeFields]
    | cons x xs ih =>
      have h := fieldBits x (fit x (by simp))
      have t := ih (fun y m => fit y (by simp [m]))
      change ((Codec.encode x) ++ encodeFields xs).length ≤
        (xs.length+1) * (5 * (log+1))
      rw [List.length_append,Nat.add_mul,Nat.one_mul]
      exact Nat.add_le_add h t |>.trans_eq (Nat.add_comm _ _)
  rw [encodeTourLabel_fields]
  calc
    _ ≤ (tourFields c).length * (5 * (log+1)) := bound _ valid
    _ ≤ 118 * (5 * (log+1)) := Nat.mul_le_mul_right _ count
    _ = _ := by rw [← Nat.mul_assoc]

def decodeTourLabel (bs : Bits) : Option TourLabel := do
  let ([first,last,parent,lo,hi,a,b,count],rest) ← parseFields 8 bs | none
  if count > 5 then none else
    let (packets,tail) ← parsePackets count rest
    if tail.isEmpty then some ⟨⟨first,last,parent⟩,⟨lo,hi,a,b⟩,packets⟩ else none

theorem decodeTourLabel_encode (c : TourLabel) (bound : c.packets.length ≤ 5) :
    decodeTourLabel (encodeTourLabel c) = some c := by
  rcases c with ⟨⟨first,last,parent⟩,⟨lo,hi,a,b⟩,packets⟩
  let fields := [first,last,parent,lo,hi,a,b,packets.length]
  let rest := packets.flatMap encodePacket
  have pre : parseFields 8 (encodeFields fields ++ rest) = some (fields,rest) :=
    parseFields_encoded fields rest
  dsimp only [fields,rest] at pre
  have done := parsePackets_encoded packets []
  simp only [List.append_nil] at done
  simp [decodeTourLabel,encodeTourLabel,header,labelFields,pre,done,bind,Option.bind,
    show ¬ 5 < packets.length from Nat.not_lt.mpr bound]

def rankedTourVerifier : PlanarVerifier := fun size id own messages =>
  (do
    let data ← decodeTourLabel own
    let view ← messages.mapM (fun (p : Nat × Bits) => (decodeTourLabel p.2).map (fun c => (p.1,c)))
    return rankedTourCheck size id data view).getD false

theorem rankedTourVerifier_reconstruct {V : Type} (adj : V → V → Prop)
    (rank : V → Nat) (injective : Function.Injective rank)
    (root : V) (rootRank : rank root = 1)
    (symm : ∀ ⦃u v⦄, adj u v → adj v u)
    (size : Nat) (label : V → Bits) (view : V → List (Nat × Bits))
    (exactView : ∀ v p, p ∈ view v ↔ ∃ w, adj v w ∧ p = (rank w,label w))
    (ok : ∀ v, rankedTourVerifier size (rank v) (label v) (view v) = true) :
    Nonempty (TourLift adj (2*size-1)) := by
  let default : TourLabel := ⟨⟨0,0,0⟩,⟨0,0,0,0⟩,[]⟩
  let read (p : Nat × Bits) := (decodeTourLabel p.2).map (fun c => (p.1,c))
  let data v := (decodeTourLabel (label v)).getD default
  let typed v := ((view v).mapM read).getD []
  have well (v : V) : decodeTourLabel (label v) = some (data v) ∧
      (view v).mapM read = some (typed v) ∧
      rankedTourCheck size (rank v) (data v) (typed v) = true := by
    have e := ok v
    change ((decodeTourLabel (label v)).bind fun a => ((view v).mapM read).bind
      (fun b => some (rankedTourCheck size (rank v) a b))).getD false = true at e
    cases single : decodeTourLabel (label v) with
    | none => simp [single,Option.bind] at e
    | some first =>
      cases parsed : (view v).mapM read with
      | none => simp [single,parsed,Option.bind] at e
      | some all => simpa [data,typed,single,parsed,Option.bind] using e
  apply rankedTourCheck_reconstruct adj rank injective root rootRank @symm size data typed
  · intro v p
    rw [mapM_members _ _ _ (well v).2.1]
    constructor
    · rintro ⟨q,mem,res⟩
      obtain ⟨w,edge,rfl⟩ := (exactView v q).mp mem
      exact ⟨w,edge,(by simpa [read,(well w).1] using res.symm)⟩
    · rintro ⟨w,edge,rfl⟩
      exact ⟨(rank w,label w),(exactView v _).mpr ⟨w,edge,rfl⟩,by simp [read,(well w).1]⟩
  · exact fun v => (well v).2.2

theorem rankedTourVerifier_on_encoded (size id : Nat) (own : TourLabel)
    (neighbors : List (Nat × TourLabel))
    (cap : own.packets.length ≤ 5) (other : ∀ p ∈ neighbors, p.2.packets.length ≤ 5) :
    rankedTourVerifier size id (encodeTourLabel own)
      (neighbors.map (fun p => (p.1,encodeTourLabel p.2))) = rankedTourCheck size id own neighbors := by
  have parseNeighbors (xs : List (Nat × TourLabel)) (fit : ∀ p ∈ xs, p.2.packets.length ≤ 5) :
      (xs.map (fun p => (p.1,encodeTourLabel p.2))).mapM
        (fun p => (decodeTourLabel p.2).map (fun c => (p.1,c))) = some xs := by
    induction xs with
    | nil => rfl
    | cons head tail ih =>
      have h := decodeTourLabel_encode head.2 (fit head (by simp))
      have t := ih (fun p mem => fit p (by simp [mem]))
      simp [List.mapM_cons,h,t,pure,bind,Option.bind]
  simp [rankedTourVerifier,decodeTourLabel_encode own cap,parseNeighbors neighbors other,
    pure,bind,Option.bind]

#print axioms encodeTourLabel_length
#print axioms rankedTourVerifier_on_encoded
#print axioms decodeTourLabel_encode
#print axioms rankedTourVerifier_reconstruct
end K5Audit.Local
