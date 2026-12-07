import HonestSimulation
import RequestRouting
import CarrierCounters
import CompletenessBridge

namespace K5Audit.Local
open Target

/-- Tables supplied by a routed decomposition of a graph.
Carrier membership lives on the actual graph on which communication occurs. -/
structure RoutedTables (V T : Type) where
  home : V → T
  root : V → T
  leader : T → V
  parent : T → T
  records : T → Record
  holders : V → List T
  label : T → Nat → Bits

namespace RoutedTables
variable {V T : Type} (P : RoutedTables V T)

def boundary (id : V → Nat) (t : T) (v : V) : Prop :=
  ∃ a ∈ (P.records t).adhesion, a.id = id v

def bag (id : V → Nat) (t : T) (v : V) : Prop :=
  P.home v = t ∨ P.boundary id t v

def child (t c : T) : Prop :=
  (P.records c).parent = some (P.records t).leader

def torsoEdge (adj : V → V → Prop) (id : V → Nat) (t : T) (v u : V) : Prop :=
  v ≠ u ∧ P.bag id t v ∧ P.bag id t u ∧
    (adj v u ∨ (P.boundary id t v ∧ P.boundary id t u) ∨
      ∃ c, P.child t c ∧ P.boundary id c v ∧ P.boundary id c u)

end RoutedTables

structure RoutedPresentation {n : Nat} {T : Type} (G : SimpleGraph (Fin n))
    (id : Fin n → Nat) (torso : TorsoVerifier) (budget : Nat)
    extends RoutedTables (Fin n) T where
  ids : Function.Injective id
  distinct : Function.Injective (fun t => (records t).leader)
  leaderId : ∀ t, id (leader t) = (records t).leader
  leaderHome : ∀ t, home (leader t) = t
  homeHeld : ∀ v, home v ∈ holders v
  rootHeld : ∀ v, root v ∈ holders v
  noRepeated : ∀ v, (holders v).Nodup
  schedule : RequestTree T
  carrierUses : ∀ v t, t ∈ holders v → t = root v ∨ t = home v ∨ t ∈ schedule.requests (home v)
  rootDepth : ∀ v, (records (root v)).depth = 0
  rootAgree : ∀ ⦃v u⦄, G.Adj v u → root v = root u
  zeroIsRoot : ∀ v t, t ∈ holders v → (records t).depth = 0 → t = root v
  validRecord : ∀ t, recordShape (records t) = true
  carrierConnected : ∀ t, (G.induce {v | t ∈ holders v}).Connected
  boundaryNeighbor : ∀ t a, a ∈ (records t).adhesion →
    ∃ v, t ∈ holders v ∧ ∃ u, G.Adj v u ∧ id u = a.id
  boundaryNotHome : ∀ t v, toRoutedTables.boundary id t v → home v ≠ t
  parentPointer : ∀ t a, a ∈ (records t).adhesion →
    (records t).parent = some (records (parent t)).leader ∧
      (records (parent t)).depth + 1 = (records t).depth
  parentBag : ∀ t v, toRoutedTables.boundary id t v → toRoutedTables.bag id (parent t) v
  ownLabel : ∀ t a, a ∈ (records t).adhesion → a.own = label t a.id
  parentLabel : ∀ t a, a ∈ (records t).adhesion → a.parentLabel = label (parent t) a.id
  edgesCovered : ∀ ⦃v u⦄, G.Adj v u →
    home v = home u ∨ toRoutedTables.boundary id (home v) u ∨ toRoutedTables.boundary id (home u) v
  idFits : ∀ v, id v < 2 ^ budget
  metadataFits : ∀ t, (records t).depth < 2 ^ budget ∧
    ∀ p, (records t).parent = some p → p < 2 ^ budget
  labelFits : ∀ t v, (label t (id v)).length ≤ budget
  torsoAccepts : ∀ t v, toRoutedTables.bag id t v → ∀ ms : List (Nat × Bits),
    ms.Nodup → List.Sorted (fun a b => a.1 ≤ b.1) ms →
    (∀ x l, (x,l) ∈ ms ↔ ∃ u, id u = x ∧ toRoutedTables.torsoEdge G.Adj id t v u ∧
      l = label t x) →
    torso (id v) (label t (id v)) ms = true

namespace RoutedPresentation
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} {id : Fin n → Nat}
  {torso : TorsoVerifier} {budget : Nat} (P : RoutedPresentation (T := T) G id torso budget)

theorem capacity (v : Fin n) : (P.holders v).length ≤ 6 :=
  P.schedule.holder_cardinality P.home P.root P.holders P.noRepeated P.carrierUses v

/-- The counter values on the carriers and their local decrement witnesses. -/
structure Counters where
  anchor : T → Fin n → Nat
  boundary : T → Boundary → Fin n → Nat
  anchorBound : ∀ t v, t ∈ P.holders v → anchor t v < n
  anchorZero : ∀ t v, t ∈ P.holders v → (anchor t v = 0 ↔ v = P.leader t)
  anchorStep : ∀ t v, t ∈ P.holders v → 0 < anchor t v →
    ∃ u, G.Adj v u ∧ t ∈ P.holders u ∧ anchor t u + 1 = anchor t v
  boundaryBound : ∀ t a v, t ∈ P.holders v → a ∈ (P.records t).adhesion → boundary t a v < n
  boundaryZero : ∀ t a v, t ∈ P.holders v → a ∈ (P.records t).adhesion →
    boundary t a v = 0 → ∃ u, G.Adj v u ∧ id u = a.id
  boundaryStep : ∀ t a v, t ∈ P.holders v → a ∈ (P.records t).adhesion → 0 < boundary t a v →
    ∃ u, G.Adj v u ∧ t ∈ P.holders u ∧ boundary t a u + 1 = boundary t a v

noncomputable def counters : P.Counters := by
  classical
  have leaderHeld (t : T) : t ∈ P.holders (P.leader t) := by
    simpa [P.leaderHome] using P.homeHeld (P.leader t)
  have anchorExists (t : T) := carrier_counters G (fun v => t ∈ P.holders v)
    (P.carrierConnected t) (fun v => v.val = P.leader t) ⟨⟨P.leader t,leaderHeld t⟩,rfl⟩
  have boundaryExists (t : T) (a : Boundary) (ha : a ∈ (P.records t).adhesion) :
      ∃ d : {v // t ∈ P.holders v} → Nat,
        (∀ v, d v < n) ∧ (∀ v, d v = 0 ↔ ∃ u, G.Adj v.val u ∧ id u = a.id) ∧
        ∀ v, 0 < d v → ∃ w, G.Adj v.val w.val ∧ d w + 1 = d v := by
    obtain ⟨v,hv,goal⟩ := P.boundaryNeighbor t a ha
    simpa using carrier_counters G (fun v => t ∈ P.holders v) (P.carrierConnected t)
      (fun v => ∃ u, G.Adj v.val u ∧ id u = a.id) ⟨⟨v,hv⟩,goal⟩
  let ad (t : T) (v : Fin n) :=
    if h : t ∈ P.holders v then Classical.choose (anchorExists t) ⟨v,h⟩ else 0
  let bd (t : T) (a : Boundary) (v : Fin n) :=
    if h : t ∈ P.holders v then
      if ha : a ∈ (P.records t).adhesion then Classical.choose (boundaryExists t a ha) ⟨v,h⟩ else 0
    else 0
  refine ⟨ad,bd,?_,?_,?_,?_,?_,?_⟩
  · intro t v hv
    simpa [ad,hv] using (Classical.choose_spec (anchorExists t)).1 ⟨v,hv⟩
  · intro t v hv
    simpa [ad,hv] using (Classical.choose_spec (anchorExists t)).2.1 ⟨v,hv⟩
  · intro t v hv pos
    have facts := (Classical.choose_spec (anchorExists t)).2.2 ⟨v,hv⟩
    obtain ⟨u,edge,smaller⟩ := facts (by simpa [ad,hv] using pos)
    exact ⟨u.val,edge,u.property,by simpa [ad,hv,u.property] using smaller⟩
  · intro t a v hv ha
    simpa [bd,hv,ha] using (Classical.choose_spec (boundaryExists t a ha)).1 ⟨v,hv⟩
  · intro t a v hv ha zero
    have h := (Classical.choose_spec (boundaryExists t a ha)).2.1 ⟨v,hv⟩
    exact h.mp (by simpa [bd,hv,ha] using zero)
  · intro t a v hv ha pos
    have facts := (Classical.choose_spec (boundaryExists t a ha)).2.2 ⟨v,hv⟩
    obtain ⟨u,edge,smaller⟩ := facts (by simpa [bd,hv,ha] using pos)
    exact ⟨u.val,edge,u.property,by simpa [bd,hv,ha,u.property] using smaller⟩

def item (C : P.Counters) (v : Fin n) (t : T) : Held :=
  ⟨P.records t,C.anchor t v,(P.records t).adhesion.map (fun a => C.boundary t a v)⟩

def parsed (C : P.Counters) (v : Fin n) : Parsed :=
  ⟨id v,(P.holders v).map (P.item C v),P.records (P.home v),P.records (P.root v),
    P.label (P.home v) (id v)⟩

private theorem lookup (t : T) (a : Boundary) (ha : a ∈ (P.records t).adhesion) :
    findBoundary (P.records t) a.id = some a := by
  have shape := P.validRecord t
  have nodup : ((P.records t).adhesion.map Boundary.id).Nodup := by
    simp only [recordShape, Bool.and_eq_true_iff, decide_eq_true_eq] at shape
    exact shape.1.1.1.2
  have found : (findBoundary (P.records t) a.id).isSome := by
    simp [findBoundary, List.find?_isSome]
    exact ⟨a, ha, rfl⟩
  cases hf : findBoundary (P.records t) a.id with
  | none => simp [hf] at found
  | some b =>
    have bm := List.mem_of_find?_eq_some hf
    have bid : b.id = a.id := by simpa using List.find?_some hf
    rw [List.inj_on_of_nodup_map nodup bm ha bid]

private theorem boundary_iff (t : T) (v : Fin n) :
    (findBoundary (P.records t) (id v)).isSome ↔ P.toRoutedTables.boundary id t v := by
  simp [findBoundary,RoutedTables.boundary,List.find?_isSome]

private theorem canonical_honest (C : P.Counters) (t : T) (v : Fin n)
    (member : P.toRoutedTables.bag id t v) :
    canonical (P.parsed C v) (P.records t) = some (P.label t (id v)) := by
  rcases member with home | bd
  · have noBoundary : findBoundary (P.records t) (id v) = none := by
      cases hf : findBoundary (P.records t) (id v) with
      | none => rfl
      | some a =>
        have yes := (P.boundary_iff t v).mp (by simp [hf])
        exact (P.boundaryNotHome t v yes home).elim
    simp [canonical,parsed,home,noBoundary]
  · obtain ⟨a,ha,aid⟩ := bd
    have hn : (P.records (P.home v)).leader ≠ (P.records t).leader :=
      fun he => P.boundaryNotHome t v ⟨a,ha,aid⟩ (P.distinct he)
    have h : findBoundary (P.records t) (id v) = some a := aid ▸ P.lookup t a ha
    simp [canonical,parsed,hn,h,P.ownLabel t a ha,aid]

private theorem visible_iff (C : P.Counters) (v : Fin n) (ns : List (Fin n))
    (exactNeighbors : ∀ u, u ∈ ns ↔ G.Adj v u) (r : Record) :
    r ∈ visibleRecords (P.parsed C v) (ns.map (P.parsed C)) ↔
      ∃ t, r = P.records t ∧ (t ∈ P.holders v ∨ ∃ u, G.Adj v u ∧ t ∈ P.holders u) := by
  constructor
  · intro hm
    obtain ⟨u,uh,records⟩ := List.mem_flatMap.mp hm
    obtain ⟨h,hh,eq⟩ := List.mem_map.mp records
    rcases List.mem_cons.mp uh with eu | eu
    · subst u
      obtain ⟨t,th,rfl⟩ := List.mem_map.mp hh
      exact ⟨t,eq.symm,Or.inl th⟩
    · obtain ⟨w,wh,rfl⟩ := List.mem_map.mp eu
      obtain ⟨t,th,rfl⟩ := List.mem_map.mp hh
      exact ⟨t,eq.symm,Or.inr ⟨w,(exactNeighbors w).mp wh,th⟩⟩
  · rintro ⟨t,rfl,own | ⟨w,edge,held⟩⟩
    · apply List.mem_flatMap.mpr
      exact ⟨P.parsed C v,by simp,List.mem_map.mpr
        ⟨P.item C v t,List.mem_map.mpr ⟨t,own,rfl⟩,rfl⟩⟩
    · apply List.mem_flatMap.mpr
      exact ⟨P.parsed C w, List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨w,(exactNeighbors w).mpr edge,rfl⟩),List.mem_map.mpr
        ⟨P.item C w t,List.mem_map.mpr ⟨t,held,rfl⟩,rfl⟩⟩

private theorem boundary_visible (C : P.Counters) (v : Fin n) (ns : List (Fin n))
    (exactNeighbors : ∀ u, u ∈ ns ↔ G.Adj v u) (t : T)
    (bd : P.toRoutedTables.boundary id t v) :
    P.records t ∈ visibleRecords (P.parsed C v) (ns.map (P.parsed C)) := by
  obtain ⟨a,ha,aid⟩ := bd
  obtain ⟨w,held,u,edge,uid⟩ := P.boundaryNeighbor t a ha
  have eq : u = v := P.ids (uid.trans aid)
  subst u
  exact (P.visible_iff C v ns exactNeighbors _).mpr ⟨t,rfl,Or.inr ⟨w,G.symm edge,held⟩⟩

private theorem boundary_at (C : P.Counters) (v : Fin n) (t : T)
    {a : Boundary} {i : Nat} (present : (a,i) ∈ (P.records t).adhesion.zipIdx) :
    (P.item C v t).boundaryDistance[i]? = some (C.boundary t a v) := by
  have lookup := List.mk_mem_zipIdx_iff_getElem?.mp present
  simp [item,List.getElem?_map,lookup]

private theorem anchors_pass (C : P.Counters) (v : Fin n) (ns : List (Fin n))
    (exactNeighbors : ∀ u, u ∈ ns ↔ G.Adj v u) (t : T) (held : t ∈ P.holders v) :
    anchorOK (id v) (P.parsed C v) (ns.map (P.parsed C)) (P.item C v t) = true := by
  have zero := C.anchorZero t v held
  by_cases z : C.anchor t v = 0
  · have eq := zero.mp z
    subst v
    simp [anchorOK,item,parsed,z,P.leaderId,P.leaderHome,sameRecord]
  · have notLeader : id v ≠ (P.records t).leader := by
      intro same
      exact z (zero.mpr (P.ids (same.trans (P.leaderId t).symm)))
    obtain ⟨u,edge,hu,low⟩ := C.anchorStep t v held (by omega)
    simp only [anchorOK,item,z,notLeader,beq_iff_eq, if_false, Bool.false_eq_true]
    simp [List.any_eq_true,sameRecord,parsed]
    exact ⟨by simp [z,notLeader],u,(exactNeighbors u).mpr edge,t,hu,rfl,low⟩

private theorem boundary_pass (C : P.Counters) (v : Fin n) (ns : List (Fin n))
    (exactNeighbors : ∀ u, u ∈ ns ↔ G.Adj v u) (t : T) (held : t ∈ P.holders v) :
    boundaryOK (ns.map (P.parsed C)) (P.item C v t) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,i⟩ pos
  change (a,i) ∈ (P.records t).adhesion.zipIdx at pos
  have ha : a ∈ (P.records t).adhesion := List.mem_of_getElem?
    (List.mk_mem_zipIdx_iff_getElem?.mp pos)
  have read := P.boundary_at C v t pos
  cases eq : C.boundary t a v with
  | zero =>
    rw [eq] at read
    obtain ⟨u,edge,uid⟩ := C.boundaryZero t a v held ha eq
    simp only [read]
    exact List.any_eq_true.mpr ⟨P.parsed C u, List.mem_map.mpr
      ⟨u,(exactNeighbors u).mpr edge,rfl⟩, by simp [parsed,uid]⟩
  | succ k =>
    rw [eq] at read
    obtain ⟨u,edge,hu,lower⟩ := C.boundaryStep t a v held ha (by omega)
    have low : C.boundary t a u = k := by omega
    have arrived := (P.boundary_at C u t pos).trans (congrArg some low)
    simp only [read]
    apply List.any_eq_true.mpr
    refine ⟨P.parsed C u,List.mem_map.mpr ⟨u,(exactNeighbors u).mpr edge,rfl⟩,?_⟩
    exact List.any_eq_true.mpr ⟨P.item C u t,List.mem_map.mpr ⟨t,hu,rfl⟩,
      by simp [sameRecord,show (P.item C u t).record = (P.item C v t).record from rfl,arrived]⟩


private theorem parents_pass (C : P.Counters) (v : Fin n) (ns : List (Fin n))
    (exactNeighbors : ∀ u, u ∈ ns ↔ G.Adj v u) (t : T)
    (bv : (findBoundary (P.records t) (id v)).isSome) :
    parentOK (id v) (P.parsed C v) (visibleRecords (P.parsed C v) (ns.map (P.parsed C)))
      (P.records t) = true := by
  let seen := visibleRecords (P.parsed C v) (ns.map (P.parsed C))
  have inBoundary := (P.boundary_iff t v).mp bv
  obtain ⟨a,ha,aid⟩ := inBoundary
  have look : findBoundary (P.records t) (id v) = some a := aid ▸ P.lookup t a ha
  obtain ⟨pointer,dep⟩ := P.parentPointer t a ha
  have parentBag := P.parentBag t v ⟨a,ha,aid⟩
  have visible : P.records (P.parent t) ∈ seen := by
    rcases parentBag with home | bd
    · exact (P.visible_iff C v ns exactNeighbors _).mpr ⟨P.parent t,rfl,Or.inl (home ▸ P.homeHeld v)⟩
    · exact P.boundary_visible C v ns exactNeighbors _ bd
  let test := fun p : Record => (P.records t).parent == some p.leader &&
      p.depth + 1 == (P.records t).depth
  have found : (seen.find? test).isSome := List.find?_isSome.mpr
    ⟨_,visible,by simp [test,pointer,dep]⟩
  have read : seen.find? test = some (P.records (P.parent t)) := by
    cases hf : seen.find? test with
    | none => simp [hf] at found
    | some other =>
      have hm := List.mem_of_find?_eq_some hf
      obtain ⟨s,rfl,_⟩ := (P.visible_iff C v ns exactNeighbors other).mp hm
      have matchParent : (P.records t).parent = some (P.records s).leader := by
        have truth : test (P.records s) = true := List.find?_some hf
        simp only [test,Bool.and_eq_true_iff,beq_iff_eq] at truth
        exact truth.1
      have e : s = P.parent t := P.distinct (Option.some.inj (matchParent.symm.trans pointer))
      rw [e]
  have decoded := P.canonical_honest C (P.parent t) v parentBag
  have label : a.parentLabel = P.label (P.parent t) (id v) := by
    rw [P.parentLabel t a ha,aid]
  simp [parentOK,look,seen,test,read, decoded,label,bind,Option.bind]

private theorem torso_pass (C : P.Counters) (v : Fin n) (ns : List (Fin n))
    (exactNeighbors : ∀ u, u ∈ ns ↔ G.Adj v u) (t : T)
    (member : P.toRoutedTables.bag id t v) :
    let neighbors := ns.map (P.parsed C)
    let visible := (visibleRecords (P.parsed C v) neighbors).filter (fun r => (findBoundary r (id v)).isSome)
    torsoOK torso (id v) (P.parsed C v) neighbors visible (P.records t) = true := by
  let neighbors := ns.map (P.parsed C)
  let visible := (visibleRecords (P.parsed C v) neighbors).filter (fun r => (findBoundary r (id v)).isSome)
  have visibleChild (s : T) : P.records s ∈ visible ↔ P.toRoutedTables.boundary id s v := by
    constructor
    · intro seen
      exact (P.boundary_iff s v).mp (List.mem_filter.mp seen).2
    · intro bd
      exact List.mem_filter.mpr ⟨P.boundary_visible C v ns exactNeighbors s bd,(P.boundary_iff s v).mpr bd⟩
  have realFilter (u : Fin n) :
      ((P.parsed C u).home.leader = (P.records t).leader ∨
        (findBoundary (P.records t) (P.parsed C u).id).isSome) ↔ P.toRoutedTables.bag id t u := by
    exact or_congr ⟨fun h => P.distinct h,fun h => congrArg (fun s => (P.records s).leader) h⟩
      (P.boundary_iff t u)
  have real (p : Parsed) (hp : p ∈ neighbors)
      (selected : p.home.leader = (P.records t).leader ∨
        (findBoundary (P.records t) p.id).isSome) :
      p.id ≠ id v ∧ canonical p (P.records t) = some (P.label t p.id) := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    have e := (exactNeighbors u).mp hu
    exact ⟨fun eq => (G.ne_of_adj e) (P.ids eq.symm),
      P.canonical_honest C t u ((realFilter u).mp selected)⟩
  have spec (x : Nat) (l : Bits) :
      (x ≠ id v ∧ Reports (id v) neighbors visible (P.records t) x l) ↔
      ∃ u, id u = x ∧ P.toRoutedTables.torsoEdge G.Adj id t v u ∧ l = P.label t x := by
    constructor
    · rintro ⟨ne, hr | hp | hc⟩
      · obtain ⟨p,hp,px,selected,code⟩ := hr
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
        have inBag := (realFilter u).mp selected
        have edge := (exactNeighbors u).mp hu
        have label := Option.some.inj (code.symm.trans (P.canonical_honest C t u inBag))
        exact ⟨u,px,⟨G.ne_of_adj edge,member,inBag,Or.inl edge⟩,px ▸ label⟩
      · obtain ⟨bv,a,ha,ax,al⟩ := hp
        obtain ⟨_,_,u,_,hid⟩ := P.boundaryNeighbor t a ha
        have ux := hid.trans ax
        have bU : P.toRoutedTables.boundary id t u := ⟨a,ha,hid.symm⟩
        have neq : v ≠ u := fun h => ne (ux.symm.trans (congrArg id h.symm))
        exact ⟨u,ux,⟨neq,member,Or.inr bU,Or.inr (Or.inl ⟨(P.boundary_iff t v).mp bv,bU⟩)⟩,
          al.symm.trans ((P.ownLabel t a ha).trans (ax ▸ rfl))⟩
      · obtain ⟨r,rr,ptr,a,ha,ax,al⟩ := hc
        obtain ⟨s,rfl,_⟩ := (P.visible_iff C v ns exactNeighbors r).mp (List.mem_filter.mp rr).1
        obtain ⟨_,_,u,_,aid⟩ := P.boundaryNeighbor s a ha
        have ux := aid.trans ax
        have bU : P.toRoutedTables.boundary id s u := ⟨a,ha,aid.symm⟩
        have equal : P.parent s = t := P.distinct (Option.some.inj
          ((P.parentPointer s a ha).1.symm.trans ptr))
        have mU := P.parentBag s u bU
        rw [equal] at mU
        have neq : v ≠ u := fun eq => ne (ux.symm.trans (congrArg id eq.symm))
        have label := P.parentLabel s a ha
        rw [equal,ax] at label
        exact ⟨u,ux,⟨neq,member,mU,Or.inr (Or.inr ⟨s,ptr,(visibleChild s).mp rr,bU⟩)⟩,
          al.symm.trans label⟩
    · rintro ⟨u,rfl,⟨ne,_,bu,edge | hp | ⟨s,ptr,bv,bd⟩⟩,rfl⟩
      all_goals refine ⟨fun eq => ne (P.ids eq.symm),?_⟩
      · left
        exact ⟨P.parsed C u,List.mem_map.mpr ⟨u,(exactNeighbors u).mpr edge,rfl⟩,rfl,
          (realFilter u).mpr bu,P.canonical_honest C t u bu⟩
      · right; left
        obtain ⟨a,ha,aid⟩ := hp.2
        exact ⟨(P.boundary_iff t v).mpr hp.1,a,ha,aid,by rw [P.ownLabel t a ha,aid]⟩
      · right; right
        obtain ⟨a,ha,aid⟩ := bd
        have equal : P.parent s = t := P.distinct (Option.some.inj
          ((P.parentPointer s a ha).1.symm.trans ptr))
        exact ⟨P.records s,(visibleChild s).mpr bv,ptr,a,ha,aid,
          by rw [P.parentLabel s a ha,equal,aid]⟩
  obtain ⟨ms,computed,actual,distinct,sorted⟩ := simulatedInput_exists (id v)
    (P.parsed C v) neighbors visible (P.records t) (P.label t (id v)) (P.label t)
    (P.canonical_honest C t v member) real
    (fun x l ne report => by obtain ⟨_,_,_,eq⟩ := (spec x l).mp ⟨ne,report⟩; exact eq)
  have pass := P.torsoAccepts t v member ms distinct sorted (fun x l => (actual x l).trans (spec x l))
  change torsoOK torso (id v) (P.parsed C v) neighbors visible (P.records t) = true
  simp [torsoOK,computed,pass]


theorem checked (C : P.Counters) (v : Fin n) (ns : List (Fin n))
    (exactNeighbors : ∀ u, u ∈ ns ↔ G.Adj v u) :
    check torso (id v) (P.parsed C v) (ns.map (P.parsed C)) = true := by
  apply check_of_local_rules
  · rfl
  · exact P.rootDepth v
  · intro u hm
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp hm
    exact congrArg P.records (P.rootAgree ((exactNeighbors w).mp mw)).symm
  · intro r hr s hs same
    obtain ⟨t,rfl,_⟩ := (P.visible_iff C v ns exactNeighbors r).mp hr
    obtain ⟨w,rfl,_⟩ := (P.visible_iff C v ns exactNeighbors s).mp hs
    rw [P.distinct same]
  · intro h hm zero
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact congrArg P.records (P.zeroIsRoot v t ht zero)
  · intro h hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact P.anchors_pass C v ns exactNeighbors t ht
  · intro h hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
    exact P.boundary_pass C v ns exactNeighbors t ht
  · intro r seen bd
    obtain ⟨t,rfl,_⟩ := (P.visible_iff C v ns exactNeighbors r).mp seen
    exact P.parents_pass C v ns exactNeighbors t bd
  · intro p hm
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    rcases P.edgesCovered ((exactNeighbors u).mp hu) with same | left | right
    · simp [coversEdge,parsed,same]
    · have h := (P.boundary_iff (P.home v) u).mpr left
      simp [coversEdge,parsed,h]
    · have h := (P.boundary_iff (P.home u) v).mpr right
      simp [coversEdge,parsed,h]
  · dsimp only
    intro r hr
    rcases List.mem_cons.mp hr with home | bd
    · subst r
      exact P.torso_pass C v ns exactNeighbors (P.home v) (Or.inl rfl)
    · obtain ⟨seen,inBoundary⟩ := List.mem_filter.mp bd
      obtain ⟨t,rfl,_⟩ := (P.visible_iff C v ns exactNeighbors r).mp seen
      exact P.torso_pass C v ns exactNeighbors t (Or.inr ((P.boundary_iff t v).mp inBoundary))

private theorem item_fits (C : P.Counters) (nFit : n ≤ 2 ^ budget)
    (v : Fin n) (t : T) (ht : t ∈ P.holders v) : HeldFits budget (P.item C v t) := by
  have shape := P.validRecord t
  simp only [recordShape,Bool.and_eq_true_iff,decide_eq_true_eq] at shape
  have bound : (P.records t).adhesion.length ≤ 3 := shape.1.1.1.1
  obtain ⟨depth,par⟩ := P.metadataFits t
  refine ⟨?_,depth,par,bound,by simpa [item] using bound,?_,?_,(C.anchorBound t v ht).trans_le nFit⟩
  · simpa [P.leaderId] using P.idFits (P.leader t)
  · intro a ha
    obtain ⟨_,_,u,_,uid⟩ := P.boundaryNeighbor t a ha
    exact ⟨uid ▸ P.idFits u,by rw [P.ownLabel t a ha,← uid]; exact P.labelFits t u,
      by rw [P.parentLabel t a ha,← uid]; exact P.labelFits (P.parent t) u⟩
  · intro d hd
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
    exact (C.boundaryBound t a v ht ha).trans_le nFit

noncomputable def toStructuredWitness (dec : DecidableRel G.Adj) (planar : PlanarVerifier)
    (P : RoutedPresentation (T := T) G id (checkTorso planar) budget)
    (minBudget : 3 ≤ budget) (nFit : n ≤ 2 ^ budget) :
    StructuredWitness G dec id planar budget := by
  classical
  let C := P.counters
  have homePos (v : Fin n) : ∃ i, (P.holders v)[i]? = some (P.home v) :=
    List.getElem?_of_mem (P.homeHeld v)
  have rootPos (v : Fin n) : ∃ i, (P.holders v)[i]? = some (P.root v) :=
    List.getElem?_of_mem (P.rootHeld v)
  let cert (v : Fin n) : Certificate :=
    ⟨id v,(P.holders v).map (P.item C v),Classical.choose (homePos v),Classical.choose (rootPos v),
      P.label (P.home v) (id v)⟩
  refine ⟨cert,?_,?_,P.parsed C,?_,?_⟩
  · intro v
    refine ⟨by simpa [cert] using P.capacity v,?_⟩
    intro h hh
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hh
    have shape := P.validRecord t
    simp only [recordShape,Bool.and_eq_true_iff,decide_eq_true_eq] at shape
    exact ⟨shape.1.1.1.1,by simp [item]⟩
  · intro v
    have less : 6 < 2 ^ budget := Nat.lt_of_lt_of_le (by decide : 6 < 8)
      (Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) minBudget)
    have h := (List.getElem?_eq_some_iff.mp (Classical.choose_spec (homePos v))).1
    have r := (List.getElem?_eq_some_iff.mp (Classical.choose_spec (rootPos v))).1
    have cap := P.capacity v
    refine ⟨P.idFits v,by dsimp [cert]; omega,by dsimp [cert]; omega,
      by simpa [cert] using cap,?_,P.labelFits (P.home v) v⟩
    intro hi hh
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hh
    exact P.item_fits C nFit v t ht
  · intro v
    have h : (cert v).held[(cert v).homeIndex]? = some (P.item C v (P.home v)) := by
      simp [cert,List.getElem?_map,Classical.choose_spec (homePos v)]
    have r : (cert v).held[(cert v).rootIndex]? = some (P.item C v (P.root v)) := by
      simp [cert,List.getElem?_map,Classical.choose_spec (rootPos v)]
    have noDup := (P.noRepeated v).map P.distinct
    have leaderList : ((cert v).held.map (·.record.leader)) =
        (P.holders v).map (fun t => (P.records t).leader) := by simp [cert,item,List.map_map,Function.comp_def]
    have unique : ((cert v).held.map (·.record.leader)).dedup.length = (cert v).held.length := by
      rw [leaderList,List.dedup_eq_self.mpr noDup]
      simp [cert]
    exact prepare_of_fields _ _ _ h r unique (fun h hh => by
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hh
      exact P.validRecord t)
  · intro v ns same
    apply P.checked C v ns
    intro u
    letI := dec v
    change u ∈ ns ↔ G.Adj v u
    rw [← Multiset.mem_coe, same]
    simp

theorem logarithmicK5PLS_of_ranked_and_routed_per_exponent (planar : PlanarVerifier)
    (sound : RankedPlanarSound planar)
    (construct : ∀ exponent : Nat, ∃ labelFactor : Nat, ∀ n (G : SimpleGraph (Fin n)) (id : Fin n → Nat),
      Function.Injective id → (∀ v, id v ≤ (n+1)^exponent) → ¬ HasK5Minor G →
      ∃ T : Type, Nonempty (RoutedPresentation (T := T) G id (checkTorso planar)
        (graphBudget (max 1 exponent) labelFactor n))) :
    logarithmicK5PLS := by
  apply logarithmicK5PLS_of_ranked_and_structured planar sound
  intro exponent
  obtain ⟨factor,make⟩ := construct exponent
  let c := max 3 (max (max 1 exponent + 1) factor)
  refine ⟨c,Nat.le_max_left _ _,?_⟩
  intro n G dec id injective ids free
  obtain ⟨T,⟨presentation⟩⟩ := make n G id injective ids free
  have nFit : n ≤ 2 ^ graphBudget (max 1 exponent) factor n := by
    have powBound := (graphBudget_bounds (max 1 exponent) factor n).1
    have grow : n + 1 ≤ (n + 1) ^ max 1 exponent :=
      Nat.le_pow (by omega)
    omega
  exact ⟨toStructuredWitness dec planar presentation (graphBudget_min _ _ _) nFit⟩

theorem logarithmicK5PLS_of_ranked_and_routed (planar : PlanarVerifier)
    (sound : RankedPlanarSound planar)
    (construct : ∃ labelFactor : Nat, ∀ exponent n (G : SimpleGraph (Fin n)) (id : Fin n → Nat),
      Function.Injective id → (∀ v, id v ≤ (n+1)^exponent) → ¬ HasK5Minor G →
      ∃ T : Type, Nonempty (RoutedPresentation (T := T) G id (checkTorso planar)
        (graphBudget (max 1 exponent) labelFactor n))) :
    logarithmicK5PLS :=
  logarithmicK5PLS_of_ranked_and_routed_per_exponent planar sound
    (fun exponent => by
      obtain ⟨factor,make⟩ := construct
      exact ⟨factor,make exponent⟩)

#print axioms logarithmicK5PLS_of_ranked_and_routed
#print axioms checked
#print axioms toStructuredWitness

end RoutedPresentation
end K5Audit.Local
