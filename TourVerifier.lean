import TourIntervals

namespace K5Audit.Local

structure TourMark where
  first : Nat
  last : Nat
  parent : Nat
  deriving DecidableEq

def tourChildren (id : Nat) (neighbors : List (Nat × TourMark)) : List (Nat × TourMark) :=
  (neighbors.filter (fun p => p.1 != 1 && p.2.parent == id)).mergeSort
    (fun a b => a.2.first ≤ b.2.first)

theorem mem_tourChildren {id : Nat} {neighbors : List (Nat × TourMark)} {p : Nat × TourMark} :
    p ∈ tourChildren id neighbors ↔ p ∈ neighbors ∧ p.1 ≠ 1 ∧ p.2.parent = id := by
  unfold tourChildren
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp

def recoverTour (size id : Nat) (own : TourMark) (neighbors : List (Nat × TourMark)) :
    Option (List Nat) := do
  if id = 1 then
    if own.first ≠ 1 || own.last ≠ 2*size-1 then none else pure ()
  else
    if neighbors.any (fun p => p.1 == own.parent) then pure () else none
  let (slots,last) ← tourSlots (fun p => p.2.first) (fun p => p.2.last) own.first
    (tourChildren id neighbors)
  if last = own.last then some slots else none

theorem recoverTour_spec {size id : Nat} {own : TourMark} {neighbors : List (Nat × TourMark)}
    {slots : List Nat} (ok : recoverTour size id own neighbors = some slots) :
    (id = 1 → own.first = 1 ∧ own.last = 2*size-1) ∧
    (id ≠ 1 → ∃ p ∈ neighbors, p.1 = own.parent) ∧
    tourSlots (fun p => p.2.first) (fun p => p.2.last) own.first
      (tourChildren id neighbors) = some (slots,own.last) := by
  have finish {p : Option (List Nat × Nat)}
      (h : p.bind (fun ⟨visits,last⟩ => if last = own.last then some visits else none) =
        some slots) : p = some (slots,own.last) := by
    cases p with
    | none => simp [Option.bind] at h
    | some info =>
      obtain ⟨visits,last⟩ := info
      by_cases eq : last = own.last
      · have e : visits = slots := by simpa [Option.bind,eq] using h
        simp [e,eq]
      · simp [Option.bind,eq] at h
  by_cases root : id = 1
  · subst id
    by_cases bounds : own.first = 1 ∧ own.last = 2*size-1
    · exact ⟨fun _ => bounds,fun h => (h rfl).elim,
        finish (by simpa [recoverTour,bounds.1,bounds.2,pure,bind,Option.bind] using ok)⟩
    · rcases not_and_or.mp bounds with bad | bad
      · simp [recoverTour,bad,pure,bind,Option.bind] at ok
      · simp [recoverTour,bad,pure,bind,Option.bind] at ok
  · by_cases par : neighbors.any (fun p => p.1 == own.parent) = true
    · obtain ⟨p,mem,h⟩ := List.any_eq_true.mp par
      exact ⟨fun eq => (root eq).elim,fun _ => ⟨p,mem,by simpa using h⟩,
        finish (by simpa [recoverTour,root,par,pure,bind,Option.bind] using ok)⟩
    · simp [recoverTour,root,par,pure,bind,Option.bind] at ok

theorem tourSlots_map {V W : Type} (f : V → W) (first last : W → Nat)
    (start : Nat) (xs : List V) :
    tourSlots first last start (xs.map f) =
      tourSlots (first ∘ f) (last ∘ f) start xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons h t ih => simp [tourSlots,ih,Function.comp_def]

/-- Extract the certified contour from exact neighbor views on a ranked graph.
The distinguished root has rank 1. No separately asserted depth or DFS order
is needed for this reconstruction. -/
theorem recoverTour_tree {V : Type} (adj : V → V → Prop)
    (rank : V → Nat) (injective : Function.Injective rank) (root : V) (rootRank : rank root = 1)
    (symm : ∀ ⦃v w⦄, adj v w → adj w v)
    (size : Nat) (mark : V → TourMark) (view : V → List (Nat × TourMark))
    (exactView : ∀ v p, p ∈ view v ↔ ∃ w, adj v w ∧ p = (rank w,mark w))
    (slots : V → List Nat)
    (accepted : ∀ v, recoverTour size (rank v) (mark v) (view v) = some (slots v)) :
    ∃ T : TourTree V, T.root = root ∧ T.size = 2*size-1 ∧ T.slots = slots ∧
      ∀ v c, c ∈ T.children v → adj v c := by
  classical
  let spec v := recoverTour_spec (accepted v)
  have parentExists (v : V) (h : v ≠ root) : ∃ w, adj v w ∧ rank w = (mark v).parent := by
    have ne : rank v ≠ 1 := fun eq => h (injective (eq.trans rootRank.symm))
    obtain ⟨p,mem,eq⟩ := (spec v).2.1 ne
    obtain ⟨w,edge,rfl⟩ := (exactView v p).mp mem
    exact ⟨w,edge,eq⟩
  let parent v := if h : v = root then root else Classical.choose (parentExists v h)
  have par (v : V) (h : v ≠ root) : adj v (parent v) ∧ rank (parent v) = (mark v).parent := by
    simpa only [parent,dif_neg h] using Classical.choose_spec (parentExists v h)
  let locate (k : Nat) : V := if h : ∃ v, rank v = k then Classical.choose h else root
  have locate_rank (v : V) : locate (rank v) = v := by
    have h : ∃ w, rank w = rank v := ⟨v,rfl⟩
    apply injective
    simpa only [locate,dif_pos h] using Classical.choose_spec h
  let children v := (tourChildren (rank v) (view v)).map (fun p => locate p.1)
  have childSpec (v w : V) :
      w ∈ children v ↔ adj v w ∧ w ≠ root ∧ (mark w).parent = rank v := by
    constructor
    · intro hm
      obtain ⟨p,mem,eq⟩ := List.mem_map.mp hm
      obtain ⟨actual,notOne,parentRank⟩ := mem_tourChildren.mp mem
      obtain ⟨u,edge,rfl⟩ := (exactView v p).mp actual
      simp only [locate_rank] at eq
      subst w
      exact ⟨edge,fun e => notOne (e ▸ rootRank),parentRank⟩
    · rintro ⟨edge,ne,eq⟩
      refine List.mem_map.mpr ⟨(rank w,mark w),mem_tourChildren.mpr ⟨?_,?_,eq⟩,locate_rank w⟩
      · exact (exactView v _).mpr ⟨w,edge,rfl⟩
      · exact fun e => ne (injective (e.trans rootRank.symm))
  have childrenExact (v w : V) : w ∈ children v ↔ w ≠ root ∧ parent w = v := by
    rw [childSpec]
    constructor
    · rintro ⟨_,ne,eq⟩
      exact ⟨ne,injective ((par w ne).2.trans eq)⟩
    · rintro ⟨ne,rfl⟩
      exact ⟨symm (par w ne).1,ne,(par w ne).2.symm⟩
  have identity (v : V) : (children v).map (fun w => (rank w,mark w)) =
      tourChildren (rank v) (view v) := by
    simp only [children,List.map_map]
    calc
      _ = (tourChildren (rank v) (view v)).map id := by
        apply List.map_congr_left
        intro p mem
        obtain ⟨w,_,rfl⟩ := (exactView v p).mp (mem_tourChildren.mp mem).1
        simp [locate_rank]
      _ = _ := List.map_id _
  let T : TourTree V := {
    root := root
    first := fun v => (mark v).first
    last := fun v => (mark v).last
    parent := parent
    children := children
    slots := slots
    size := 2*size-1
    root_first := ((spec root).1 rootRank).1
    root_last := ((spec root).1 rootRank).2
    children_exact := childrenExact
    accepted := fun v => by
      have h := (spec v).2.2
      rw [← identity v,tourSlots_map] at h
      exact h }
  exact ⟨T,rfl,rfl,rfl,fun v c h => ((childSpec v c).mp h).1⟩

#print axioms recoverTour_tree
end K5Audit.Local
