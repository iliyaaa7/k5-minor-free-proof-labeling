import TourPackets

namespace K5Audit.Local

/-- The graph reconstructed from distributed packets. The projection records
which original vertex owns each visit. -/
structure TourLift {V : Type} (adj : V → V → Prop) (length : Nat) where
  tree : TourTree V
  treeSize : tree.size = length
  owner : Nat → V
  owner_exact : ∀ i v, i ∈ tree.slots v ↔ 0 < i ∧ i ≤ length ∧ owner i = v
  tree_edge : ∀ v c, c ∈ tree.children v → adj v c
  lifted : Nat → Nat → Prop
  symmetric : ∀ ⦃i j⦄, lifted i j → lifted j i
  domain : ∀ ⦃i j⦄, lifted i j → 0 < i ∧ i ≤ length
  path : ∀ i, 0 < i → i < length → lifted i (i+1)
  no_crossing : ∀ i j k l, ¬ Crossing lifted i j k l
  projects : ∀ ⦃i j⦄, lifted i j → adj (owner i) (owner j)
  reflects : ∀ ⦃u v⦄, adj u v → ∃ i j, lifted i j ∧ owner i = u ∧ owner j = v

theorem rankedTourCheck_reconstruct {V : Type} (adj : V → V → Prop)
    (rank : V → Nat) (injective : Function.Injective rank)
    (root : V) (rootRank : rank root = 1)
    (symm : ∀ ⦃u v⦄, adj u v → adj v u)
    (size : Nat) (label : V → TourLabel) (view : V → List (Nat × TourLabel))
    (exactView : ∀ v p, p ∈ view v ↔ ∃ w, adj v w ∧ p = (rank w,label w))
    (ok : ∀ v, rankedTourCheck size (rank v) (label v) (view v) = true) :
    Nonempty (TourLift adj (2*size-1)) := by
  classical
  choose slots incident rec collect endpoints accepts using fun v => rankedTourCheck_spec (ok v)
  let markView (v : V) := (view v).map (fun p => (p.1,p.2.mark))
  have markExact (v : V) (p : Nat × TourMark) :
      p ∈ markView v ↔ ∃ w, adj v w ∧ p = (rank w,(label w).mark) := by
    constructor
    · intro mem
      obtain ⟨q,orig,rfl⟩ := List.mem_map.mp mem
      obtain ⟨w,edge,rfl⟩ := (exactView v q).mp orig
      exact ⟨w,edge,rfl⟩
    · rintro ⟨w,e,rfl⟩
      exact List.mem_map.mpr ⟨(rank w,label w),(exactView v _).mpr ⟨w,e,rfl⟩,rfl⟩
  obtain ⟨T,_,tSize,rfl,treeEdge⟩ :=
    recoverTour_tree adj rank injective root rootRank @symm size
      (fun v => (label v).mark) markView markExact slots rec
  let length := 2*size-1
  let existsOwner (i : Nat) (lo : 0 < i) (hi : i ≤ length) :=
    T.has_owner lo (tSize ▸ hi)
  let owner i := if h : 0 < i ∧ i ≤ length then Classical.choose (existsOwner i h.1 h.2) else root
  have ownerSlot (i : Nat) (lo : 0 < i) (hi : i ≤ length) : i ∈ T.slots (owner i) := by
    simpa only [owner,dif_pos (show 0 < i ∧ i ≤ length from ⟨lo,hi⟩)] using Classical.choose_spec (existsOwner i lo hi)
  have owned (i : Nat) (v : V) : i ∈ T.slots v ↔ 0 < i ∧ i ≤ length ∧ owner i = v := by
    constructor
    · intro mem
      have h := T.position_range mem
      rw [tSize] at h
      exact ⟨h.1,h.2,T.unique_owner (ownerSlot i h.1 h.2) mem⟩
    · rintro ⟨lo,hi,rfl⟩
      exact ownerSlot i lo hi
  let A (i j : Nat) := ∃ v, ∃ e ∈ incident v, e.1.1 = i ∧ e.2.1 = j
  have mirror {v : V} {e : VisitEdge} (mem : e ∈ incident v) :
      ∃ w, adj v w ∧ e.swap ∈ incident w := by
    obtain ⟨p,hp,ls,res,hm⟩ := ((collectTourEdges_spec (collect v)).2 e).mp mem
    obtain ⟨w,edge,rfl⟩ := (exactView v p).mp hp
    have found : resolvePackets (rank w) (rank v) (label w) (label v) =
        some (ls.map Prod.swap) := by
      rw [resolvePackets_swap (rank v) (rank w),res]
      rfl
    refine ⟨w,edge,((collectTourEdges_spec (collect w)).2 e.swap).mpr ?_⟩
    exact ⟨(rank v,label v),(exactView w _).mpr ⟨v,symm edge,rfl⟩,_,
      found,List.mem_map.mpr ⟨e,hm,rfl⟩⟩
  have symmetric {i j : Nat} : A i j → A j i := by
    rintro ⟨v,e,mem,h,k⟩
    obtain ⟨w,_,back⟩ := mirror mem
    exact ⟨w,e.swap,back,k,h⟩
  have domain {i j : Nat} : A i j → 0 < i ∧ i ≤ length := by
    rintro ⟨v,e,mem,rfl,_⟩
    have own := (owned _ _).mp (endpoints v e mem)
    exact ⟨own.1,own.2.1⟩
  have projects {i j : Nat} (edge : A i j) : adj (owner i) (owner j) := by
    obtain ⟨v,e,mem,rfl,rfl⟩ := edge
    obtain ⟨w,actual,back⟩ := mirror mem
    have one := (owned _ _).mp (endpoints v e mem)
    have two := (owned _ _).mp (endpoints w e.swap back)
    exact one.2.2.symm ▸ two.2.2.symm ▸ actual
  have reflects {v w : V} (edge : adj v w) :
      ∃ i j, A i j ∧ owner i = v ∧ owner j = w := by
    have vm : (rank w,label w) ∈ view v := (exactView v _).mpr ⟨w,edge,rfl⟩
    obtain ⟨ls,res⟩ := (collectTourEdges_spec (collect v)).1 _ vm
    cases ls with
    | nil => exact (resolvePackets_nonempty res rfl).elim
    | cons e tail =>
      have member : e ∈ incident v := ((collectTourEdges_spec (collect v)).2 _).mpr
        ⟨(rank w,label w),vm,_,res,by simp⟩
      have found : resolvePackets (rank w) (rank v) (label w) (label v) =
          some ((e :: tail).map Prod.swap) := by
        rw [resolvePackets_swap (rank v) (rank w),res]
        rfl
      have back : e.swap ∈ incident w := ((collectTourEdges_spec (collect w)).2 _).mpr
        ⟨(rank v,label v),(exactView w _).mpr ⟨v,symm edge,rfl⟩,_,found,by simp⟩
      exact ⟨e.1.1,e.2.1,⟨v,e,member,rfl,rfl⟩,(owned _ _).mp (endpoints v e member) |>.2.2,
        (owned _ _).mp (endpoints w e.swap back) |>.2.2⟩
  let d (i : Nat) := visitLabel (label (owner i)).isolated (visitLinks (incident (owner i)) i)
  let localView (i : Nat) := (visitLinks (incident (owner i)) i).map Prod.snd
  have rules (v : V) (i : Nat) (mem : i ∈ T.slots v) :
      (∀ e ∈ visitLinks (incident v) i, e.1.2 = visitLabel (label v).isolated
        (visitLinks (incident v) i)) ∧
      pathVertexCheck length i (visitLabel (label v).isolated (visitLinks (incident v) i))
        ((visitLinks (incident v) i).map Prod.snd) = true := by
    have h := accepts v i mem
    simp only [visitOK,Bool.and_eq_true_iff,List.all_eq_true,decide_eq_true_eq] at h
    exact h
  have code {v : V} {e : VisitEdge} (mem : e ∈ incident v) : e.1.2 = d e.1.1 := by
    have slot := endpoints v e mem
    have eq := ((owned _ _).mp slot).2.2
    have same := (rules v _ slot).1 e (by simp [visitLinks,mem])
    simpa only [d,eq] using same
  have exactCopy (i j : Nat) (c : PathLabel) :
      (j,c) ∈ localView i ↔ A i j ∧ c = d j := by
    constructor
    · intro mem
      obtain ⟨e,em,eq⟩ := List.mem_map.mp mem
      obtain ⟨actual,he⟩ : e ∈ incident (owner i) ∧ e.1.1 = i := by
        simpa [visitLinks] using em
      obtain ⟨w,_,back⟩ := mirror actual
      have lab := code back
      have eRight : e.2.1 = j := congrArg Prod.fst eq
      have cRight : e.2.2 = c := congrArg Prod.snd eq
      exact ⟨⟨owner i,e,actual,he,eRight⟩,cRight.symm.trans (eRight ▸ lab)⟩
    · rintro ⟨⟨v,e,mem,rfl,rfl⟩,rfl⟩
      obtain ⟨w,_,back⟩ := mirror mem
      have eq := ((owned _ _).mp (endpoints v e mem)).2.2
      apply List.mem_map.mpr
      exact ⟨e,by simp [visitLinks,eq,mem],Prod.ext rfl (code back)⟩
  have checks := pathVertexCheck_sound d @symmetric @domain localView exactCopy
    (fun i lo hi => (rules (owner i) i (ownerSlot i lo hi)).2)
  exact ⟨⟨T,tSize,owner,owned,treeEdge,A,@symmetric,@domain,checks.spine,checks.noCrossings,
    @projects,@reflects⟩⟩

#print axioms rankedTourCheck_reconstruct

end K5Audit.Local
