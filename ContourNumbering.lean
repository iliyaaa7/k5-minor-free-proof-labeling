import TourVerifier

namespace K5Audit.Local

private theorem tourSlots_cons_inv {V : Type} (f l : V → Nat) (c : V) (cs : List V)
    {first last : Nat} {slots : List Nat}
    (h : tourSlots f l first (c :: cs) = some (slots,last)) :
    f c = first + 1 ∧ f c ≤ l c ∧ ∃ tail, tourSlots f l (l c + 1) cs = some (tail,last) := by
  by_cases valid : f c = first+1 ∧ f c ≤ l c
  · cases run : tourSlots f l (l c+1) cs with
    | none => simp [tourSlots,valid,run,bind,Option.bind] at h
    | some result =>
      obtain ⟨visited,last'⟩ := result
      have eq : (first :: visited,last') = (slots,last) :=
        Option.some.inj (by simpa only [tourSlots,if_pos valid,run,bind,Option.bind,pure] using h)
      obtain ⟨_,rfl⟩ := Prod.mk.inj eq
      exact ⟨valid.1,valid.2,visited,rfl⟩
  · simp [tourSlots,valid,bind,Option.bind] at h

theorem tourSlots_sorted {V : Type} (f l : V → Nat) (xs : List V)
    {start stop : Nat} {slots : List Nat}
    (h : tourSlots f l start xs = some (slots,stop)) : xs.Pairwise (fun a b => f a < f b) := by
  induction xs generalizing start stop slots with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨_,within,tail,run⟩ := tourSlots_cons_inv f l c cs h
    exact List.pairwise_cons.mpr ⟨fun z mem => by
      have lo := ((tourSlots_spec f l cs run).child_range z mem).1
      omega,ih run⟩

namespace TourTree
variable {V : Type} (T : TourTree V)

noncomputable def depth (v : V) : Nat := by
  classical
  exact if h : v = T.root then 0 else depth (T.parent v) + 1
termination_by T.first v
decreasing_by
  have mem := (T.children_exact (T.parent v) v).mpr ⟨h,rfl⟩
  exact ((T.facts (T.parent v)).child_range _ mem).1

@[simp] theorem depth_root : T.depth T.root = 0 := by
  rw [depth]; simp

theorem depth_parent {v : V} (h : v ≠ T.root) : T.depth v = T.depth (T.parent v) + 1 := by
  rw [depth]; simp [h]

theorem depth_child {v c : V} (mem : c ∈ T.children v) : T.depth c = T.depth v + 1 := by
  obtain ⟨ne,par⟩ := (T.children_exact v c).mp mem
  rw [T.depth_parent ne,par]

theorem last_depth (v : V) : T.last v + T.depth v ≤ T.size := by
  by_cases h : v = T.root
  · subst v
    simp [T.root_last]
  · have mem := (T.children_exact (T.parent v) v).mpr ⟨h,rfl⟩
    have before := ((T.facts (T.parent v)).child_range v mem).2.2
    have high := last_depth (T.parent v)
    rw [T.depth_parent h]
    omega
termination_by T.first v
decreasing_by exact ((T.facts (T.parent v)).child_range v mem).1

theorem span_even (v : V) : ∃ q, T.last v = T.first v + 2*q := by
  have finish (xs : List V) {start stop : Nat} {slots : List Nat}
      (run : tourSlots T.first T.last start xs = some (slots,stop))
      (even : ∀ c ∈ xs, ∃ q, T.last c = T.first c + 2*q) :
      ∃ q, stop = start + 2*q := by
    induction xs generalizing start stop slots with
    | nil =>
      have eq : start = stop := congrArg Prod.snd (Option.some.inj run)
      exact ⟨0,by simpa using eq.symm⟩
    | cons c cs ih =>
      obtain ⟨head,_,tail,next⟩ := tourSlots_cons_inv T.first T.last c cs run
      obtain ⟨q,hq⟩ := even c (by simp)
      obtain ⟨r,hr⟩ := ih next (fun z hz => even z (List.mem_cons_of_mem _ hz))
      exact ⟨q+r+1,by omega⟩
  apply finish (T.children v) (T.accepted v)
  intro c mem
  exact span_even c
termination_by T.last v - T.first v
decreasing_by
  have range := (T.facts v).child_range c mem
  omega

def vertexCount (v : V) : Nat := (T.last v - T.first v)/2 + 1

theorem vertexCount_span (v : V) :
    T.last v = T.first v + 2*(T.vertexCount v - 1) := by
  obtain ⟨q,eq⟩ := T.span_even v
  unfold vertexCount
  omega

noncomputable def vertexRank (v : V) : Nat := (T.first v + T.depth v + 1)/2

def graphSize : Nat := (T.size + 1)/2

@[simp] theorem root_rank : T.vertexRank T.root = 1 := by
  simp [vertexRank,T.root_first]

@[simp] theorem root_count : T.vertexCount T.root = T.graphSize := by
  have lo := (T.facts T.root).ordered
  unfold vertexCount graphSize
  rw [T.root_first,T.root_last] at lo ⊢
  omega

theorem rank_positive (v : V) : 0 < T.vertexRank v := by
  have lo := (T.position_range (T.facts v).start_mem).1
  unfold vertexRank
  omega

theorem numbering_bounds (v : V) : T.vertexRank v + T.vertexCount v ≤ T.graphSize+1 := by
  have span := T.vertexCount_span v
  have top := T.last_depth v
  have cpos : 0 < T.vertexCount v := by simp [vertexCount]
  unfold vertexRank graphSize
  omega

noncomputable def numbering (id : V → Nat) (payload : V → Target.Bits) (v : V) : Numbering :=
  letI := Classical.decEq V
  ⟨id T.root,if v = T.root then none else some (id (T.parent v)),
    T.depth v,T.graphSize,T.vertexCount v,T.vertexRank v,payload v⟩

theorem number_intervals (id : V → Nat) (body : V → Target.Bits) (v : V) :
    intervalCheck (T.vertexRank v+1)
      ((T.children v).map (fun c => (id c,T.numbering id body c))) =
      some (T.vertexRank v + T.vertexCount v) := by
  have scan (xs : List V) {start stop : Nat} {slots : List Nat}
      (run : tourSlots T.first T.last start xs = some (slots,stop))
      (d : ∀ c ∈ xs, T.depth c = T.depth v+1) :
      intervalCheck ((start + T.depth v + 1)/2+1)
        (xs.map (fun c => (id c,T.numbering id body c))) =
        some ((stop + T.depth v + 1)/2+1) := by
    induction xs generalizing start stop slots with
    | nil =>
      have eq : start = stop := congrArg Prod.snd (Option.some.inj run)
      simp [intervalCheck,eq]
    | cons c cs ih =>
      obtain ⟨head,_,tail,next⟩ := tourSlots_cons_inv T.first T.last c cs run
      have count := T.vertexCount_span c
      have cpos : 0 < T.vertexCount c := by simp [vertexCount]
      have dc := d c (by simp)
      have firstRank : T.vertexRank c = (start+T.depth v+1)/2+1 := by
        unfold vertexRank
        omega
      have step : (start+T.depth v+1)/2+1+T.vertexCount c =
          ((T.last c+1)+T.depth v+1)/2+1 := by omega
      simp only [List.map_cons,intervalCheck]
      change (if T.vertexRank c == (start+T.depth v+1)/2+1 then
        intervalCheck ((start+T.depth v+1)/2+1+T.vertexCount c) _ else none) = _
      simp only [firstRank,beq_self_eq_true,reduceIte,step]
      exact ih next (fun z mem => d z (List.mem_cons_of_mem _ mem))
  have scanned := scan (T.children v) (T.accepted v) (fun _ h => T.depth_child h)
  have span := T.vertexCount_span v
  have cpos : 0 < T.vertexCount v := by simp [vertexCount]
  have eq : (T.last v+T.depth v+1)/2+1 = T.vertexRank v+T.vertexCount v := by
    unfold vertexRank
    omega
  rw [eq] at scanned
  exact scanned

noncomputable def preorder : PreorderTree V where
  root := T.root
  parent := T.parent
  depth := T.depth
  rank := T.vertexRank
  count := T.vertexCount
  size := T.graphSize
  root_depth := T.depth_root
  root_rank := T.root_rank
  root_count := T.root_count
  nonzero := fun v => by simp [vertexCount]
  parent_depth := fun _ ne => by rw [T.depth_parent ne]; omega
  children_tile := by
    intro v k hl hr
    have spec := interval_spec (T.number_intervals (fun _ => 0) (fun _ => []) v)
    obtain ⟨p,pm,pl,pr⟩ := spec.2.2.1 k (by omega) hr
    obtain ⟨c,cm,rfl⟩ := List.mem_map.mp pm
    exact ⟨c,(T.children_exact v c).mp cm |>.1,(T.children_exact v c).mp cm |>.2,pl,pr⟩
  child_inside := by
    intro c ne
    have spec := interval_spec (T.number_intervals (fun _ => 0) (fun _ => []) (T.parent c))
    have mem := (T.children_exact (T.parent c) c).mpr ⟨ne,rfl⟩
    have range := spec.2.1 (0,T.numbering (fun _ => 0) (fun _ => []) c) (List.mem_map.mpr ⟨c,mem,rfl⟩)
    exact ⟨by have h : T.vertexRank (T.parent c)+1 ≤ T.vertexRank c := range.1
              omega,range.2⟩
  child_unique := by
    intro c d k nc nd par cl cr dl dr
    -- The specification for intervals identifies occurrences of numbered children.
    -- Use a separating payload for this pair, without requiring a decidable vertex type.
    classical
    let tag (u : V) := if u = c then 0 else 1
    have cm := (T.children_exact (T.parent c) c).mpr ⟨nc,rfl⟩
    have dm := (T.children_exact (T.parent c) d).mpr ⟨nd,par.symm⟩
    have spec := interval_spec (T.number_intervals tag (fun _ => []) (T.parent c))
    have eq := spec.2.2.2 _ (List.mem_map.mpr ⟨c,cm,rfl⟩) _
      (List.mem_map.mpr ⟨d,dm,rfl⟩) k cl cr dl dr
    have tagEq := congrArg Prod.fst eq
    by_contra different
    simp [tag,Ne.symm different] at tagEq

theorem rank_injective : Function.Injective T.vertexRank := T.preorder.rank_bijection.1

theorem children_sorted_first (v : V) : (T.children v).Pairwise (fun a b => T.first a < T.first b) :=
  tourSlots_sorted _ _ _ (T.accepted v)

theorem first_injective : Function.Injective T.first := by
  intro u v eq
  apply T.unique_owner (T.facts u).start_mem
  simpa only [eq] using (T.facts v).start_mem

theorem children_nodup (v : V) : (T.children v).Nodup :=
  (T.children_sorted_first v).imp (fun {_ _} h eq => (Nat.ne_of_lt h) (congrArg T.first eq))

private theorem sort_children {key : V → Nat} (inj : Function.Injective key)
    (v : V) (xs : List V) (nd : xs.Nodup)
    (same : ∀ u, u ∈ xs ↔ u ∈ T.children v)
    (ordered : List.Sorted (fun a b => key a ≤ key b) (T.children v)) :
    xs.mergeSort (fun a b => key a ≤ key b) = T.children v := by
  letI : IsAntisymm V (fun a b => key a ≤ key b) := ⟨fun _ _ ab ba => inj (Nat.le_antisymm ab ba)⟩
  have sorted : List.Sorted (fun a b => key a ≤ key b) (xs.mergeSort (fun a b => key a ≤ key b)) := by
    have result := List.sorted_mergeSort (le := fun a b => decide (key a ≤ key b))
      (fun a b c ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
      (fun a b => by simpa using Nat.le_total (key a) (key b)) xs
    simpa only [decide_eq_true_eq] using result
  have perm : xs.Perm (T.children v) :=
    (List.perm_ext_iff_of_nodup nd (T.children_nodup v)).mpr same
  exact List.eq_of_perm_of_sorted ((List.mergeSort_perm xs _).trans perm) sorted ordered

private theorem children_sorted_rank (v : V) :
    (T.children v).Pairwise (fun a b => T.vertexRank a ≤ T.vertexRank b) := by
  apply (T.children_sorted_first v).imp_of_mem
  intro a b am bm h
  have da := T.depth_child am
  have db := T.depth_child bm
  unfold vertexRank
  omega

noncomputable def mark (v : V) : TourMark :=
  ⟨T.first v,T.last v,T.vertexRank (T.parent v)⟩

theorem recover_honest (v : V) (xs : List V)
    (childSeen : ∀ u ∈ T.children v, u ∈ xs)
    (parentSeen : v ≠ T.root → T.parent v ∈ xs)
    (nd : xs.Nodup) :
    recoverTour T.graphSize (T.vertexRank v) (T.mark v)
      (xs.map (fun u => (T.vertexRank u,T.mark u))) = some (T.slots v) := by
  classical
  let child (u : V) : Bool := decide (u ≠ T.root ∧ T.parent u = v)
  have sort : (xs.filter child).mergeSort (fun a b => T.first a ≤ T.first b) = T.children v := by
    apply T.sort_children T.first_injective _ _ (nd.filter _)
    · intro u
      simp only [List.mem_filter,child,decide_eq_true_eq,← T.children_exact]
      exact ⟨And.right,fun h => ⟨childSeen u h,h⟩⟩
    · exact (T.children_sorted_first v).imp (fun {_ _} h => Nat.le_of_lt h)
  let values (u : V) := (T.vertexRank u,T.mark u)
  have flag (u : V) : ((values u).1 != 1 && (values u).2.parent == T.vertexRank v) = child u := by
    simp only [values,mark,child]
    have a : T.vertexRank u = 1 ↔ u = T.root := by rw [← T.root_rank]; exact T.rank_injective.eq_iff
    have b : T.vertexRank (T.parent u) = T.vertexRank v ↔ T.parent u = v := T.rank_injective.eq_iff
    apply Bool.eq_iff_iff.mpr
    simp [a,b]
  have ordered : tourChildren (T.vertexRank v) (xs.map values) = (T.children v).map values := by
    unfold tourChildren
    rw [List.filter_map]
    change ((xs.filter (fun u => (values u).1 != 1 &&
      (values u).2.parent == T.vertexRank v)).map values).mergeSort _ = _
    simp only [flag]
    rw [← List.map_mergeSort (r := fun a b => decide (T.first a ≤ T.first b))
      (f := values) (fun _ _ _ _ => rfl), sort]
  have scan : tourSlots (fun p : Nat × TourMark => p.2.first) (fun p : Nat × TourMark => p.2.last)
      (T.mark v).first (tourChildren (T.vertexRank v) (xs.map values)) =
        some (T.slots v,(T.mark v).last) := by
    rw [ordered,tourSlots_map]
    exact T.accepted v
  change recoverTour T.graphSize (T.vertexRank v) (T.mark v) (xs.map values) = _
  by_cases root : v = T.root
  · subst v
    have length : T.size = 2*T.graphSize-1 := by
      obtain ⟨k,h⟩ := T.span_even T.root
      rw [T.root_last,T.root_first] at h
      unfold graphSize
      omega
    have rootScan : tourSlots (fun p : Nat × TourMark => p.2.first)
        (fun p : Nat × TourMark => p.2.last) 1 (tourChildren 1 (xs.map values)) =
        some (T.slots T.root,2*T.graphSize-1) := by
      simpa only [mark,T.root_first,T.root_last,T.root_rank,length] using scan
    simp [recoverTour,rootScan,mark,T.root_first,T.root_last,length,pure,bind,Option.bind]
  · have notOne : T.vertexRank v ≠ 1 := fun h => root (T.rank_injective (h.trans T.root_rank.symm))
    have parent : (xs.map values).any (fun p => p.1 == (T.mark v).parent) = true :=
      List.any_eq_true.mpr ⟨values (T.parent v),List.mem_map.mpr ⟨_,parentSeen root,rfl⟩,by simp [values,mark]⟩
    simp [recoverTour,notOne,parent,scan,pure,bind,Option.bind]

theorem numbering_honest (id : V → Nat) (ids : Function.Injective id)
    (payload : V → Target.Bits) (v : V) (xs : List V)
    (childSeen : ∀ u ∈ T.children v, u ∈ xs)
    (parentSeen : v ≠ T.root → T.parent v ∈ xs)
    (nd : xs.Nodup) :
    numberingOK (id v) (T.numbering id payload v)
      (xs.map (fun u => (id u,T.numbering id payload u))) = true := by
  classical
  let child (u : V) : Bool := decide (u ≠ T.root ∧ T.parent u = v)
  have sort : (xs.filter child).mergeSort (fun a b => T.vertexRank a ≤ T.vertexRank b) =
      T.children v := by
    apply T.sort_children T.rank_injective _ _ (nd.filter _)
    · intro u
      simp only [List.mem_filter,child,decide_eq_true_eq,← T.children_exact]
      exact ⟨And.right,fun h => ⟨childSeen u h,h⟩⟩
    · exact T.children_sorted_rank v
  let values (u : V) := (id u,T.numbering id payload u)
  have flag (u : V) : ((values u).2.parent == some (id v)) = child u := by
    by_cases root : u = T.root
    · simp [values,numbering,child,root]
    · have inj : id (T.parent u) = id v ↔ T.parent u = v := ids.eq_iff
      apply Bool.eq_iff_iff.mpr
      simp [values,numbering,child,root,inj]
  have sorted : numberedChildren (id v) (xs.map values) = (T.children v).map values := by
    unfold numberedChildren
    rw [List.filter_map]
    change ((xs.filter (fun u => (values u).2.parent == some (id v))).map values).mergeSort _ = _
    simp only [flag]
    rw [← List.map_mergeSort (r := fun a b => decide (T.vertexRank a ≤ T.vertexRank b))
      (f := values) (fun _ _ _ _ => rfl), sort]
  have agrees : (xs.map values).all (fun p =>
      p.2.root == (T.numbering id payload v).root && p.2.size == (T.numbering id payload v).size) = true := by
    apply List.all_eq_true.mpr
    rintro p mem
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem
    simp [values,numbering]
  let own := T.numbering id payload v
  change (xs.map values).all (fun p => p.2.root == own.root && p.2.size == own.size) = true at agrees
  have interval : intervalCheck (own.rank+1) (numberedChildren (id v) (xs.map values)) =
      some (own.rank+own.subtree) := by rw [sorted]; exact T.number_intervals id payload v
  have rank : 0 < own.rank := T.rank_positive v
  have count : 0 < own.subtree := by simp [own,numbering,vertexCount]
  have bounds : own.rank + own.subtree ≤ own.size + 1 := T.numbering_bounds v
  have parentOK :
      (if id v == own.root then own.parent.isNone && own.depth == 0 &&
        own.rank == 1 && own.subtree == own.size else
        own.depth > 0 && (xs.map values).any (fun (i,p) =>
          own.parent == some i && p.depth + 1 == own.depth)) = true := by
    by_cases root : v = T.root
    · subst v
      simp [own,numbering]
    · have notRoot : id v ≠ id T.root := fun e => root (ids e)
      have dep := T.depth_parent root
      have witness : (xs.map values).any (fun (i,p) =>
          own.parent == some i && p.depth + 1 == own.depth) = true :=
        List.any_eq_true.mpr ⟨values (T.parent v),List.mem_map.mpr ⟨_,parentSeen root,rfl⟩,
          by simp [values,own,numbering,root,dep]⟩
      have dpos : 0 < own.depth := (by change 0 < T.depth v; omega)
      have different : (id v == own.root) = false := by simpa [own,numbering] using notRoot
      simp [different,witness,dpos]
  change numberingOK (id v) own (xs.map values) = true
  unfold numberingOK
  simp only [parentOK,interval,agrees,rank,count,bounds,decide_true,beq_self_eq_true,Bool.and_self]

theorem graphSize_contour : T.size = 2*T.graphSize-1 := by
  obtain ⟨k,h⟩ := T.span_even T.root
  rw [T.root_last,T.root_first] at h
  unfold graphSize
  omega

theorem mark_fits (v : V) :
    (T.mark v).first ≤ T.size ∧ (T.mark v).last ≤ T.size ∧ (T.mark v).parent ≤ T.graphSize := by
  have bound := T.numbering_bounds (T.parent v)
  have ge : 0 < T.vertexCount (T.parent v) := by simp [vertexCount]
  exact ⟨(T.position_range (T.facts v).start_mem).2,(T.position_range (T.facts v).stop_mem).2,
    by change T.vertexRank (T.parent v) ≤ T.graphSize; omega⟩

theorem graphSize_eq_card [Fintype V] : T.graphSize = Fintype.card V := by
  obtain ⟨unique,range⟩ := T.preorder.rank_bijection
  change Function.Injective T.vertexRank at unique
  change ∀ k, (∃ v, T.vertexRank v = k) ↔ 1 ≤ k ∧ k ≤ T.graphSize at range
  let f (v : V) : Fin T.graphSize :=
    ⟨T.vertexRank v-1,by
      obtain ⟨lo,hi⟩ := (range _).mp ⟨v,rfl⟩
      omega⟩
  have inj : Function.Injective f := by
    intro v w eq
    have h := congrArg Fin.val eq
    change T.vertexRank v - 1 = T.vertexRank w - 1 at h
    have vp := T.rank_positive v
    have wp := T.rank_positive w
    exact unique (by omega)
  have sur : Function.Surjective f := by
    intro i
    obtain ⟨v,eq⟩ := (range (i.val+1)).mpr ⟨by omega,by have := i.isLt; omega⟩
    exact ⟨v,Fin.ext (show T.vertexRank v-1 = i.val by omega)⟩
  simpa using (Fintype.card_congr (Equiv.ofBijective f ⟨inj,sur⟩)).symm

end TourTree



#print axioms TourTree.preorder
end K5Audit.Local
