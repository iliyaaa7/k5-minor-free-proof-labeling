import OuterplanarVerifier

namespace K5Audit

variable {n : Nat} {adj : Nat → Nat → Prop}

/-- Add a sentinel edge outside the whole linear order. -/
private def covers (n : Nat) (adj : Nat → Nat → Prop) (v a b : Nat) : Prop :=
  a < v ∧ v < b ∧ (adj a b ∨ (a = 0 ∧ b = n + 1))

private theorem exists_cover (n : Nat) (adj : Nat → Nat → Prop) (v : Nat)
    (lo : 0 < v) (hi : v ≤ n) : ∃ k a b, covers n adj v a b ∧ b-a = k :=
  ⟨n+1,0,n+1,⟨lo,by omega,Or.inr ⟨rfl,rfl⟩⟩,by simp⟩

private noncomputable def smallestCover (n : Nat) (adj : Nat → Nat → Prop) (v : Nat) :
    Nat × Nat := by
  classical
  by_cases inRange : 0 < v ∧ v ≤ n
  · let minWidth := Nat.find (exists_cover n adj v inRange.1 inRange.2)
    have witness : ∃ a b, covers n adj v a b ∧ b-a = minWidth :=
      Nat.find_spec (exists_cover n adj v inRange.1 inRange.2)
    let a := Classical.choose witness
    let b := Classical.choose (Classical.choose_spec witness)
    exact (a,b)
  · exact (0,n+1)

private theorem smallestCover_spec (v : Nat) (lo : 0 < v) (hi : v ≤ n) :
    covers n adj v (smallestCover n adj v).1 (smallestCover n adj v).2 ∧
    ∀ a b, covers n adj v a b →
      (smallestCover n adj v).2 - (smallestCover n adj v).1 ≤ b-a := by
  classical
  unfold smallestCover
  rw [dif_pos ⟨lo,hi⟩]
  have h := Classical.choose_spec (Classical.choose_spec
    (Nat.find_spec (exists_cover n adj v lo hi)))
  refine ⟨h.1,fun a b hc => ?_⟩
  rw [h.2]
  exact Nat.find_min' (exists_cover n adj v lo hi) ⟨a,b,hc,rfl⟩

theorem pathChecks_of_nonCrossing (symm : ∀ ⦃u v⦄, adj u v → adj v u)
    (domain : ∀ ⦃u v⦄, adj u v → 0 < u ∧ u ≤ n)
    (spine : ∀ u, 0 < u → u < n → adj u (u+1))
    (noCross : ∀ a b c d, ¬ Crossing adj a b c d) :
    ∃ interval : Nat → Nat × Nat, PathChecks n adj interval ∧
      ∀ v, 0 < v → v ≤ n → (interval v).1 < v ∧ v < (interval v).2 ∧ (interval v).2 ≤ n+1 := by
  classical
  let I := smallestCover n adj
  have info (u : Nat) (lo : 0 < u) (hi : u ≤ n) :
      covers n adj u (I u).1 (I u).2 ∧
        ∀ a b, covers n adj u a b → (I u).2 - (I u).1 ≤ b-a :=
    smallestCover_spec (adj := adj) u lo hi
  have bounds (u v : Nat) (e : adj u v) : (I u).1 ≤ v ∧ v ≤ (I u).2 := by
    obtain ⟨ulo,uhi⟩ := domain e
    obtain ⟨vlo,vhi⟩ := domain (symm e)
    have spec := (info u ulo uhi).1
    obtain ⟨l,r,edge | ⟨zero,last⟩⟩ := spec
    · constructor
      · by_contra! h
        exact noCross v (I u).1 u (I u).2 ⟨h,l,r,symm e,edge⟩
      · by_contra! h
        exact noCross (I u).1 u (I u).2 v ⟨l,r,h,edge,e⟩
    · omega
  have interval_eq (v a b : Nat) (lo : 0 < v) (hi : v ≤ n)
      (ab : covers n adj v a b)
      (subset : ∀ x y, covers n adj v x y → x ≤ a ∧ b ≤ y) : I v = (a,b) := by
    obtain ⟨contain,minimal⟩ := info v lo hi
    obtain ⟨x,y⟩ := subset _ _ contain
    have length := minimal a b ab
    apply Prod.ext
    · change (I v).1 = a
      obtain ⟨left,right,_⟩ := ab
      obtain ⟨l,r,_⟩ := contain
      omega
    · change (I v).2 = b
      obtain ⟨left,right,_⟩ := ab
      obtain ⟨l,r,_⟩ := contain
      omega
  refine ⟨I,⟨@symm,fun {_ _} e => ⟨(domain e).1,(domain e).2,(domain (symm e)).1,(domain (symm e)).2⟩,
    spine,bounds,?_,?_,?_⟩,?_⟩
  · intro u v w uv vw e ew gap
    apply interval_eq v u w (domain (symm e)).1 (domain (symm e)).2 ⟨uv,vw,Or.inl ew⟩
    rintro a b ⟨av,vb,edge | ⟨a0,bn⟩⟩
    · have au : a ≤ u := by
        by_contra! bad
        exact noCross u a v b ⟨bad,av,vb,e,edge⟩
      refine ⟨au,?_⟩
      by_contra! bw
      rcases lt_or_eq_of_le au with strict | eq
      · exact noCross a u b w ⟨strict,by omega,bw,edge,ew⟩
      · subst a
        exact gap b vb bw edge
    · have := (domain (symm ew)).2
      omega
  · intro u v w uv vw eu ev gap
    apply interval_eq v u w (domain (symm ev)).1 (domain (symm ev)).2 ⟨uv,vw,Or.inl (symm eu)⟩
    rintro a b ⟨av,vb,edge | ⟨a0,bn⟩⟩
    · have wb : w ≤ b := by
        by_contra! bad
        exact noCross a v b w ⟨av,vb,bad,edge,symm ev⟩
      refine ⟨?_,wb⟩
      by_contra! ua
      rcases lt_or_eq_of_le wb with strict | eq
      · exact noCross u a w b ⟨ua,by omega,strict,symm eu,edge⟩
      · subst b
        exact gap a ua av (symm edge)
    · have := (domain eu).2
      omega
  · intro u v uv edge maximal minimal
    have rangeU := domain edge
    have rangeV := domain (symm edge)
    obtain ⟨coverU,minU⟩ := info u rangeU.1 rangeU.2
    obtain ⟨coverV,minV⟩ := info v rangeV.1 rangeV.2
    have transfer (a b : Nat) : covers n adj u a b ↔ covers n adj v a b := by
      constructor
      · rintro ⟨au,ub,ab | sentinel⟩
        · have vb : v < b := by
            by_contra! h
            rcases lt_or_eq_of_le h with strict | eq
            · exact noCross a u b v ⟨au,ub,strict,ab,edge⟩
            · subst b
              have impossible := minimal a (symm ab)
              omega
          exact ⟨by omega,vb,Or.inl ab⟩
        · exact ⟨by omega,by omega,Or.inr sentinel⟩
      · rintro ⟨av,vb,ab | sentinel⟩
        · have au : a < u := by
            by_contra! h
            rcases lt_or_eq_of_le h with strict | eq
            · exact noCross u a v b ⟨strict,av,vb,edge,ab⟩
            · subst a
              have impossible := maximal b ab
              omega
          exact ⟨au,by omega,Or.inl ab⟩
        · exact ⟨by omega,by omega,Or.inr sentinel⟩
    have narrowU := minU _ _ ((transfer _ _).mpr coverV)
    have narrowV := minV _ _ ((transfer _ _).mp coverU)
    obtain ⟨al,ar,ae⟩ := coverU
    obtain ⟨bl,br,be⟩ := coverV
    have bu := ((transfer _ _).mpr ⟨bl,br,be⟩).1
    have bu' := ((transfer _ _).mpr ⟨bl,br,be⟩).2.1
    have sameL : (I u).1 = (I v).1 := by
      by_contra ne
      rcases lt_or_gt_of_ne ne with lt | gt
      · have rr : (I u).2 < (I v).2 := by omega
        rcases ae with aEdge | outer <;> rcases be with bEdge | outer'
        · exact noCross _ _ _ _ ⟨lt,by omega,rr,aEdge,bEdge⟩
        · omega
        · have limit := (domain (symm bEdge)).2
          omega
        · omega
      · have rr : (I v).2 < (I u).2 := by omega
        rcases ae with aEdge | outer <;> rcases be with bEdge | outer'
        · exact noCross _ _ _ _ ⟨gt,by omega,rr,bEdge,aEdge⟩
        · have limit := (domain (symm aEdge)).2
          omega
        · omega
        · omega
    exact Prod.ext sameL (by omega)
  · intro v lo hi
    obtain ⟨l,r,b | ⟨_,h⟩⟩ := (info v lo hi).1
    · have lim := (domain (symm b)).2
      exact ⟨l,r,by omega⟩
    · exact ⟨l,r,by omega⟩

open Local Target

theorem pathVertexCheck_complete {I : Nat → Nat × Nat}
    (P : PathChecks n adj I)
    (ranges : ∀ u, 0 < u → u ≤ n → (I u).1 < u ∧ u < (I u).2)
    (data : Nat → PathLabel) (intervalEq : ∀ u, (data u).interval = I u)
    (extrema : ∀ u v, adj u v →
      adj u (data u).least ∧ adj u (data u).greatest ∧
        (data u).least ≤ v ∧ v ≤ (data u).greatest)
    (u : Nat) (lo : 0 < u) (hi : u ≤ n) (view : List (Nat × PathLabel))
    (exact : ∀ v c, (v,c) ∈ view ↔ adj u v ∧ c = data v) :
    pathVertexCheck n u (data u) view = true := by
  let has i := view.any (fun p => p.1 == i)
  have joined {v : Nat} (e : adj u v) : has v = true :=
    List.any_eq_true.mpr ⟨(v,data v),(exact _ _).mpr ⟨e,rfl⟩,by simp⟩
  have limits := ranges u lo hi
  rw [← intervalEq u] at limits
  have pred : (u == 1 || has (u-1)) = true := by
    by_cases first : u = 1
    · simp [first]
    · have h := P.spine (u-1) (by omega) (by omega)
      have predEdge : adj u (u-1) := by
        have eq : u-1+1 = u := by omega
        exact P.symmetric (eq ▸ h)
      simp [joined predEdge]
  have next : (u == n || has (u+1)) = true := by
    by_cases last : u = n
    · simp [last]
    · simp [joined (P.spine u lo (by omega))]
  have extremes : (view.isEmpty || (has (data u).least && has (data u).greatest)) = true := by
    cases hv : view with
    | nil => simp
    | cons h tail =>
      have mem : h ∈ view := by simp [hv]
      have h := extrema u h.1 ((exact _ _).mp mem).1
      simp only [joined h.1,joined h.2.1,Bool.and_self,Bool.or_true]
  have consecutive {a b : Nat} (h : follows view a b = true) :
      a < b ∧ ∀ z, a < z → z < b → ¬ adj u z := by
    simp only [follows,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.not_eq_true'] at h
    refine ⟨h.1,fun z az zb e => ?_⟩
    have hz : (view.any (fun p => a < p.1 && p.1 < b)) = true :=
      List.any_eq_true.mpr ⟨(z,data z),(exact _ _).mpr ⟨e,rfl⟩,by simp [az,zb]⟩
    simp [hz] at h
  simp only [pathVertexCheck,Bool.and_eq_true_iff,decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨lo,hi,limits⟩,pred⟩,next⟩,extremes⟩,?_⟩
  apply List.all_eq_true.mpr
  rintro ⟨a,code⟩ hm
  obtain ⟨edge,rfl⟩ := (exact a code).mp hm
  obtain ⟨_,_,aLo,aHi⟩ := P.endpoints edge
  obtain ⟨ll,rr⟩ := P.contains edge
  obtain ⟨_,_,min,max⟩ := extrema u a edge
  have bounds : 0 < a ∧ a ≤ n ∧ (data u).lower ≤ a ∧ a ≤ (data u).upper := by
    exact ⟨aLo,aHi,by simpa [← intervalEq u] using ll,by simpa [← intervalEq u] using rr⟩
  simp only [Bool.and_eq_true_iff,decide_eq_true_eq]
  refine ⟨⟨⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2,min,max⟩,?_⟩,?_⟩
  · by_cases eq : u < a ∧ a = (data u).greatest ∧ u = (data a).least
    · have h := P.mutualExtreme u a eq.1 edge
        (fun w e => eq.2.1 ▸ (extrema u w e).2.2.2)
        (fun w e => eq.2.2 ▸ (extrema a w e).2.2.1)
      simp [intervalEq,h]
    · have off : (u < a && a == (data u).greatest && u == (data a).least) = false := by
        cases h : (u < a && a == (data u).greatest && u == (data a).least)
        · rfl
        · exact (eq (by simpa [Bool.and_eq_true_iff,and_assoc] using h)).elim
      simp [off]
  · apply List.all_eq_true.mpr
    rintro ⟨b,code⟩ bm
    obtain ⟨other,rfl⟩ := (exact b code).mp bm
    simp only [Bool.and_eq_true_iff]
    constructor
    · by_cases h : u < a ∧ follows view a b = true
      · obtain ⟨ab,gap⟩ := consecutive h.2
        simp [intervalEq,P.rightConsecutive u a b h.1 ab edge other gap]
      · have off : (u < a && follows view a b) = false := by
          cases test : (u < a && follows view a b)
          · rfl
          · exact (h (by simpa only [Bool.and_eq_true_iff,decide_eq_true_eq] using test)).elim
        simp [off]
    · by_cases h : b < u ∧ follows view a b = true
      · obtain ⟨ab,gap⟩ := consecutive h.2
        simp [intervalEq,P.leftConsecutive a b u ab h.1 edge other gap]
      · have off : (b < u && follows view a b) = false := by
          cases test : (b < u && follows view a b)
          · rfl
          · exact (h (by simpa only [Bool.and_eq_true_iff,decide_eq_true_eq] using test)).elim
        simp [off]

theorem boundedPathLabels_of_nonCrossing (symm : ∀ ⦃u v⦄, adj u v → adj v u)
    (domain : ∀ ⦃u v⦄, adj u v → 0 < u ∧ u ≤ n)
    (spine : ∀ u, 0 < u → u < n → adj u (u+1))
    (noCross : ∀ a b c d, ¬ Crossing adj a b c d) :
    ∃ (I : Nat → Nat × Nat) (lab : Nat → PathLabel), PathChecks n adj I ∧
      (∀ u, 0 < u → u ≤ n → (I u).1 < u ∧ u < (I u).2) ∧
      (∀ u, (lab u).interval = I u) ∧
      (∀ u v, adj u v → adj u (lab u).least ∧ adj u (lab u).greatest ∧
        (lab u).least ≤ v ∧ v ≤ (lab u).greatest) ∧
      ∀ u, 0 < u → u ≤ n → (lab u).lower ≤ n+1 ∧ (lab u).upper ≤ n+1 ∧
        (lab u).least ≤ n+1 ∧ (lab u).greatest ≤ n+1 := by
  classical
  obtain ⟨I,checks,range⟩ := pathChecks_of_nonCrossing symm domain spine noCross
  let ns (u : Nat) := (Finset.range (n+1)).filter (adj u)
  have memNs (u v : Nat) : v ∈ ns u ↔ adj u v := by
    simp only [ns,Finset.mem_filter,Finset.mem_range]
    exact ⟨And.right,fun e => ⟨by have := (domain (symm e)).2; omega,e⟩⟩
  let least (u : Nat) := if h : (ns u).Nonempty then (ns u).min' h else 0
  let greatest (u : Nat) := if h : (ns u).Nonempty then (ns u).max' h else 0
  let lab (u : Nat) : PathLabel := ⟨(I u).1,(I u).2,least u,greatest u⟩
  have extrema (u v : Nat) (e : adj u v) :
      adj u (least u) ∧ adj u (greatest u) ∧ least u ≤ v ∧ v ≤ greatest u := by
    have mem := (memNs u v).mpr e
    have ne : (ns u).Nonempty := ⟨v,mem⟩
    simp only [least,greatest,dif_pos ne]
    exact ⟨(memNs _ _).mp (Finset.min'_mem _ _),(memNs _ _).mp (Finset.max'_mem _ _),
      Finset.min'_le _ _ mem,Finset.le_max' _ _ mem⟩
  have extBound (u : Nat) : least u ≤ n ∧ greatest u ≤ n := by
    by_cases ne : (ns u).Nonempty
    · obtain ⟨v,hv⟩ := ne
      have ex := extrema u v ((memNs _ _).mp hv)
      exact ⟨(domain (symm ex.1)).2,(domain (symm ex.2.1)).2⟩
    · simp [least,greatest,ne]
  refine ⟨I,lab,checks,fun u lo hi => ⟨(range u lo hi).1,(range u lo hi).2.1⟩,
    fun _ => rfl,extrema,?_⟩
  intro u lo hi
  have interval := range u lo hi
  have limits := extBound u
  exact ⟨by change (I u).1 ≤ n+1; omega,interval.2.2,limits.1.trans (by omega),
    limits.2.trans (by omega)⟩

theorem pathOuterplanarVerifier_complete (symm : ∀ ⦃u v⦄, adj u v → adj v u)
    (domain : ∀ ⦃u v⦄, adj u v → 0 < u ∧ u ≤ n)
    (spine : ∀ u, 0 < u → u < n → adj u (u+1))
    (noCross : ∀ a b c d, ¬ Crossing adj a b c d) :
    ∃ code : Nat → Bits, ∀ u, 0 < u → u ≤ n →
      (code u).length ≤ 12 * (Nat.log2 (n+1) + 1) ∧
      ∀ neighbors : List Nat, (∀ v, v ∈ neighbors ↔ adj u v) →
        pathOuterplanarVerifier n u (code u) (neighbors.map (fun v => (v,code v))) = true := by
  obtain ⟨I,lab,checks,range,labInterval,extrema,bounds⟩ :=
    boundedPathLabels_of_nonCrossing symm domain spine noCross
  have decodes (xs : List Nat) :
      (xs.map (fun v => (v,encodePathLabel (lab v)))).mapM
        (fun p => (decodePathLabel p.2).map (fun c => (p.1,c))) =
        some (xs.map (fun v => (v,lab v))) := by
    induction xs with
    | nil => rfl
    | cons h t ih =>
      simp [List.mapM_cons,pathLabel_decode_encode,ih,pure,bind,Option.bind]
  refine ⟨fun u => encodePathLabel (lab u),fun u lo hi => ⟨?_,?_⟩⟩
  · have lim := bounds u lo hi
    have single (v : Nat) (bound : v ≤ n+1) :
        (Codec.encode v).length ≤ 3 * (Nat.log2 (n+1) + 1) := by
      have enc := Codec.length_encode v
      have log : Nat.log2 v ≤ Nat.log2 (n+1) := by
        by_cases zero : v = 0
        · simp [zero]
        · exact (Nat.le_log2 (by omega : n+1 ≠ 0)).mpr
            ((Nat.log2_self_le zero).trans bound)
      omega
    have l := single (lab u).lower lim.1
    have r := single (lab u).upper lim.2.1
    have a := single (lab u).least lim.2.2.1
    have b := single (lab u).greatest lim.2.2.2
    simp only [encodePathLabel,List.flatMap_cons,List.flatMap_nil,List.length_append,
      List.append_nil]
    omega
  · intro neighbors exactN
    have exactView (v : Nat) (c : PathLabel) :
        (v,c) ∈ neighbors.map (fun w => (w,lab w)) ↔ adj u v ∧ c = lab v := by
      simp only [List.mem_map,Prod.mk.injEq]
      constructor
      · rintro ⟨w,mem,rfl,rfl⟩
        exact ⟨(exactN _).mp mem,rfl⟩
      · rintro ⟨e,rfl⟩
        exact ⟨v,(exactN _).mpr e,rfl,rfl⟩
    have accepts := pathVertexCheck_complete checks range lab labInterval extrema u lo hi _ exactView
    simp [pathOuterplanarVerifier,pathLabel_decode_encode,decodes,bind,Option.bind,accepts,pure]

#print axioms pathChecks_of_nonCrossing
#print axioms pathVertexCheck_complete
#print axioms pathOuterplanarVerifier_complete
end K5Audit
