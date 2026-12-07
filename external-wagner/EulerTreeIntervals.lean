import EulerTreeCut
import ContourExtraction

namespace K5Audit.Local.ExternalWagner

open SimpleGraph

private theorem root_side {V : Type} {T : SimpleGraph V} (conn : T.Connected)
    (u v r : V) :
    (T.deleteEdges {s(u,v)}).Reachable r u ∨ (T.deleteEdges {s(u,v)}).Reachable r v := by
  let G := T.deleteEdges {s(u,v)}
  obtain ⟨p⟩ := conn u r
  have move {a b : V} (p : T.Walk a b) :
      (G.Reachable u a ∨ G.Reachable v a) → (G.Reachable u b ∨ G.Reachable v b) := by
    induction p with
    | nil => exact id
    | @cons a b c edge rest ih =>
      intro earlier
      apply ih
      by_cases h : s(a,b) = s(u,v)
      · rcases Sym2.eq_iff.mp h with ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact Or.inr Reachable.rfl
        · exact Or.inl Reachable.rfl
      · have retained : G.Adj a b := deleteEdges_adj.mpr ⟨edge,by simpa using h⟩
        exact earlier.imp (fun q => q.trans retained.reachable) (fun q => q.trans retained.reachable)
  exact (move p (Or.inl Reachable.rfl)).imp Reachable.symm Reachable.symm

/-- An Euler walk of a finite tree determines the ordered rooted traversal. -/
theorem euler_tree_intervals : EulerTreeIntervals := by
  classical
  intro V _ _ T k visit tree closed along once
  let root := visit 1
  have occurs (w : V) : ∃ i : Nat, 1 ≤ i ∧ i ≤ k+1 ∧ visit i = w := by
    by_cases same : w = root
    · exact ⟨1,by omega,by omega,same.symm⟩
    · obtain ⟨p⟩ := tree.connected w root
      cases p with
      | nil => exact (same rfl).elim
      | @cons _ y _ adj _ =>
        obtain ⟨i,⟨low,high,eq,_⟩,_⟩ := once w y adj
        exact ⟨i,low,by omega,eq⟩
  let valid (w : V) (i : Nat) := 1 ≤ i ∧ i ≤ k+1 ∧ visit i = w
  let first (w : V) := Nat.find (occurs w)
  have revOccurs (w : V) : ∃ j, valid w (k+1-j) := by
    obtain ⟨i,li,hi,eq⟩ := occurs w
    refine ⟨k+1-i,?_⟩
    rw [show k+1-(k+1-i)=i by omega]
    exact ⟨li,hi,eq⟩
  let last (w : V) := k+1 - Nat.find (revOccurs w)
  have fSpec (w : V) : valid w (first w) := Nat.find_spec (occurs w)
  have fMin (w : V) (i : Nat) (h : valid w i) : first w ≤ i := Nat.find_min' (occurs w) h
  have lSpec (w : V) : valid w (last w) := Nat.find_spec (revOccurs w)
  have lMax (w : V) (i : Nat) (h : valid w i) : i ≤ last w := by
    have right := h.2.1
    have seen : valid w (k+1-(k+1-i)) := by rwa [show k+1-(k+1-i)=i by omega]
    have le := Nat.find_min' (revOccurs w) seen
    change i ≤ k+1 - Nat.find (revOccurs w)
    omega
  have firstRoot : first root = 1 :=
    le_antisymm (fMin _ 1 ⟨by omega,by omega,rfl⟩) (fSpec root).1
  have lastRoot : last root = k+1 :=
    le_antisymm (lSpec root).2.1 (lMax _ _ ⟨by omega,by omega,closed.symm⟩)
  let parent (w : V) := visit (first w - 1)
  have fNonroot (w : V) (ne : w ≠ root) : 1 < first w := by
    have low := (fSpec w).1
    have hit := (fSpec w).2.2
    by_contra! h
    rw [show first w = 1 by omega] at hit
    exact ne hit.symm
  have pEdge (w : V) (ne : w ≠ root) : T.Adj (parent w) w := by
    have low := fNonroot w ne
    have high := (fSpec w).2.1
    have adj := along (first w-1) (by omega) (by omega)
    rw [show first w-1+1=first w by omega,(fSpec w).2.2] at adj
    exact adj
  have orient {p c : V} (edge : T.Adj p c)
      (side : (T.deleteEdges {s(p,c)}).Reachable root p) :
      c ≠ root ∧ parent c = p ∧ visit (last c+1) = p ∧
      ∀ i, 1 ≤ i → i ≤ k+1 →
        ((T.deleteEdges {s(p,c)}).Reachable c (visit i) ↔ first c ≤ i ∧ i ≤ last c) := by
    obtain ⟨a,b,la,ab,hb,pa,ac,bc,bp,period⟩ :=
      euler_tree_cut_interval tree k visit along once edge side
    have fc : first c = a+1 := by
      have upper := fMin c (a+1) ⟨by omega,by omega,ac⟩
      have h := (period (first c) (fSpec c).1 (fSpec c).2.1).mp (by
        rw [(fSpec c).2.2])
      omega
    have lc : last c = b := by
      have lower := lMax c b ⟨by omega,by omega,bc⟩
      have h := (period (last c) (lSpec c).1 (lSpec c).2.1).mp (by
        rw [(lSpec c).2.2])
      omega
    have nonroot : c ≠ root := by
      intro eq
      rw [eq,firstRoot] at fc
      omega
    refine ⟨nonroot,?_,lc.symm ▸ bp,?_⟩
    · unfold parent
      rwa [fc,show a+1-1=a by omega]
    · intro i li hi
      rw [period i li hi,fc,lc]
      omega
  have parent_orientation (c : V) (ne : c ≠ root) :
      (T.deleteEdges {s(parent c,c)}).Reachable root (parent c) := by
    rcases root_side tree.connected (parent c) c root with good | bad
    · exact good
    · have h : (T.deleteEdges {s(c,parent c)}).Reachable root c := by
        simpa [Sym2.eq_swap] using bad
      have info := orient (pEdge c ne).symm h
      have fcl := fNonroot c ne
      have earlier := fMin (parent c) (first c-1)
        ⟨by omega,by have := (fSpec c).2.1; omega,rfl⟩
      have pNe : parent c ≠ root := info.1
      have high := (fSpec (parent c)).2.1
      have h' := fMin c (first (parent c)-1)
        ⟨by have := fNonroot (parent c) pNe; omega,by omega,info.2.1⟩
      omega
  have arc (u v : V) (adj : T.Adj u v) :
      (u ≠ root ∧ parent u = v) ∨ (v ≠ root ∧ parent v = u) := by
    rcases root_side tree.connected u v root with h | h
    · exact Or.inr ⟨(orient adj h).1,(orient adj h).2.1⟩
    · have h' : (T.deleteEdges {s(v,u)}).Reachable root v := by
        simpa [Sym2.eq_swap] using h
      exact Or.inl ⟨(orient adj.symm h').1,(orient adj.symm h').2.1⟩
  have childFacts (p c : V) (ne : c ≠ root) (pc : parent c = p) :
      first p < first c ∧ last c < last p ∧ visit (last c+1) = p ∧
      ∀ i, 1 ≤ i → i ≤ k+1 → first c ≤ i → i ≤ last c → visit i ≠ p := by
    have side := parent_orientation c ne
    have adj := pEdge c ne
    have info := orient adj side
    have low := fNonroot c ne
    have high := (fSpec c).2.1
    have fP := fMin p (first c - 1) ⟨by omega,by omega,pc⟩
    have lC : last c ≤ k := by
      obtain ⟨a,b,lo,cut,hi,_,_,_,_,period⟩ :=
        euler_tree_cut_interval tree k visit along once adj side
      have inside := (period (last c) (lSpec c).1 (lSpec c).2.1).mp (by
        rw [(lSpec c).2.2])
      omega
    have lastAt : visit (last c+1) = p := info.2.2.1.trans pc
    have lP := lMax p (last c+1) ⟨by omega,by omega,lastAt⟩
    refine ⟨by omega,by omega,lastAt,?_⟩
    intro i i₁ ik lo hi eq
    have reaches := (info.2.2.2 i i₁ ik).mpr ⟨lo,hi⟩
    have bridge := isBridge_iff.mp ((isAcyclic_iff_forall_isBridge.mp tree.isAcyclic) adj)
    rw [eq,← pc] at reaches
    exact bridge reaches.symm
  have nextChild (p : V) (i : Nat) (lo : first p ≤ i) (hi : i < last p) (owner : visit i = p) :
      ∃ c, c ≠ root ∧ parent c = p ∧ first c = i+1 := by
    let c := visit (i+1)
    have low := (fSpec p).1
    have high := (lSpec p).2.1
    have adj : T.Adj p c := owner ▸ along i (by omega) (by omega)
    rcases arc p c adj with ⟨pNe,pc⟩ | ⟨cNe,cp⟩
    · have lastVisit := (orient (pEdge p pNe) (parent_orientation p pNe)).2.2.1
      have endIndex := (lSpec p).2.2
      have no : last p ≤ k := by
        by_contra! h
        rw [show last p = k+1 by omega,← closed] at endIndex
        exact pNe endIndex.symm
      obtain ⟨j,_,unique⟩ := once p c adj
      have eq := (unique i ⟨by omega,by omega,owner,rfl⟩).trans
        (unique (last p) ⟨(lSpec p).1,no,endIndex,lastVisit.trans pc⟩).symm
      omega
    · have upper := fMin c (i+1) ⟨by omega,by omega,rfl⟩
      have lower : i < first c := by
        by_contra! h
        have leLast := lMax c (i+1) ⟨by omega,by omega,rfl⟩
        exact (childFacts p c cNe cp).2.2.2 i (by omega) (by omega) h (by omega) owner
      exact ⟨c,cNe,cp,by omega⟩
  -- Scan the visits to a vertex, jumping past each complete child excursion.
  have scan (p : V) (i : Nat) (lo : first p ≤ i) (hi : i ≤ last p) (owner : visit i = p) :
      ∃ children slots, tourSlots first last i children = some (slots,last p) ∧
        (∀ c, c ∈ children ↔ c ≠ root ∧ parent c = p ∧ i < first c) ∧
        (∀ j, j ∈ slots ↔ i ≤ j ∧ j ≤ last p ∧ visit j = p) := by
    have go (fuel : Nat) : ∀ i : Nat, last p - i = fuel → first p ≤ i → i ≤ last p →
        visit i = p →
        ∃ children slots, tourSlots first last i children = some (slots,last p) ∧
          (∀ c, c ∈ children ↔ c ≠ root ∧ parent c = p ∧ i < first c) ∧
          (∀ j, j ∈ slots ↔ i ≤ j ∧ j ≤ last p ∧ visit j = p) := by
      induction fuel using Nat.strong_induction_on with
      | h fuel ih =>
        intro i fuelEq lo hi owner
        by_cases finish : i = last p
        · subst i
          refine ⟨[],[last p],rfl,?_,?_⟩
          · intro c
            simp only [List.not_mem_nil,false_iff]
            rintro ⟨cn,cp,lt⟩
            have facts := childFacts p c cn cp
            have le := fMin c (last c) (lSpec c)
            omega
          · intro j
            simp only [List.mem_singleton]
            constructor
            · rintro rfl; exact ⟨le_rfl,le_rfl,(lSpec p).2.2⟩
            · rintro ⟨left,right,_⟩; omega
        · obtain ⟨c,cn,cp,fc⟩ := nextChild p i lo (by omega) owner
          have facts := childFacts p c cn cp
          have cLast := fMin c (last c) (lSpec c)
          obtain ⟨children,slots,accepted,childrenMem,slotMem⟩ :=
            ih (last p-(last c+1)) (by omega) (last c+1) rfl (by omega) (by omega) facts.2.2.1
          refine ⟨c::children,i::slots,?_,?_,?_⟩
          · simp [tourSlots,fc,show i < last c by omega,accepted]
          · intro w
            rw [List.mem_cons,childrenMem]
            constructor
            · rintro (rfl | ⟨wn,wp,wgt⟩)
              · exact ⟨cn,cp,by omega⟩
              · exact ⟨wn,wp,by omega⟩
            · rintro ⟨wn,wp,gt⟩
              by_cases eq : w = c
              · exact Or.inl eq
              · refine Or.inr ⟨wn,wp,?_⟩
                by_contra! bound
                have atOwner : visit (first w-1) = p := wp
                have wLower : first c ≤ first w-1 := by
                  have neq : first w ≠ first c := fun h =>
                    eq ((fSpec w).2.2.symm.trans (h ▸ (fSpec c).2.2))
                  omega
                exact facts.2.2.2 _ (by have := (fSpec c).1; omega)
                  (by have := (lSpec c).2.1; omega) wLower (by omega) atOwner
          · intro j
            rw [List.mem_cons,slotMem]
            constructor
            · rintro (rfl | ⟨jl,jh,jo⟩)
              · exact ⟨le_rfl,hi,owner⟩
              · exact ⟨by omega,jh,jo⟩
            · rintro ⟨jl,jh,jo⟩
              by_cases eq : j = i
              · exact Or.inl eq
              · refine Or.inr ⟨?_,jh,jo⟩
                by_contra! jsmall
                exact facts.2.2.2 _ (by have := (fSpec c).1; omega)
                  (by have := (lSpec c).2.1; omega) (by omega) (by omega) jo
    exact go _ i rfl lo hi owner
  choose children slots accepted childrenMem slotMem using
    fun p => scan p (first p) le_rfl (fMin p (last p) (lSpec p)) (fSpec p).2.2
  have exactChildren (p c : V) : c ∈ children p ↔ c ≠ root ∧ parent c = p := by
    rw [childrenMem]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,
      fun ⟨cn,cp⟩ => ⟨cn,cp,(childFacts p c cn cp).1⟩⟩
  let C : TourTree V :=
    ⟨root,first,last,parent,children,slots,k+1,firstRoot,lastRoot,exactChildren,accepted⟩
  refine ⟨C,?_,?_⟩
  · intro u v
    change T.Adj u v ↔ u ∈ children v ∨ v ∈ children u
    rw [exactChildren,exactChildren]
    exact ⟨arc u v,fun h => h.elim
      (fun ⟨un,up⟩ => up ▸ (pEdge u un).symm)
      (fun ⟨vn,vp⟩ => vp ▸ pEdge v vn)⟩
  · intro i lo hi
    have validAt : valid (visit i) i := ⟨lo,hi,rfl⟩
    exact (slotMem (visit i) i).mpr ⟨fMin _ _ validAt,lMax _ _ validAt,rfl⟩

#print axioms euler_tree_intervals
end K5Audit.Local.ExternalWagner
