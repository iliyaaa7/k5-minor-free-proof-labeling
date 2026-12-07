import RecordSoundness

namespace K5Audit.Local

/-- Conditions certified by the preorder labels on a single connected component. -/
structure PreorderTree (V : Type) where
  root : V
  parent : V → V
  depth : V → Nat
  rank : V → Nat
  count : V → Nat
  size : Nat
  root_depth : depth root = 0
  root_rank : rank root = 1
  root_count : count root = size
  nonzero : ∀ v, 0 < count v
  parent_depth : ∀ v, v ≠ root → depth (parent v) < depth v
  children_tile : ∀ v k, rank v < k → k < rank v + count v →
    ∃ c, c ≠ root ∧ parent c = v ∧ rank c ≤ k ∧ k < rank c + count c
  child_inside : ∀ c, c ≠ root →
    rank (parent c) < rank c ∧ rank c + count c ≤ rank (parent c) + count (parent c)
  child_unique : ∀ c d k, c ≠ root → d ≠ root → parent c = parent d →
    rank c ≤ k → k < rank c + count c → rank d ≤ k → k < rank d + count d → c = d

namespace PreorderTree

variable {V : Type} (T : PreorderTree V)

inductive Below : V → V → Prop
  | self (p : V) : Below p p
  | next {p c v : V} : c ≠ T.root → T.parent c = p → Below c v → Below p v

theorem Below.trans {a b c : V} (ab : T.Below a b) (bc : T.Below b c) :
    T.Below a c := by
  induction ab with
  | self => exact bc
  | next nc eq _ ih => exact .next nc eq (ih bc)

theorem reached (v : V) : T.Below T.root v := by
  have up : ∀ n v, T.depth v ≤ n → T.Below T.root v := by
    intro n
    induction n with
    | zero =>
      intro v depth
      by_cases root : v = T.root
      · subst v
        exact .self _
      · have d := T.parent_depth v root
        omega
    | succ n ih =>
      intro v depth
      by_cases root : v = T.root
      · subst v
        exact .self _
      · have d := T.parent_depth v root
        exact Below.trans T (ih (T.parent v) (by omega)) (.next root rfl (.self v))
  exact up (T.depth v) v (Nat.le_refl _)

theorem rank_inside {p v : V} (path : T.Below p v) :
    T.rank p ≤ T.rank v ∧ T.rank v < T.rank p + T.count p := by
  induction path with
  | self p => have h := T.nonzero p; omega
  | @next p c v nc eq _ ih =>
    obtain ⟨hl,hr⟩ := T.child_inside c nc
    rw [eq] at hl hr
    omega

theorem unique_rank_below {p u v : V} (left : T.Below p u) (right : T.Below p v)
    (same : T.rank u = T.rank v) : u = v := by
  induction left generalizing v with
  | self p =>
    cases right with
    | self => rfl
    | @next p c v nc eq tail =>
      have hr := T.rank_inside tail
      have inside := (T.child_inside c nc).1
      rw [eq] at inside
      omega
  | @next p c u nc eq tail ih =>
    cases right with
    | self =>
      have hl := T.rank_inside tail
      have inside := (T.child_inside c nc).1
      rw [eq] at inside
      omega
    | @next p d v nd eq' tail' =>
      have hc := T.rank_inside tail
      have hd := T.rank_inside tail'
      have e : c = d := T.child_unique c d (T.rank u) nc nd (eq.trans eq'.symm)
        hc.1 hc.2 (by omega) (by omega)
      subst d
      exact ih tail' same

theorem fills {p : V} {k : Nat} (start : T.rank p ≤ k)
    (end' : k < T.rank p + T.count p) :
    ∃ v, T.Below p v ∧ T.rank v = k := by
  by_cases here : T.rank p = k
  · exact ⟨p,.self _,here⟩
  · obtain ⟨c,nc,hp,cl,cr⟩ := T.children_tile p k (by omega) end'
    obtain ⟨v,path,eq⟩ := fills (p := c) cl cr
    exact ⟨v,Below.next nc hp path,eq⟩
termination_by k - T.rank p
decreasing_by
  have grow := (T.child_inside c nc).1
  rw [hp] at grow
  omega

theorem rank_bijection :
    Function.Injective T.rank ∧ ∀ k, (∃ v, T.rank v = k) ↔ 1 ≤ k ∧ k ≤ T.size := by
  refine ⟨fun _ _ same => T.unique_rank_below (T.reached _) (T.reached _) same, ?_⟩
  intro k
  constructor
  · rintro ⟨v,rfl⟩
    have h := T.rank_inside (T.reached v)
    rw [T.root_rank, T.root_count] at h
    omega
  · rintro ⟨lo,hi⟩
    have a : T.rank T.root ≤ k := by rw [T.root_rank]; exact lo
    have b : k < T.rank T.root + T.count T.root := by rw [T.root_rank,T.root_count]; omega
    obtain ⟨v,_,eq⟩ := T.fills a b
    exact ⟨v,eq⟩

end PreorderTree
#print axioms PreorderTree.rank_bijection

theorem interval_spec {first last : Nat} {children : List (Nat × Numbering)}
    (ok : intervalCheck first children = some last) :
    first ≤ last ∧
    (∀ c ∈ children, first ≤ c.2.rank ∧ c.2.rank + c.2.subtree ≤ last) ∧
    (∀ k, first ≤ k → k < last → ∃ c ∈ children, c.2.rank ≤ k ∧ k < c.2.rank + c.2.subtree) ∧
    (∀ c ∈ children, ∀ d ∈ children, ∀ k, c.2.rank ≤ k → k < c.2.rank + c.2.subtree →
      d.2.rank ≤ k → k < d.2.rank + d.2.subtree → c = d) := by
  induction children generalizing first with
  | nil =>
    have eq : first = last := Option.some.inj ok
    subst last
    refine ⟨le_rfl, by simp, ?_, by simp⟩
    intro k hl hr
    omega
  | cons h tail ih =>
    by_cases start : h.2.rank = first
    · have step : intervalCheck (first+h.2.subtree) tail = some last := by
        simpa [intervalCheck,start] using ok
      obtain ⟨bounds, contains, fills, disjoint⟩ := ih step
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | inTail
        · omega
        · obtain ⟨lo,hi⟩ := contains c inTail
          omega
      · intro k lo hi
        by_cases earlier : k < first + h.2.subtree
        · exact ⟨h,by simp,by omega,by omega⟩
        · obtain ⟨c, hc, hl, hr⟩ := fills k (by omega) hi
          exact ⟨c,List.mem_cons_of_mem _ hc,hl,hr⟩
      · intro c hc d hd k cl cr dl dr
        rcases List.mem_cons.mp hc with hch | hc
        · rcases List.mem_cons.mp hd with hdh | hd
          · exact hch.trans hdh.symm
          · have lo := (contains d hd).1
            rw [hch] at cr
            omega
        · rcases List.mem_cons.mp hd with hdh | hd
          · have lo := (contains c hc).1
            rw [hdh] at dr
            omega
          · exact disjoint c hc d hd k cl cr dl dr
    · simp [intervalCheck,start] at ok

theorem mem_numberedChildren {id : Nat} {neighbors : List (Nat × Numbering)} {c : Nat × Numbering} :
    c ∈ numberedChildren id neighbors ↔ c ∈ neighbors ∧ c.2.parent = some id := by
  unfold numberedChildren
  rw [(List.mergeSort_perm _ _).mem_iff]
  simp

structure NumberingView {V : Type} (adj : V → V → Prop) (id : V → Nat) where
  data : V → Numbering
  neighbors : V → List (Nat × Numbering)
  exact : ∀ v c, c ∈ neighbors v ↔ ∃ w, adj v w ∧ c = (id w, data w)
  ok : ∀ v, numberingOK (id v) (data v) (neighbors v) = true

namespace NumberingView
variable {V : Type} {adj : V → V → Prop} {id : V → Nat} (P : NumberingView adj id)

private theorem facts (v : V) :
    (if id v = (P.data v).root then
      (P.data v).parent.isNone = true ∧ (P.data v).depth = 0 ∧
        (P.data v).rank = 1 ∧ (P.data v).subtree = (P.data v).size
    else 0 < (P.data v).depth ∧ ∃ w, adj v w ∧
      (P.data v).parent = some (id w) ∧ (P.data w).depth + 1 = (P.data v).depth) ∧
    0 < (P.data v).subtree ∧
    (∀ w, adj v w → (P.data w).root = (P.data v).root ∧ (P.data w).size = (P.data v).size) ∧
    intervalCheck ((P.data v).rank + 1) (numberedChildren (id v) (P.neighbors v)) =
      some ((P.data v).rank + (P.data v).subtree) := by
  have ok := P.ok v
  simp only [numberingOK, Bool.and_eq_true_iff, beq_iff_eq, decide_eq_true_eq] at ok
  refine ⟨?_,ok.1.1.1.2,?_,ok.2⟩
  · have parent := ok.1.1.1.1.1
    by_cases h : id v = (P.data v).root
    · simpa [h, Bool.and_eq_true_iff, and_assoc] using parent
    · simp only [h, beq_iff_eq, if_false, Bool.and_eq_true_iff, decide_eq_true_eq,
        List.any_eq_true] at parent ⊢
      obtain ⟨pos,entry,hm,claim⟩ := parent
      obtain ⟨w,edge,eq⟩ := (P.exact v entry).mp hm
      subst entry
      exact ⟨pos,w,edge,by simpa using claim⟩
  · intro w e
    have mem : (id w, P.data w) ∈ P.neighbors v := (P.exact v _).mpr ⟨w,e,rfl⟩
    simpa using List.all_eq_true.mp ok.1.2 _ mem

private theorem agrees {x y : V} (walk : Relation.ReflTransGen adj x y) :
    (P.data y).root = (P.data x).root ∧ (P.data y).size = (P.data x).size := by
  induction walk with
  | refl => exact ⟨rfl,rfl⟩
  | @tail z w _ edge ih =>
    have h := (P.facts z).2.2.1 w edge
    exact ⟨h.1.trans ih.1,h.2.trans ih.2⟩

private theorem advertised_root_exists (v : V) :
    ∃ r, id r = (P.data v).root := by
  have descend : ∀ k v, (P.data v).depth ≤ k → ∃ r, id r = (P.data v).root := by
    intro k
    induction k with
    | zero =>
      intro v depth
      by_cases root : id v = (P.data v).root
      · exact ⟨v,root⟩
      · have d := (if_neg root ▸ (P.facts v).1).1
        omega
    | succ k ih =>
      intro v depth
      by_cases root : id v = (P.data v).root
      · exact ⟨v,root⟩
      · obtain ⟨_,w,e,_,dw⟩ := if_neg root ▸ (P.facts v).1
        obtain ⟨r, hr⟩ := ih w (by omega)
        exact ⟨r,hr.trans ((P.facts v).2.2.1 w e).1⟩
  exact descend (P.data v).depth v (Nat.le_refl _)

/-- Recover a rooted tree and its exact preorder intervals on a connected component. -/
noncomputable def certifiedTree (start : V)
    (connected : ∀ v, Relation.ReflTransGen adj start v)
    (symmetric : ∀ ⦃u v⦄, adj u v → adj v u) (injective : Function.Injective id) :
    { T : PreorderTree V //
      (∀ v, T.rank v = (P.data v).rank) ∧ (∀ v, T.size = (P.data v).size) } := by
  classical
  let root := Classical.choose (P.advertised_root_exists start)
  have rootId : id root = (P.data start).root :=
    Classical.choose_spec (P.advertised_root_exists start)
  have common (v : V) : (P.data v).root = id root :=
    (P.agrees (connected v)).1.trans rootId.symm
  have rootCheck := if_pos ((common root).symm) ▸ (P.facts root).1
  have existsParent (v : V) (ne : v ≠ root) :
      ∃ w, adj v w ∧ (P.data v).parent = some (id w) ∧
        (P.data w).depth + 1 = (P.data v).depth := by
    have different : id v ≠ (P.data v).root := fun h => ne (injective (h.trans (common v)))
    exact (if_neg different ▸ (P.facts v).1).2
  let parent (v : V) : V :=
    if h : v = root then root else Classical.choose (existsParent v h)
  have parentSpec (v : V) (ne : v ≠ root) :
      adj v (parent v) ∧ (P.data v).parent = some (id (parent v)) ∧
        (P.data (parent v)).depth + 1 = (P.data v).depth := by
    simpa [parent,ne] using Classical.choose_spec (existsParent v ne)
  let children v := numberedChildren (id v) (P.neighbors v)
  have childMember (v c : V) :
      (id c,P.data c) ∈ children v ↔ c ≠ root ∧ parent c = v := by
    rw [mem_numberedChildren, P.exact]
    constructor
    · rintro ⟨_,field⟩
      have ne : c ≠ root := by
        intro eq
        subst c
        have empty : (P.data root).parent = none := by simpa using rootCheck.1
        change (P.data root).parent = some (id v) at field
        rw [field] at empty
        contradiction
      have known := (parentSpec c ne).2.1
      exact ⟨ne,injective (Option.some.inj (known.symm.trans field))⟩
    · rintro ⟨ne,eq⟩
      have ⟨edge,field,_⟩ := parentSpec c ne
      rw [eq] at edge field
      exact ⟨⟨c,symmetric edge,rfl⟩,field⟩
  have check (v : V) := interval_spec (P.facts v).2.2.2
  let T : PreorderTree V := {
    root := root
    parent := parent
    depth := fun v => (P.data v).depth
    rank := fun v => (P.data v).rank
    count := fun v => (P.data v).subtree
    size := (P.data root).size
    root_depth := rootCheck.2.1
    root_rank := rootCheck.2.2.1
    root_count := rootCheck.2.2.2
    nonzero := fun v => (P.facts v).2.1
    parent_depth := fun v ne => by have h := (parentSpec v ne).2.2; omega
    children_tile := by
      intro v k lo hi
      obtain ⟨entry,hm,hl,hr⟩ := (check v).2.2.1 k (by omega) hi
      have inNeighbors := (mem_numberedChildren.mp hm).1
      obtain ⟨c,_,rfl⟩ := (P.exact v entry).mp inNeighbors
      obtain ⟨ne,eq⟩ := (childMember v c).mp hm
      exact ⟨c,ne,eq,hl,hr⟩
    child_inside := by
      intro c ne
      have mem := (childMember (parent c) c).mpr ⟨ne,rfl⟩
      obtain ⟨lo,hi⟩ := (check (parent c)).2.1 _ mem
      exact ⟨lo,hi⟩
    child_unique := by
      intro c d k cn dn eq cl cr dl dr
      have cm := (childMember (parent c) c).mpr ⟨cn,rfl⟩
      have dm := (childMember (parent c) d).mpr ⟨dn,eq.symm⟩
      have same := (check (parent c)).2.2.2 _ cm _ dm k cl cr dl dr
      exact injective (congrArg Prod.fst same) }
  exact ⟨T,fun _ => rfl,fun v => (P.agrees (connected root)).2.trans (P.agrees (connected v)).2.symm⟩

theorem certified_bijection (start : V)
    (connected : ∀ v, Relation.ReflTransGen adj start v)
    (symmetric : ∀ ⦃u v⦄, adj u v → adj v u) (injective : Function.Injective id) :
    Function.Injective (fun v => (P.data v).rank) ∧
      ∀ k, (∃ v, (P.data v).rank = k) ↔ 1 ≤ k ∧ k ≤ (P.data start).size := by
  obtain ⟨T,rank,size⟩ := P.certifiedTree start connected symmetric injective
  have rankEq : T.rank = fun v => (P.data v).rank := funext rank
  simpa only [rankEq,size start] using T.rank_bijection

theorem certified_size [Fintype V] (start : V)
    (connected : ∀ v, Relation.ReflTransGen adj start v)
    (symmetric : ∀ ⦃u v⦄, adj u v → adj v u) (injective : Function.Injective id) :
    (P.data start).size = Fintype.card V := by
  obtain ⟨unique,range⟩ := P.certified_bijection start connected symmetric injective
  let size := (P.data start).size
  have within (v : V) : 1 ≤ (P.data v).rank ∧ (P.data v).rank ≤ size :=
    (range _).mp ⟨v,rfl⟩
  let f (v : V) : Fin size :=
    ⟨(P.data v).rank - 1, by have := within v; omega⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v eq
      apply unique
      change (P.data u).rank = (P.data v).rank
      have uPos := (within u).1
      have vPos := (within v).1
      have val : (P.data u).rank - 1 = (P.data v).rank - 1 := congrArg Fin.val eq
      omega
    · intro i
      obtain ⟨v,eq⟩ := (range (i.val+1)).mpr ⟨by omega, i.isLt⟩
      exact ⟨v,Fin.ext (by change (P.data v).rank - 1 = i.val; omega)⟩
  have eq := Fintype.card_congr (Equiv.ofBijective f bij)
  simpa [size] using eq.symm

#print axioms certified_bijection
end NumberingView

open Target

/-- Acceptance of the executable wrapper gives a bijective numbering and genuine
    labeled neighborhoods for the underlying planar verifier. -/
theorem planar_checked_component {V : Type} (adj : V → V → Prop) (id : V → Nat)
    (injective : Function.Injective id) (symmetric : ∀ ⦃u v⦄, adj u v → adj v u)
    (start : V) (connected : ∀ v, Relation.ReflTransGen adj start v)
    (planar : PlanarVerifier) (body : V → Bits)
    (accepted : ∀ v, ∃ messages, checkTorso planar (id v) (false :: body v) messages = true ∧
      ∀ x l, (x,l) ∈ messages ↔ ∃ u, adj v u ∧ x = id u ∧ l = false :: body u) :
    ∃ (size : Nat) (rank : V → Nat) (label : V → Bits),
      Function.Injective rank ∧
      (∀ k, (∃ v, rank v = k) ↔ 1 ≤ k ∧ k ≤ size) ∧
      ∀ v, ∃ messages, planar size (rank v) (label v) messages = true ∧
        ∀ x l, (x,l) ∈ messages ↔ ∃ u, adj v u ∧ x = rank u ∧ l = label u := by
  classical
  choose ms accepts source using accepted
  have parsed (v : V) := planar_mode_checks (accepts v)
  choose data neighbors own decoded checks passed using parsed
  have matching (v : V) (c : Nat × Numbering) :
      c ∈ neighbors v ↔ ∃ w, adj v w ∧ c = (id w, data w) := by
    rw [mapM_members _ _ _ (decoded v)]
    constructor
    · rintro ⟨⟨x,l⟩,member,parse⟩
      obtain ⟨w,edge,rfl,rfl⟩ := (source v x l).mp member
      exact ⟨w,edge,(Option.some.inj (by simpa [decodeNumbered, own w] using parse)).symm⟩
    · rintro ⟨w,edge,rfl⟩
      exact ⟨(id w,false :: body w),(source v _ _).mpr ⟨w,edge,rfl,rfl⟩,
        by simp [decodeNumbered,own w]⟩
  let P : NumberingView adj id := ⟨data,neighbors,matching,checks⟩
  obtain ⟨T,rank,size⟩ := P.certifiedTree start connected symmetric injective
  obtain ⟨unique,range⟩ := T.rank_bijection
  refine ⟨T.size, T.rank, fun v => (data v).planarLabel, unique, range, ?_⟩
  intro v
  have hr : T.rank v = (data v).rank := rank v
  have hs : T.size = (data v).size := size v
  refine ⟨numberedView (neighbors v), by rw [hr,hs]; exact passed v, ?_⟩
  intro x l
  unfold numberedView
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨c,hm,eq⟩
    obtain ⟨w,edge,rfl⟩ := (matching v c).mp hm
    exact ⟨w,edge,(congrArg Prod.fst eq).symm.trans (rank w).symm,(congrArg Prod.snd eq).symm⟩
  · rintro ⟨w,edge,rfl,rfl⟩
    exact ⟨(id w,data w),(matching v _).mpr ⟨w,edge,rfl⟩,
      Prod.ext (rank w).symm rfl⟩

#print axioms planar_checked_component
end K5Audit.Local
