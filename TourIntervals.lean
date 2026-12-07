import PlanarNumbering

namespace K5Audit.Local

/-- Read the children in contour order, reserving a visit to the parent
before the first child and immediately after every child. -/
def tourSlots {V : Type} (first last : V → Nat) (pos : Nat) :
    List V → Option (List Nat × Nat)
  | [] => some ([pos],pos)
  | child :: tail => do
    if first child = pos + 1 ∧ first child ≤ last child then
      let (slots,stop) ← tourSlots first last (last child + 1) tail
      return (pos :: slots,stop)
    else none

structure TourSlotFacts {V : Type} (first last : V → Nat) (start stop : Nat)
    (children : List V) (slots : List Nat) : Prop where
  ordered : start ≤ stop
  start_mem : start ∈ slots
  stop_mem : stop ∈ slots
  slot_range : ∀ i ∈ slots, start ≤ i ∧ i ≤ stop
  child_range : ∀ c ∈ children, start < first c ∧ first c ≤ last c ∧ last c < stop
  slot_excludes : ∀ i ∈ slots, ∀ c ∈ children, ¬ (first c ≤ i ∧ i ≤ last c)
  child_unique : ∀ c ∈ children, ∀ d ∈ children, ∀ i,
    first c ≤ i → i ≤ last c → first d ≤ i → i ≤ last d → c = d
  covers : ∀ i, start ≤ i → i ≤ stop → i ∈ slots ∨
    ∃ c ∈ children, first c ≤ i ∧ i ≤ last c
  consecutive : ∀ i, start ≤ i → i < stop →
    (∃ c ∈ children, first c ≤ i ∧ i+1 ≤ last c) ∨
    (∃ c ∈ children, i ∈ slots ∧ i+1 = first c) ∨
    (∃ c ∈ children, i = last c ∧ i+1 ∈ slots)

theorem tourSlots_spec {V : Type} (first last : V → Nat)
    (children : List V) {start stop : Nat} {slots : List Nat}
    (ok : tourSlots first last start children = some (slots,stop)) :
    TourSlotFacts first last start stop children slots := by
  induction children generalizing start stop slots with
  | nil =>
    have eq := Option.some.inj ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    refine ⟨le_rfl,by simp,by simp,by simp,by simp,by simp,by simp,?_,?_⟩
    · intro i lo hi
      exact Or.inl (by simp [show i = start by omega])
    · intro i lo hi
      omega
  | cons c tail ih =>
    by_cases valid : first c = start + 1 ∧ first c ≤ last c
    · cases run : tourSlots first last (last c+1) tail with
      | none => simp [tourSlots,valid,run,bind,Option.bind] at ok
      | some result =>
        obtain ⟨rest,finish⟩ := result
        have eq : (start :: rest,finish) = (slots,stop) :=
          Option.some.inj (by simpa only [tourSlots,if_pos valid,run,bind,Option.bind,pure] using ok)
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have T := ih run
        have lo := valid.1
        have hi := valid.2
        have order := T.ordered
        refine ⟨by omega,by simp,List.mem_cons_of_mem _ T.stop_mem,?_,?_,?_,?_,?_,?_⟩
        · intro i mem
          rcases List.mem_cons.mp mem with rfl | mem
          · omega
          · have := T.slot_range i mem
            omega
        · intro d mem
          rcases List.mem_cons.mp mem with rfl | mem
          · omega
          · have := T.child_range d mem
            omega
        · intro i im d dm bounds
          rcases List.mem_cons.mp im with rfl | im
          · rcases List.mem_cons.mp dm with rfl | dm
            · omega
            · have := T.child_range d dm
              omega
          · rcases List.mem_cons.mp dm with rfl | dm
            · have := T.slot_range i im
              omega
            · exact T.slot_excludes i im d dm bounds
        · intro d dm e em i dl dr el er
          rcases List.mem_cons.mp dm with eq | dt
          · subst d
            rcases List.mem_cons.mp em with eq | et
            · exact eq.symm
            · have := T.child_range e et
              omega
          · rcases List.mem_cons.mp em with eq | et
            · subst e
              have := T.child_range d dt
              omega
            · exact T.child_unique d dt e et i dl dr el er
        · intro i left right
          by_cases here : i = start
          · exact Or.inl (by simp [here])
          · by_cases middle : i ≤ last c
            · exact Or.inr ⟨c,by simp,by omega,middle⟩
            · rcases T.covers i (by omega) right with inSlot | ⟨d,mem,dl,dr⟩
              · exact Or.inl (List.mem_cons_of_mem _ inSlot)
              · exact Or.inr ⟨d,List.mem_cons_of_mem _ mem,dl,dr⟩
        · intro i left right
          by_cases here : i = start
          · exact Or.inr (Or.inl ⟨c,by simp,by simp [here],by omega⟩)
          · by_cases middle : i < last c
            · exact Or.inl ⟨c,by simp,by omega,by omega⟩
            · by_cases endChild : i = last c
              · exact Or.inr (Or.inr ⟨c,by simp,endChild,List.mem_cons_of_mem _ (by simpa only [endChild] using T.start_mem)⟩)
              · rcases T.consecutive i (by omega) right with ⟨d,dm,dl,dr⟩ |
                    ⟨d,dm,im,eq⟩ | ⟨d,dm,eq,jm⟩
                · exact Or.inl ⟨d,List.mem_cons_of_mem _ dm,dl,dr⟩
                · exact Or.inr (Or.inl ⟨d,List.mem_cons_of_mem _ dm,List.mem_cons_of_mem _ im,eq⟩)
                · exact Or.inr (Or.inr ⟨d,List.mem_cons_of_mem _ dm,eq,List.mem_cons_of_mem _ jm⟩)
    · simp [tourSlots,valid,bind,Option.bind] at ok


/-- Local contour rules. The list for a vertex can be recovered from its
neighbor messages, using each neighbor's parent and interval. -/
structure TourTree (V : Type) where
  root : V
  first : V → Nat
  last : V → Nat
  parent : V → V
  children : V → List V
  slots : V → List Nat
  size : Nat
  root_first : first root = 1
  root_last : last root = size
  children_exact : ∀ v c, c ∈ children v ↔ c ≠ root ∧ parent c = v
  accepted : ∀ v, tourSlots first last (first v) (children v) = some (slots v,last v)

namespace TourTree
variable {V : Type} (T : TourTree V)

theorem facts (v : V) : TourSlotFacts T.first T.last (T.first v) (T.last v)
    (T.children v) (T.slots v) :=
  tourSlots_spec _ _ _ (T.accepted v)

inductive Below : V → V → Prop
  | self (v : V) : Below v v
  | next {v c u : V} : c ∈ T.children v → Below c u → Below v u

theorem Below.trans {a b c : V} (ab : T.Below a b) (bc : T.Below b c) :
    T.Below a c := by
  induction ab with
  | self => exact bc
  | next mem _ ih => exact .next mem (ih bc)

theorem reached (v : V) : T.Below T.root v := by
  by_cases root : v = T.root
  · subst v
    exact .self _
  · have mem := (T.children_exact (T.parent v) v).mpr ⟨root,rfl⟩
    exact Below.trans T (reached (T.parent v)) (.next mem (.self v))
termination_by T.first v
decreasing_by exact ((T.facts (T.parent v)).child_range v mem).1

theorem below_bounds {v u : V} (path : T.Below v u) :
    T.first v ≤ T.first u ∧ T.last u ≤ T.last v := by
  induction path with
  | self => exact ⟨le_rfl,le_rfl⟩
  | @next v c u mem _ ih =>
    have inner := (T.facts v).child_range c mem
    omega

theorem below_slot_bounds {v u : V} {i : Nat} (path : T.Below v u) (slot : i ∈ T.slots u) :
    T.first v ≤ i ∧ i ≤ T.last v := by
  have outer := T.below_bounds path
  have inner := (T.facts u).slot_range i slot
  omega

theorem unique_below {v a b : V} {i : Nat} (left : T.Below v a) (right : T.Below v b)
    (aslot : i ∈ T.slots a) (bslot : i ∈ T.slots b) : a = b := by
  induction left generalizing b with
  | self v =>
    cases right with
    | self => rfl
    | next mem path =>
      exact ((T.facts v).slot_excludes i aslot _ mem (T.below_slot_bounds path bslot)).elim
  | @next v c a mem path ih =>
    cases right with
    | self =>
      exact ((T.facts v).slot_excludes i bslot _ mem (T.below_slot_bounds path aslot)).elim
    | @next _ d b dmem dpath =>
      have l := T.below_slot_bounds path aslot
      have r := T.below_slot_bounds dpath bslot
      have eq := (T.facts v).child_unique c mem d dmem i l.1 l.2 r.1 r.2
      subst d
      exact ih dpath aslot bslot

theorem fills {v : V} {i : Nat} (lo : T.first v ≤ i) (hi : i ≤ T.last v) :
    ∃ u, T.Below v u ∧ i ∈ T.slots u := by
  rcases (T.facts v).covers i lo hi with here | ⟨c,mem,cl,cr⟩
  · exact ⟨v,.self _,here⟩
  · obtain ⟨u,path,slot⟩ := fills (v := c) cl cr
    exact ⟨u,.next mem path,slot⟩
termination_by i - T.first v
decreasing_by
  have := ((T.facts v).child_range c mem).1
  omega

theorem position_range {v : V} {i : Nat} (mem : i ∈ T.slots v) : 1 ≤ i ∧ i ≤ T.size := by
  simpa only [T.root_first,T.root_last] using T.below_slot_bounds (T.reached v) mem

theorem unique_owner {v w : V} {i : Nat} (h : i ∈ T.slots v) (k : i ∈ T.slots w) :
    v = w :=
  T.unique_below (T.reached v) (T.reached w) h k

theorem has_owner {i : Nat} (lo : 1 ≤ i) (hi : i ≤ T.size) :
    ∃ v, i ∈ T.slots v := by
  obtain ⟨v,_,mem⟩ := T.fills (v := T.root) (T.root_first ▸ lo) (T.root_last ▸ hi)
  exact ⟨v,mem⟩

/-- The two owners of a consecutive pair are a parent and a child.
Both endpoints are uniquely determined even though a vertex can own many visits. -/
theorem consecutive_owners {v a b : V} {i : Nat} (lo : T.first v ≤ i) (hi : i < T.last v)
    (owner : i ∈ T.slots a) (nextOwner : i+1 ∈ T.slots b) :
    a ∈ T.children b ∨ b ∈ T.children a := by
  rcases (T.facts v).consecutive i lo hi with ⟨c,mem,cl,cr⟩ |
    ⟨c,mem,here,next⟩ | ⟨c,mem,here,next⟩
  · exact consecutive_owners (v := c) cl (by omega) owner nextOwner
  · have eq := T.unique_owner owner here
    have eq' := T.unique_owner nextOwner (by rw [next]; exact (T.facts c).start_mem)
    exact Or.inr (eq.symm ▸ eq'.symm ▸ mem)
  · have eq := T.unique_owner owner (by rw [here]; exact (T.facts c).stop_mem)
    have eq' := T.unique_owner nextOwner next
    exact Or.inl (eq.symm ▸ eq'.symm ▸ mem)
termination_by i - T.first v
decreasing_by
  have := ((T.facts v).child_range c mem).1
  omega

/-- Visits to two distinct owners cannot alternate across a contour. -/
theorem Below.no_alternation {v a b : V} (pa : T.Below v a) (pb : T.Below v b)
    (distinct : a ≠ b) {i j k l : Nat}
    (ij : i < j) (jk : j < k) (kl : k < l)
    (ai : i ∈ T.slots a) (ak : k ∈ T.slots a)
    (bj : j ∈ T.slots b) (bl : l ∈ T.slots b) : False := by
  induction pa generalizing b with
  | self v =>
    cases pb with
    | self => exact distinct rfl
    | next mem path =>
      have start := (T.below_slot_bounds path bj).1
      have stop := (T.below_slot_bounds path bl).2
      exact (T.facts v).slot_excludes _ ak _ mem ⟨by omega,by omega⟩
  | @next v c a cm ap ih =>
    cases pb with
    | self =>
      have start := (T.below_slot_bounds ap ai).1
      have stop := (T.below_slot_bounds ap ak).2
      exact (T.facts v).slot_excludes _ bj _ cm ⟨by omega,by omega⟩
    | @next _ d b dm bp =>
      have start := (T.below_slot_bounds ap ai).1
      have stop := (T.below_slot_bounds ap ak).2
      have own := T.below_slot_bounds bp bj
      have eq := (T.facts v).child_unique c cm d dm j (by omega) (by omega) own.1 own.2
      subst d
      exact ih bp distinct ai ak bj bl

theorem no_alternation {a b : V} (distinct : a ≠ b) {i j k l : Nat}
    (ij : i < j) (jk : j < k) (kl : k < l)
    (ai : i ∈ T.slots a) (ak : k ∈ T.slots a)
    (bj : j ∈ T.slots b) (bl : l ∈ T.slots b) : False :=
  Below.no_alternation T (T.reached a) (T.reached b) distinct ij jk kl ai ak bj bl

end TourTree

#print axioms tourSlots_spec
#print axioms TourTree.has_owner
#print axioms TourTree.unique_owner
#print axioms TourTree.consecutive_owners
#print axioms TourTree.no_alternation

end K5Audit.Local
