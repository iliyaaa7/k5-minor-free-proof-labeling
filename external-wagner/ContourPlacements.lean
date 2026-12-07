import GeometricTour

namespace K5Audit.Local

open SimpleGraph

private theorem child_parent_slots {V : Type} (first last : V → Nat)
    {start stop : Nat} {children : List V} {slots : List Nat}
    (ok : tourSlots first last start children = some (slots,stop))
    {c : V} (mem : c ∈ children) :
    first c - 1 ∈ slots ∧ last c + 1 ∈ slots := by
  induction children generalizing start stop slots with
  | nil => simp at mem
  | cons u us ih =>
    rw [tourSlots] at ok
    split at ok
    next valid =>
      cases htail : tourSlots first last (last u + 1) us with
      | none => simp [htail] at ok
      | some pair =>
        obtain ⟨suffix, endpoint⟩ := pair
        simp only [htail, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        rcases List.mem_cons.mp mem with rfl | later
        · exact ⟨List.mem_cons.mpr (Or.inl (by omega)),
            List.mem_cons.mpr (Or.inr (tourSlots_spec first last us htail).start_mem)⟩
        · obtain ⟨left,right⟩ := ih htail later
          exact ⟨List.mem_cons_of_mem _ left,List.mem_cons_of_mem _ right⟩
    next invalid => simp at ok

private theorem consecutive_child_boundary {V : Type} (T : TourTree V)
    {v : V} {i : Nat} (lo : T.first v ≤ i) (hi : i < T.last v) :
    ∃ p c, c ∈ T.children p ∧ (i+1 = T.first c ∨ i = T.last c) := by
  rcases (T.facts v).consecutive i lo hi with ⟨c,mem,cl,cr⟩ |
    ⟨c,mem,_,boundary⟩ | ⟨c,mem,boundary,_⟩
  · exact consecutive_child_boundary T (v := c) cl (by omega)
  · exact ⟨v,c,mem,Or.inl boundary⟩
  · exact ⟨v,c,mem,Or.inr boundary⟩
termination_by i - T.first v
decreasing_by
  have := ((T.facts v).child_range c mem).1
  omega

/-- Assignments of the endpoints of the non-tree edges to contour slots.
The tree edges occupy consecutive slots on the spine. -/
structure ContourChords {V : Type} (G : SimpleGraph V) (T : TourTree V) where
  position : V → V → Nat
  owns : ∀ ⦃v u⦄, G.Adj v u → u ∉ T.children v → v ∉ T.children u →
    position v u ∈ T.slots v
  noCross : ∀ i j k l, ¬ Crossing
    (fun p q => ∃ v u, G.Adj v u ∧ u ∉ T.children v ∧ v ∉ T.children u ∧
      position v u = p ∧ position u v = q) i j k l

/-- Tree edges appear twice, on the descent and ascent of the contour.
All other edges have one copy, and only those copies can cross. -/
noncomputable def ContourChords.toDrawnTour {V : Type} {G : SimpleGraph V}
    {T : TourTree V} (C : ContourChords G T)
    (treeEdge : ∀ v u, u ∈ T.children v → G.Adj v u) : DrawnTour G := by
  classical
  let place (v u : V) : EdgePositions :=
    if u ∈ T.children v then
      ((T.first u - 1,T.first u),some (T.last u + 1,T.last u))
    else ((C.position v u,C.position u v),none)
  have notBack {v u : V} (less : T.first v < T.first u) : v ∉ T.children u :=
    fun mem => (Nat.not_lt_of_ge less.le) ((T.facts u).child_range v mem).1
  have treePlace {v u : V} (mem : u ∈ T.children v) :
      (place v u).list =
        [(T.first u - 1,T.first u),(T.last u + 1,T.last u)] := by
    simp [place,EdgePositions.list,mem]
  have chordPlace {v u : V} (mem : u ∉ T.children v) :
      (place v u).list = [(C.position v u,C.position u v)] := by
    simp [place,EdgePositions.list,mem]
  refine ⟨T,treeEdge,place,?_,?_,?_⟩
  · intro v u adj less e he
    by_cases child : u ∈ T.children v
    · have ⟨before,after⟩ := child_parent_slots _ _ (T.accepted v) child
      rw [treePlace child] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨before,(T.facts u).start_mem⟩
      · exact ⟨after,(T.facts u).stop_mem⟩
    · rw [chordPlace child,List.mem_singleton] at he
      subst e
      exact ⟨C.owns adj child (notBack less),C.owns (adj.symm) (notBack less) child⟩
  · intro i pos hi
    have rootLo : T.first T.root ≤ i := by rw [T.root_first]; omega
    have rootHi : i < T.last T.root := T.root_last ▸ hi
    obtain ⟨v,u,child,h | h⟩ := consecutive_child_boundary T rootLo rootHi
    all_goals
      refine ⟨v,u,treeEdge v u child,((T.facts v).child_range u child).1,?_⟩
      rw [treePlace child]
    · exact Or.inl (List.mem_cons.mpr (Or.inl (Prod.ext (by omega) h)))
    · exact Or.inr (List.mem_cons_of_mem _ (List.mem_singleton.mpr (Prod.ext (by omega) h)))
  · intro i j k l
    rintro ⟨ij,jk,kl,left,right⟩
    have onlyChord {p q : Nat} (gap : p+1 < q)
        (edge : ∃ v u, G.Adj v u ∧ T.first v < T.first u ∧
          ((p,q) ∈ (place v u).list ∨ (q,p) ∈ (place v u).list)) :
        ∃ v u, G.Adj v u ∧ u ∉ T.children v ∧ v ∉ T.children u ∧
          C.position v u = p ∧ C.position u v = q := by
      obtain ⟨v,u,adj,less,edge⟩ := edge
      by_cases child : u ∈ T.children v
      · rw [treePlace child] at edge
        simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at edge
        rcases edge with (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) | (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩) <;> omega
      · rw [chordPlace child] at edge
        simp only [List.mem_singleton,Prod.mk.injEq] at edge
        rcases edge with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · exact ⟨v,u,adj,child,notBack less,h₁.symm,h₂.symm⟩
        · exact ⟨u,v,adj.symm,notBack less,child,h₂.symm,h₁.symm⟩
    exact C.noCross i j k l ⟨ij,jk,kl,onlyChord (by omega) left,onlyChord (by omega) right⟩

#print axioms ContourChords.toDrawnTour
end K5Audit.Local
