import RootedBags

namespace K5Audit.Local

/-- Replace one bag by a star. Each old child can attach to its center
or to a leaf. The old parent attaches to the center. -/
structure BagReplacement {n : Nat} {T L : Type} {G : SimpleGraph (Fin n)}
    (D : RootedTreeBags (T := T) G) (pivot : T) where
  center : Finset (Fin n)
  leaf : L → Finset (Fin n)
  attach : T → Option L
  center_sub : center ⊆ D.bag pivot
  leaf_sub : ∀ l, leaf l ⊆ D.bag pivot
  cover : ∀ v ∈ D.bag pivot, v ∈ center ∨ ∃ l, v ∈ leaf l
  edge_cover : ∀ ⦃u v⦄, (D.completedTorso pivot).Adj u v →
    (u ∈ center ∧ v ∈ center) ∨ ∃ l, u ∈ leaf l ∧ v ∈ leaf l
  common : ∀ {i j}, i ≠ j → ∀ {v}, v ∈ leaf i → v ∈ leaf j → v ∈ center
  inner_width : ∀ l, (leaf l ∩ center).card ≤ 3
  incoming : D.adhesion pivot ⊆ center
  outgoing : ∀ c, D.depth c ≠ 0 → D.parent c = pivot →
    D.adhesion c ⊆ (attach c).elim center leaf

namespace BagReplacement

variable {n : Nat} {T L : Type} {G : SimpleGraph (Fin n)}
  {D : RootedTreeBags (T := T) G} {pivot : T}
  (R : BagReplacement (L := L) D pivot)

noncomputable def bag : T ⊕ L → Finset (Fin n) := by
  classical
  exact Sum.elim (fun t => if t = pivot then R.center else D.bag t) R.leaf

private noncomputable def exit (c : T) : Option L := by
  classical
  exact if D.parent c = pivot then R.attach c else none

noncomputable def parent : T ⊕ L → T ⊕ L :=
  Sum.elim (fun c => (R.exit c).elim (.inl (D.parent c)) Sum.inr) (fun _ => .inl pivot)

private noncomputable def baseDepth (R : BagReplacement (L := L) D pivot) (t : T) : Nat :=
  if dep : D.depth t = 0 then 0
  else baseDepth R (D.parent t) + 1 + (R.exit t).elim 0 (fun _ => 1)
termination_by D.depth t
decreasing_by have := D.depthStep t dep; omega

noncomputable def depth : T ⊕ L → Nat :=
  Sum.elim R.baseDepth (fun _ => R.baseDepth pivot + 1)

private theorem baseDepth_pos (t : T) : R.baseDepth t ≠ 0 ↔ D.depth t ≠ 0 := by
  rw [baseDepth]
  split <;> simp_all

theorem depthStep (x : T ⊕ L) (h : R.depth x ≠ 0) :
    R.depth (R.parent x)+1 = R.depth x := by
  cases x with
  | inr l => rfl
  | inl c =>
    have dep := (R.baseDepth_pos c).mp h
    change R.depth (R.parent (.inl c))+1 = R.baseDepth c
    rw [baseDepth, dif_neg dep]
    cases e : R.exit c with
    | none => simp [parent,depth,e]
    | some l =>
      have hp : D.parent c = pivot := by
        classical
        by_contra hn
        simp [exit,hn] at e
      simp [parent,depth,e,hp,Nat.add_assoc]

def origin : T ⊕ L → T := Sum.elim id (fun _ => pivot)

theorem bag_sub (x : T ⊕ L) : R.bag x ⊆ D.bag (origin (pivot := pivot) x) := by
  classical
  cases x with
  | inl t =>
    by_cases h : t = pivot
    · subst t; simpa [bag,origin] using R.center_sub
    · simp [bag,origin,h]
  | inr l => exact R.leaf_sub l

theorem parent_origin (c : T) :
    origin (pivot := pivot) (R.parent (.inl c)) = D.parent c := by
  classical
  cases e : R.exit c with
  | none => simp [parent,origin,e]
  | some l =>
    have hp : D.parent c = pivot := by
      by_contra hn
      simp [exit,hn] at e
    simp [parent,origin,e,hp]

theorem parent_outside {c : T} (hp : D.parent c ≠ pivot) :
    R.parent (.inl c) = .inl (D.parent c) := by
  classical
  simp [parent,exit,hp]

theorem adhesion_child (c : T) (dep : D.depth c ≠ 0) :
    R.bag (.inl c) ∩ R.bag (R.parent (.inl c)) = D.adhesion c := by
  classical
  apply Finset.Subset.antisymm
  · intro v hv
    rw [D.adhesion_eq dep]
    obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
    exact Finset.mem_inter.mpr ⟨R.bag_sub (.inl c) a, R.parent_origin c ▸ R.bag_sub _ b⟩
  · intro v hv
    have mem := Finset.mem_inter.mp (D.adhesion_eq dep ▸ hv)
    apply Finset.mem_inter.mpr
    refine ⟨?_,?_⟩
    · by_cases atPivot : c = pivot
      · subst c
        simpa [bag] using R.incoming hv
      · simpa [bag,atPivot] using mem.1
    · by_cases hp : D.parent c = pivot
      · have belongs := R.outgoing c dep hp hv
        cases e : R.attach c with
        | none => simpa [parent,exit,bag,hp,e] using belongs
        | some l => simpa [parent,exit,bag,hp,e] using belongs
      · simpa [parent,exit,bag,hp] using mem.2

theorem inner_adhesion (l : L) :
    R.bag (.inr l) ∩ R.bag (R.parent (.inr l)) = R.leaf l ∩ R.center := by
  classical
  simp [parent,bag]

private noncomputable def gate (v : Fin n) (t : T) : T ⊕ L := by
  classical
  exact if h : t = pivot ∧ v ∉ R.center ∧ ∃ l, v ∈ R.leaf l then
    .inr (Classical.choose h.2.2) else .inl t

private theorem local_path {v : Fin n} {t : T} {x : T ⊕ L}
    (orig : origin (pivot := pivot) x = t) (mem : v ∈ R.bag x) :
    DownIn R.parent R.depth (fun z => v ∈ R.bag z) (R.gate v t) x := by
  classical
  subst t
  cases x with
  | inl t =>
    have no : ¬ (t = pivot ∧ v ∉ R.center ∧ ∃ l, v ∈ R.leaf l) := by
      rintro ⟨rfl,notCenter,_⟩
      exact notCenter (by simpa [bag] using mem)
    simpa [gate,origin,no] using (DownIn.refl (parent := R.parent) (depth := R.depth)
      (S := fun z => v ∈ R.bag z) mem)
  | inr l =>
    have leafMem : v ∈ R.leaf l := mem
    change DownIn R.parent R.depth (fun z => v ∈ R.bag z) (R.gate v pivot) (.inr l)
    by_cases hc : v ∈ R.center
    · have gate_eq : R.gate v pivot = .inl pivot := by simp [gate,hc]
      rw [gate_eq]
      refine .down (.refl ?_) (by change R.baseDepth pivot + 1 ≠ 0; omega) mem
      simpa [parent,bag] using hc
    · have yes : pivot = pivot ∧ v ∉ R.center ∧ ∃ l, v ∈ R.leaf l := ⟨rfl,hc,l,leafMem⟩
      have same : Classical.choose yes.2.2 = l := by
        by_contra ne
        exact hc (R.common ne (Classical.choose_spec yes.2.2) leafMem)
      rw [gate,dif_pos yes,same]
      exact .refl mem

private theorem gate_member {t : T} {v : Fin n} (mem : v ∈ D.bag t) :
    v ∈ R.bag (R.gate v t) := by
  classical
  by_cases hp : t = pivot
  · subst t
    rcases R.cover v mem with hc | hl
    · simpa [gate,bag,hc] using hc
    · by_cases hc : v ∈ R.center
      · simpa [gate,bag,hc] using hc
      · have yes : pivot = pivot ∧ v ∉ R.center ∧ ∃ l, v ∈ R.leaf l := ⟨rfl,hc,hl⟩
        rw [gate,dif_pos yes]
        exact Classical.choose_spec yes.2.2
  · simpa [gate,bag,hp] using mem

private theorem transPath {p : (T ⊕ L) → T ⊕ L} {d : (T ⊕ L) → Nat}
    {S : T ⊕ L → Prop} {x y z} (a : DownIn p d S x y) (b : DownIn p d S y z) :
    DownIn p d S x z := by
  induction b with
  | refl => exact a
  | down _ pos here ih => exact .down ih pos here

private theorem lift_path {v : Fin n} {t c : T}
    (path : DownIn D.parent D.depth (fun z => v ∈ D.bag z) t c) :
    DownIn R.parent R.depth (fun z => v ∈ R.bag z) (R.gate v t) (R.gate v c) := by
  classical
  induction path with
  | refl here => exact .refl (R.gate_member here)
  | @down c past dep here ih =>
    have old : v ∈ D.adhesion c := by
      rw [D.adhesion_eq dep]
      exact Finset.mem_inter.mpr ⟨here,past.finish⟩
    have split := Finset.mem_inter.mp ((R.adhesion_child c dep).symm ▸ old)
    have sameGate : R.gate v c = .inl c := by
      have no : ¬ (c = pivot ∧ v ∉ R.center ∧ ∃ l, v ∈ R.leaf l) := by
        rintro ⟨rfl,no,_⟩
        exact no (R.incoming old)
      simp [gate,no]
    rw [sameGate]
    exact .down (transPath ih (R.local_path (R.parent_origin c) split.2))
      ((R.baseDepth_pos c).mpr dep) split.1

noncomputable def rooted : RootedTreeBags (T := T ⊕ L) G where
  parent := R.parent
  depth := R.depth
  bag := R.bag
  depthStep := R.depthStep
  all_vertices v := by
    obtain ⟨t,mem⟩ := D.all_vertices v
    exact ⟨R.gate v t,R.gate_member mem⟩
  all_edges := by
    classical
    intro u v adj
    obtain ⟨t,hu,hv⟩ := D.all_edges adj
    by_cases hp : t = pivot
    · subst t
      rcases R.edge_cover ⟨G.ne_of_adj adj,hu,hv,Or.inl adj⟩ with ⟨a,b⟩ | ⟨l,a,b⟩
      · exact ⟨.inl pivot,by simpa [bag] using a,by simpa [bag] using b⟩
      · exact ⟨.inr l,a,b⟩
    · exact ⟨.inl t,by simpa [bag,hp] using hu,by simpa [bag,hp] using hv⟩
  running := by
    intro v x y hx hy
    obtain ⟨a,px,py⟩ := D.running v _ _ (R.bag_sub x hx) (R.bag_sub y hy)
    exact ⟨R.gate v a,transPath (R.lift_path px) (R.local_path rfl hx),
      transPath (R.lift_path py) (R.local_path rfl hy)⟩
  width := by
    intro t pos
    cases t with
    | inr l => rw [R.inner_adhesion]; exact R.inner_width l
    | inl c =>
      have dep := (R.baseDepth_pos c).mp pos
      rw [R.adhesion_child c dep,D.adhesion_eq dep]
      exact D.width c dep

theorem old_depth_positive (c : T) :
    R.rooted.depth (.inl c) ≠ 0 ↔ D.depth c ≠ 0 :=
  R.baseDepth_pos c

theorem leaf_depth_positive (l : L) : R.rooted.depth (.inr l) ≠ 0 := by
  change R.baseDepth pivot + 1 ≠ 0
  omega

theorem old_bag_occurs {t : T} {v : Fin n} (mem : v ∈ D.bag t) :
    ∃ x : T ⊕ L, origin (pivot := pivot) x = t ∧ v ∈ R.rooted.bag x := by
  classical
  by_cases atPivot : t = pivot
  · subst t
    rcases R.cover v mem with hc | ⟨l,hl⟩
    · exact ⟨.inl pivot,rfl,by simpa [rooted,bag] using hc⟩
    · exact ⟨.inr l,rfl,hl⟩
  · exact ⟨.inl t,rfl,by simpa [rooted,bag,atPivot] using mem⟩

theorem rooted_adhesion_old (c : T) : R.rooted.adhesion (.inl c) = D.adhesion c := by
  by_cases dep : D.depth c = 0
  · have newZero : R.rooted.depth (.inl c) = 0 := by
      change R.baseDepth c = 0
      rw [baseDepth,dif_pos dep]
    rw [RootedTreeBags.adhesion,RootedTreeBags.adhesion,if_pos newZero,if_pos dep]
  · rw [R.rooted.adhesion_eq (t := .inl c) ((R.baseDepth_pos c).mpr dep)]
    exact R.adhesion_child c dep

theorem rooted_adhesion_leaf (l : L) :
    R.rooted.adhesion (.inr l) = R.leaf l ∩ R.center := by
  have dep : R.rooted.depth (.inr l) ≠ 0 := by
    change R.baseDepth pivot + 1 ≠ 0
    omega
  rw [R.rooted.adhesion_eq dep]
  exact R.inner_adhesion l

/-- All edges of an unaffected torso, including all virtual edges,
are exactly the old edges. -/
theorem outside_torso_eq {t : T} (hp : t ≠ pivot) :
    R.rooted.completedTorso (.inl t) = D.completedTorso t := by
  classical
  have bagEq : R.rooted.bag (.inl t) = D.bag t := by
    change R.bag (.inl t) = _
    simp [bag,hp]
  ext u v
  change (_ ∧ u ∈ R.rooted.bag (.inl t) ∧ v ∈ R.rooted.bag (.inl t) ∧ _) ↔
    (_ ∧ u ∈ D.bag t ∧ v ∈ D.bag t ∧ _)
  rw [bagEq]
  constructor
  · rintro ⟨ne,bu,bv,real | own | ⟨child,dep,par,ua,va⟩⟩
    · exact ⟨ne,bu,bv,Or.inl real⟩
    · rw [R.rooted_adhesion_old] at own
      exact ⟨ne,bu,bv,Or.inr (Or.inl own)⟩
    · cases child with
      | inl c =>
        have same := congrArg (origin (pivot := pivot)) par
        change origin (pivot := pivot) (R.parent (.inl c)) = t at same
        rw [R.parent_origin] at same
        rw [R.rooted_adhesion_old] at ua va
        exact ⟨ne,bu,bv,Or.inr (Or.inr ⟨c,(R.baseDepth_pos c).mp dep,same,ua,va⟩)⟩
      | inr l =>
        change Sum.inl pivot = Sum.inl t at par
        exact (hp (Sum.inl.inj par).symm).elim
  · rintro ⟨ne,bu,bv,real | own | ⟨c,dep,par,ua,va⟩⟩
    · exact ⟨ne,bu,bv,Or.inl real⟩
    · exact ⟨ne,bu,bv,Or.inr (Or.inl (by rwa [R.rooted_adhesion_old]))⟩
    · have par' : R.rooted.parent (.inl c) = .inl t :=
        (R.parent_outside (par.trans_ne hp)).trans (congrArg Sum.inl par)
      exact ⟨ne,bu,bv,Or.inr (Or.inr ⟨.inl c,(R.baseDepth_pos c).mpr dep,par',
        by rwa [R.rooted_adhesion_old],by rwa [R.rooted_adhesion_old]⟩)⟩

/-- The only new edge source at the replacement star is completion of
the intersections between the center and the leaves. -/
theorem new_torso_sources {x : T ⊕ L} {u v : Fin n}
    (atPivot : origin (pivot := pivot) x = pivot)
    (edge : (R.rooted.completedTorso x).Adj u v) :
    (D.completedTorso pivot).Adj u v ∨
      ∃ l, u ∈ R.leaf l ∩ R.center ∧ v ∈ R.leaf l ∩ R.center := by
  obtain ⟨ne,bu,bv,source⟩ := edge
  have oldu : u ∈ D.bag pivot := atPivot ▸ R.bag_sub x bu
  have oldv : v ∈ D.bag pivot := atPivot ▸ R.bag_sub x bv
  rcases source with real | own | ⟨c,dep,par,ua,va⟩
  · exact Or.inl ⟨ne,oldu,oldv,Or.inl real⟩
  · cases x with
    | inl t =>
      change t = pivot at atPivot
      subst t
      rw [R.rooted_adhesion_old] at own
      exact Or.inl ⟨ne,oldu,oldv,Or.inr (Or.inl own)⟩
    | inr l =>
      rw [R.rooted_adhesion_leaf] at own
      exact Or.inr ⟨l,own⟩
  · cases c with
    | inl c =>
      have hp := (congrArg (origin (pivot := pivot)) par).trans atPivot
      change origin (pivot := pivot) (R.parent (.inl c)) = pivot at hp
      rw [R.parent_origin] at hp
      rw [R.rooted_adhesion_old] at ua va
      exact Or.inl ⟨ne,oldu,oldv,Or.inr (Or.inr ⟨c,(R.baseDepth_pos c).mp dep,hp,ua,va⟩)⟩
    | inr l =>
      rw [R.rooted_adhesion_leaf] at ua va
      exact Or.inr ⟨l,ua,va⟩

#print axioms rooted
#print axioms adhesion_child
#print axioms outside_torso_eq
#print axioms new_torso_sources
end BagReplacement
end K5Audit.Local
