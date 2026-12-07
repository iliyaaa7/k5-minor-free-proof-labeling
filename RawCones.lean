import RegionForest

namespace K5Audit.Local
open SimpleGraph

/-- Rooted bag data before component splitting. Margins may be empty
and no connectivity of cones is assumed. -/
structure RawBags {n : Nat} {T : Type} (G : SimpleGraph (Fin n)) where
  parent : T → T
  depth : T → Nat
  home : Fin n → T
  adhesion : T → Finset (Fin n)
  depthStep : ∀ t, depth t ≠ 0 → depth (parent t)+1 = depth t
  rootEmpty : ∀ t, depth t = 0 → adhesion t = ∅
  width : ∀ t, (adhesion t).card ≤ 3
  parentBag : ∀ t v, v ∈ adhesion t → home v = parent t ∨ v ∈ adhesion (parent t)
  cover : ∀ ⦃u v⦄, G.Adj u v → home u = home v ∨ v ∈ adhesion (home u) ∨ u ∈ adhesion (home v)

namespace RawBags
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : RawBags (T := T) G)

inductive Below : T → T → Prop
  | refl (t : T) : Below t t
  | down {t c : T} : Below t (D.parent c) → D.depth c ≠ 0 → Below t c

theorem below_trans {t u v : T} (tu : D.Below t u) (uv : D.Below u v) : D.Below t v := by
  induction uv with
  | refl => exact tu
  | down _ dep ih => exact .down ih dep

theorem below_depth {t u : T} (h : D.Below t u) : D.depth t ≤ D.depth u := by
  induction h with
  | refl => exact le_rfl
  | @down c _ dep ih =>
    have := D.depthStep c dep
    omega

theorem below_antisymm {t u : T} (h : D.Below t u) (other : D.Below u t) : t = u := by
  cases h with
  | refl => rfl
  | down p dep =>
    have low := D.below_depth p
    have high := D.below_depth other
    have step := D.depthStep u dep
    omega

theorem below_line {t u w : T} (h : D.Below t w) (k : D.Below u w) :
    D.Below t u ∨ D.Below u t := by
  induction h generalizing u with
  | refl => exact Or.inr k
  | @down c p dep ih =>
    cases k with
    | refl => exact Or.inl (.down p dep)
    | down past _ => exact ih past

theorem first_child {t u : T} (h : D.Below t u) :
    t = u ∨ ∃ c, D.depth c ≠ 0 ∧ D.parent c = t ∧ D.Below c u := by
  induction h with
  | refl => exact Or.inl rfl
  | @down c _ dep ih =>
    rcases ih with par | ⟨v,vd,vp,tail⟩
    · exact Or.inr ⟨c,dep,par.symm,.refl _⟩
    · exact Or.inr ⟨v,vd,vp,.down tail dep⟩

theorem adhesion_early (t : T) (v : Fin n) (mem : v ∈ D.adhesion t) :
    D.depth (D.home v) < D.depth t :=
  (K5Audit.adhesion_home_depth D.home (fun t v => v ∈ D.adhesion t) D.parent D.depth
    (fun a z h => by
      have dep : D.depth a ≠ 0 := fun hz => by simp [D.rootEmpty a hz] at h
      have step := D.depthStep a dep
      exact ⟨by omega,D.parentBag a z h⟩) t v mem).1

theorem adhesion_below (t : T) (v : Fin n) (mem : v ∈ D.adhesion t) :
    D.Below (D.home v) t := by
  have dep : D.depth t ≠ 0 := fun hz => by simp [D.rootEmpty t hz] at mem
  apply Below.down _ dep
  rcases D.parentBag t v mem with eq | keep
  · rw [eq]
    exact .refl _
  · exact adhesion_below (D.parent t) v keep
termination_by D.depth t
decreasing_by have := D.depthStep t dep; omega

private theorem adhesion_up {s t : T} {v : Fin n}
    (down : D.Below s t) (mem : v ∈ D.adhesion t) :
    v ∈ D.adhesion s ∨ D.Below s (D.home v) := by
  induction down with
  | refl => exact Or.inl mem
  | @down c p _ ih =>
    rcases D.parentBag c v mem with eq | keep
    · exact Or.inr (eq.symm ▸ p)
    · exact ih keep

def cone (t : T) : Set (Fin n) := {v | D.Below t (D.home v)}

theorem cone_le {s t : T} (h : D.Below s t) : D.cone t ⊆ D.cone s :=
  fun _ v => D.below_trans h v

theorem separator (t : T) {u v : Fin n} (inside : u ∈ D.cone t)
    (outside : v ∉ D.cone t) (edge : G.Adj u v) : v ∈ D.adhesion t := by
  rcases D.cover edge with eq | adh | adh
  · have h : D.Below t (D.home v) := eq ▸ inside
    exact (outside h).elim
  · exact (D.adhesion_up inside adh).resolve_right outside
  · exact (outside (D.below_trans inside (D.adhesion_below _ _ adh))).elim

def bag (t : T) (v : Fin n) : Prop := D.home v = t ∨ v ∈ D.adhesion t

/-- A vertex belongs to a cone exactly when it appears below the node
and does not belong to the node's incoming adhesion. -/
theorem cone_iff_occurs (t : T) (v : Fin n) :
    v ∈ D.cone t ↔ v ∉ D.adhesion t ∧ ∃ b, D.Below t b ∧ D.bag b v := by
  constructor
  · intro h
    refine ⟨?_,D.home v,h,Or.inl rfl⟩
    intro ha
    have earlier := D.adhesion_early t v ha
    have later := D.below_depth h
    omega
  · rintro ⟨outside,b,below,home | adhesion⟩
    · change D.Below t (D.home v)
      rw [home]
      exact below
    · exact (D.adhesion_up below adhesion).resolve_left outside

def torso (t : T) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ D.bag t u ∧ D.bag t v ∧
    (G.Adj u v ∨ (u ∈ D.adhesion t ∧ v ∈ D.adhesion t) ∨
      ∃ c, D.depth c ≠ 0 ∧ D.parent c = t ∧ u ∈ D.adhesion c ∧ v ∈ D.adhesion c)
  symm := by
    rintro u v ⟨ne,bu,bv,e⟩
    refine ⟨ne.symm,bv,bu,?_⟩
    rcases e with edge | ⟨a,b⟩ | ⟨c,dep,par,a,b⟩
    · exact Or.inl (G.symm edge)
    · exact Or.inr (Or.inl ⟨b,a⟩)
    · exact Or.inr (Or.inr ⟨c,dep,par,b,a⟩)
  loopless := fun _ e => e.1 rfl

abbrev coneGraph (t : T) := G.induce (D.cone t)

abbrev Parts (t : T) :=
  {C : (D.coneGraph t).ConnectedComponent //
    ∃ v : D.cone t, D.home v.val = t ∧ (D.coneGraph t).connectedComponentMk v = C}

abbrev Node := Sigma D.Parts

noncomputable def part (s : D.Node) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v =>
    ∃ h : v ∈ D.cone s.1, (D.coneGraph s.1).connectedComponentMk ⟨v,h⟩ = s.2.val)

theorem mem_part (s : D.Node) (v : Fin n) :
    v ∈ D.part s ↔ ∃ h : v ∈ D.cone s.1,
      (D.coneGraph s.1).connectedComponentMk ⟨v,h⟩ = s.2.val := by
  classical
  simp [part]

def homePart (v : Fin n) : D.Node :=
  let x : D.cone (D.home v) := ⟨v,.refl _⟩
  ⟨D.home v,⟨(D.coneGraph _).connectedComponentMk x,x,rfl,rfl⟩⟩

theorem home_part_mem (v : Fin n) : v ∈ D.part (D.homePart v) :=
  (D.mem_part _ _).mpr ⟨.refl _,rfl⟩

theorem part_has_margin (s : D.Node) : ∃ v ∈ D.part s, D.home v = s.1 := by
  obtain ⟨v,home,where'⟩ := s.2.property
  exact ⟨v.val,(D.mem_part s v.val).mpr ⟨v.property,where'⟩,home⟩

theorem same_part {s t : D.Node} {v : Fin n} (same : s.1 = t.1)
    (hs : v ∈ D.part s) (ht : v ∈ D.part t) : s = t := by
  rcases s with ⟨a,A⟩
  rcases t with ⟨b,B⟩
  change a = b at same
  subst b
  obtain ⟨hm,eq⟩ := (D.mem_part _ _).mp hs
  obtain ⟨_,eq'⟩ := (D.mem_part _ _).mp ht
  have identical : A = B := Subtype.ext (eq.symm.trans eq')
  exact congrArg (Sigma.mk a) identical

theorem part_le_of_common {s t : D.Node} {v : Fin n} (before : D.Below t.1 s.1)
    (hs : v ∈ D.part s) (ht : v ∈ D.part t) : D.part s ⊆ D.part t := by
  obtain ⟨vInS,vS⟩ := (D.mem_part s v).mp hs
  obtain ⟨vInT,vT⟩ := (D.mem_part t v).mp ht
  intro w hw
  obtain ⟨wInS,wS⟩ := (D.mem_part s w).mp hw
  let incl : D.coneGraph s.1 →g D.coneGraph t.1 :=
    ⟨fun x => ⟨x.val,D.cone_le before x.property⟩,fun e => e⟩
  have connected :=
    ConnectedComponent.exact (vS.trans wS.symm)
  obtain ⟨p⟩ := connected
  exact (D.mem_part t w).mpr ⟨D.cone_le before wInS,
    (ConnectedComponent.sound (p.map incl).reachable).symm.trans vT⟩

theorem home_is_smallest (s : D.Node) (v : Fin n) (mem : v ∈ D.part s) :
    D.part (D.homePart v) ⊆ D.part s :=
  D.part_le_of_common ((D.mem_part s v).mp mem).choose (D.home_part_mem v) mem

theorem part_ancestor {s t : D.Node} (inc : D.part s ⊆ D.part t) : D.Below t.1 s.1 := by
  obtain ⟨x,xm,home⟩ := D.part_has_margin s
  have c := ((D.mem_part t x).mp (inc xm)).choose
  change D.Below t.1 (D.home x) at c
  rwa [home] at c

theorem connected_part (s : D.Node) : (G.induce (D.part s : Set (Fin n))).Connected := by
  let C := s.2.val
  let f : ((D.coneGraph s.1).induce C.supp) →g (G.induce (D.part s : Set (Fin n))) :=
    ⟨fun v => ⟨v.val.val,(D.mem_part s _).mpr ⟨v.val.property,v.property⟩⟩,fun e => e⟩
  have onto : Function.Surjective f := by
    rintro ⟨v,h⟩
    obtain ⟨inCone,inPart⟩ := (D.mem_part s v).mp h
    exact ⟨⟨⟨v,inCone⟩,inPart⟩,rfl⟩
  exact C.connected_induce_supp.map f onto

theorem exterior_not_in_cone (s : D.Node) {u v : Fin n} (um : u ∈ D.part s)
    (out : v ∉ D.part s) (edge : G.Adj u v) : v ∉ D.cone s.1 := by
  intro vm
  obtain ⟨inCone,inPart⟩ := (D.mem_part s u).mp um
  have e : (D.coneGraph s.1).Adj ⟨u,inCone⟩ ⟨v,vm⟩ := edge
  exact out ((D.mem_part s v).mpr ⟨vm,(ConnectedComponent.connectedComponentMk_eq_of_adj e).symm.trans inPart⟩)

private theorem part_edges_nested {u v : Fin n} (edge : G.Adj u v) :
    D.part (D.homePart u) ⊆ D.part (D.homePart v) ∨
      D.part (D.homePart v) ⊆ D.part (D.homePart u) := by
  have one {a b : Fin n} (older : D.Below (D.home a) (D.home b)) (edge : G.Adj a b) :
      D.part (D.homePart b) ⊆ D.part (D.homePart a) := by
    have mem : b ∈ D.part (D.homePart a) := by
      have e : (D.coneGraph (D.home a)).Adj ⟨a,.refl _⟩ ⟨b,older⟩ := edge
      exact (D.mem_part _ _).mpr ⟨older,(ConnectedComponent.connectedComponentMk_eq_of_adj e).symm⟩
    exact D.home_is_smallest _ _ mem
  rcases D.cover edge with eq | ad | ad
  · exact Or.inr (one (eq ▸ Below.refl (D := D) (D.home u)) edge)
  · exact Or.inl (one (D.adhesion_below _ _ ad) (G.symm edge))
  · exact Or.inr (one (D.adhesion_below _ _ ad) edge)

noncomputable def regions : RegionFamily (T := D.Node) G where
  region := D.part
  home := D.homePart
  unique := by
    intro s t eq
    have same := D.below_antisymm (D.part_ancestor eq.ge) (D.part_ancestor eq.le)
    obtain ⟨v,vm,_⟩ := D.part_has_margin s
    exact D.same_part same vm (eq ▸ vm)
  leaders := by
    intro s
    obtain ⟨v,vm,home⟩ := D.part_has_margin s
    exact ⟨v,D.same_part home (D.home_part_mem v) vm⟩
  atHome := D.home_part_mem
  homeSmall := D.home_is_smallest
  nested := by
    intro s t v hs ht
    rcases D.below_line ((D.mem_part s v).mp hs).choose ((D.mem_part t v).mp ht).choose with h | h
    · exact Or.inr (D.part_le_of_common h ht hs)
    · exact Or.inl (D.part_le_of_common h hs ht)
  edgeNested := @D.part_edges_nested
  connected := D.connected_part
  boundaryBound := by
    classical
    intro s
    apply le_trans (Finset.card_le_card ?_) (D.width s.1)
    intro a am
    obtain ⟨out,u,um,e⟩ := (Finset.mem_filter.mp am).2
    exact D.separator s.1 ((D.mem_part s u).mp um).choose (D.exterior_not_in_cone s um out e) e

noncomputable abbrev split (kind : T → Kind) : ForestBags (T := D.Node) G :=
  D.regions.forest (fun s => kind s.1)

theorem split_sane_connected (kind : T → Kind) (s : D.Node) :
    (G.induce ((D.split kind).cone s)).Connected :=
  D.regions.sane_connected (fun s => kind s.1) s

theorem split_sane_contact (kind : T → Kind) (s : D.Node) (a : Fin n)
    (h : a ∈ (D.split kind).adhesion s) : ∃ v ∈ (D.split kind).cone s, G.Adj v a :=
  D.regions.sane_contact (fun s => kind s.1) s a h

theorem split_adhesion_sub (kind : T → Kind) (s : D.Node) :
    (D.split kind).adhesion s ⊆ D.adhesion s.1 := by
  intro a bound
  obtain ⟨outside,u,um,e⟩ := (D.regions.mem_boundary s a).mp bound
  exact D.separator s.1 ((D.mem_part s u).mp um).choose (D.exterior_not_in_cone s um outside e) e

theorem split_bag_sub (kind : T → Kind) (s : D.Node) {v : Fin n}
    (h : (D.split kind).bag s v) : D.bag s.1 v := by
  rcases h with home | boundary
  · exact Or.inl (congrArg Sigma.fst home)
  · exact Or.inr (D.split_adhesion_sub kind s boundary)

/-- If empty-margin cone components disappear between a surviving child
and its new parent, all edges contributed by the new adhesion were in
the old torso, through the first old child on that ancestor chain. -/
theorem split_child_adhesion (kind : T → Kind) {s c : D.Node}
    (dep : (D.split kind).depth c ≠ 0) (par : (D.split kind).parent c = s) :
    ∃ b, D.depth b ≠ 0 ∧ D.parent b = s.1 ∧ (D.split kind).adhesion c ⊆ D.adhesion b := by
  let R := D.regions
  obtain ⟨strict,minimum⟩ := R.parent_spec ((R.positive_iff c).mp dep)
  change R.parent c = s at par
  rw [par] at strict minimum
  have inc : D.part c ⊆ D.part s := strict.1
  have unequal : s.1 ≠ c.1 := by
    intro equal
    obtain ⟨v,vm,_⟩ := D.part_has_margin c
    have same := D.same_part equal (inc vm) vm
    exact (Finset.ssubset_iff_subset_ne.mp strict).2 (congrArg D.part same.symm)
  obtain ⟨b,bd,bp,tail⟩ := (D.first_child (D.part_ancestor inc)).resolve_left unequal
  refine ⟨b,bd,bp,?_⟩
  intro a h
  obtain ⟨_,u,um,e⟩ := (R.mem_boundary c a).mp h
  have older : R.Above (R.home a) s := minimum _ (R.boundary_home h)
  have head := D.part_ancestor older
  have prev := D.below_depth head
  change D.depth (D.home a) ≤ D.depth s.1 at prev
  have level := D.depthStep b bd
  rw [bp] at level
  have exterior : a ∉ D.cone b := by
    intro inCone
    have upper := D.below_depth inCone
    change D.depth b ≤ D.depth (D.home a) at upper
    omega
  exact D.separator b (D.cone_le tail ((D.mem_part c u).mp um).choose) exterior e

theorem split_torso_le (kind : T → Kind) (s : D.Node) :
    (D.split kind).torso s ≤ D.torso s.1 := by
  intro u v edge
  obtain ⟨ne,hu,hv,source⟩ := edge
  refine ⟨ne,D.split_bag_sub kind s hu,D.split_bag_sub kind s hv,?_⟩
  rcases source with real | ⟨ua,va⟩ | ⟨c,dep,par,ua,va⟩
  · exact Or.inl real
  · exact Or.inr (Or.inl ⟨D.split_adhesion_sub kind s ua,D.split_adhesion_sub kind s va⟩)
  · obtain ⟨b,bd,bp,incl⟩ := D.split_child_adhesion kind dep par
    exact Or.inr (Or.inr ⟨b,bd,bp,incl ua,incl va⟩)

#print axioms split_torso_le
#print axioms split_sane_connected
end RawBags
end K5Audit.Local
