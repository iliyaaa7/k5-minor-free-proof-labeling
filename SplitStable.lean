import RawCones

namespace K5Audit.Local.RawBags

variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)}
    (D : RawBags (T := T) G)

structure Stable (t : T) : Prop where
  margin : ∃ v, D.home v = t
  connected : (D.coneGraph t).Connected
  contact : ∀ a ∈ D.adhesion t, ∃ v ∈ D.cone t, G.Adj v a

noncomputable def whole {t : T} (h : D.Stable t) : D.Node := by
  let v := Classical.choose h.margin
  have hv : D.home v = t := Classical.choose_spec h.margin
  let w : D.cone t := ⟨v,hv ▸ (Below.refl (D.home v))⟩
  exact ⟨t,⟨(D.coneGraph t).connectedComponentMk w,w,hv,rfl⟩⟩

@[simp] theorem whole_origin {t : T} (h : D.Stable t) : (D.whole h).1 = t := rfl

theorem whole_mem {t : T} (h : D.Stable t) (v : Fin n) :
    v ∈ D.part (D.whole h) ↔ v ∈ D.cone t := by
  constructor
  · exact fun m => ((D.mem_part _ v).mp m).choose
  · intro m
    obtain ⟨w,_,hw⟩ := (D.whole h).2.property
    exact (D.mem_part _ v).mpr ⟨m, (SimpleGraph.ConnectedComponent.sound
      (h.connected ⟨v,m⟩ w)).trans hw⟩

theorem whole_unique {t : T} (h : D.Stable t) {s : D.Node} (orig : s.1 = t) :
    s = D.whole h := by
  obtain ⟨v,mem,_⟩ := D.part_has_margin s
  have hv := ((D.mem_part s v).mp mem).choose
  have hit : v ∈ D.cone t := orig ▸ hv
  exact D.same_part orig mem ((D.whole_mem h v).mpr hit)

theorem whole_adhesion (kind : T → Kind) {t : T} (h : D.Stable t) :
    (D.split kind).adhesion (D.whole h) = D.adhesion t := by
  apply Finset.Subset.antisymm (D.split_adhesion_sub kind (D.whole h))
  intro a ha
  have outside : a ∉ D.cone t := fun h => ((D.cone_iff_occurs t a).mp h).1 ha
  obtain ⟨v,hv,e⟩ := h.contact a ha
  exact (D.regions.mem_boundary _ a).mpr
    ⟨fun x => outside ((D.whole_mem h a).mp x),v,(D.whole_mem h v).mpr hv,e⟩

theorem whole_bag (kind : T → Kind) {t : T} (h : D.Stable t) (v : Fin n) :
    (D.split kind).bag (D.whole h) v ↔ D.bag t v := by
  change D.homePart v = D.whole h ∨ v ∈ (D.split kind).adhesion (D.whole h) ↔
    D.home v = t ∨ v ∈ D.adhesion t
  rw [D.whole_adhesion kind h]
  exact or_congr ⟨congrArg Sigma.fst,fun eq => D.whole_unique h eq⟩ Iff.rfl

theorem whole_child (kind : T → Kind) {c : T} (dep : D.depth c ≠ 0)
    (child : D.Stable c) (par : D.Stable (D.parent c)) :
    (D.split kind).depth (D.whole child) ≠ 0 ∧
      (D.split kind).parent (D.whole child) = D.whole par := by
  let R := D.regions
  let x := D.whole child
  let y := D.whole par
  have incl : R.Above y x := by
    intro v mv
    exact (D.whole_mem par v).mpr (D.cone_le (.down (.refl _) dep) ((D.whole_mem child v).mp mv))
  have neq : y ≠ x := by
    intro same
    have eq : D.parent c = c := congrArg Sigma.fst same
    have step := D.depthStep c dep
    rw [eq] at step
    omega
  have strict : R.StrictAbove y x :=
    Finset.ssubset_iff_subset_ne.mpr ⟨incl,fun eq => neq (R.unique eq.symm)⟩
  have positive := (R.positive_iff x).mpr ⟨y,strict⟩
  refine ⟨positive,?_⟩
  obtain ⟨over,small⟩ := R.parent_spec ⟨y,strict⟩
  have lo : D.Below (D.parent c) (R.parent x).1 := D.part_ancestor (small y strict)
  have hi : D.Below (R.parent x).1 c := D.part_ancestor over.1
  have notChild : (R.parent x).1 ≠ c := by
    intro eq
    have same := D.whole_unique child eq
    exact (Finset.ssubset_iff_subset_ne.mp over).2 (congrArg D.part same.symm)
  have preceding {a b : T} (h : D.Below a b) (ne : a ≠ b) : D.Below a (D.parent b) := by
    cases h with
    | refl => exact (ne rfl).elim
    | down prev _ => exact prev
  exact D.whole_unique par (D.below_antisymm (preceding hi notChild) lo)

/-- Splitting preserves a torso exactly whenever its cone and all of its
immediate child cones already satisfy the normalization conditions. -/
theorem whole_torso (kind : T → Kind) {t : T} (stable : D.Stable t)
    (children : ∀ c, D.depth c ≠ 0 → D.parent c = t → D.Stable c) :
    (D.split kind).torso (D.whole stable) = D.torso t := by
  apply le_antisymm (D.split_torso_le kind (D.whole stable))
  intro u v edge
  obtain ⟨ne,hu,hv,source⟩ := edge
  refine ⟨ne,(D.whole_bag kind stable u).mpr hu,(D.whole_bag kind stable v).mpr hv,?_⟩
  rcases source with real | ⟨ua,va⟩ | ⟨c,dep,par,ua,va⟩
  · exact Or.inl real
  · exact Or.inr (Or.inl ⟨by rwa [D.whole_adhesion],by rwa [D.whole_adhesion]⟩)
  · let h := children c dep par
    have step := D.whole_child kind dep h (par.symm ▸ stable)
    have together : D.whole (par.symm ▸ stable : D.Stable (D.parent c)) = D.whole stable :=
      D.whole_unique stable par
    exact Or.inr (Or.inr ⟨D.whole h,step.1,step.2.trans together,
      by rwa [D.whole_adhesion],by rwa [D.whole_adhesion]⟩)

#print axioms whole_torso
end K5Audit.Local.RawBags
