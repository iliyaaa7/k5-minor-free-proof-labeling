import ForestCones

namespace K5Audit.Local.ForestBags
open SimpleGraph

variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : ForestBags (T := T) G)
variable (c : T) (positive : D.depth c ≠ 0)
include positive

private theorem parent_ne : D.parent c ≠ c := by
  intro same
  have step := D.depth_step c positive
  rw [same] at step
  omega

abbrev Kept (c : T) := {t : T // t ≠ c}

noncomputable def mergeNode (t : T) : Kept c := by
  classical
  exact if h : t = c then ⟨D.parent c,D.parent_ne c positive⟩ else ⟨t,h⟩

@[simp] theorem mergeNode_kept (t : Kept c) : D.mergeNode c positive t.val = t := by
  classical
  simp [mergeNode,t.property]

@[simp] theorem mergeNode_child :
    D.mergeNode c positive c = ⟨D.parent c,D.parent_ne c positive⟩ := by
  classical
  simp [mergeNode]

theorem mergeNode_fiber {t : T} {u : Kept c} :
    D.mergeNode c positive t = u ↔ t = u.val ∨ (t = c ∧ D.parent c = u.val) := by
  classical
  by_cases h : t = c
  · subst t
    have ne : c ≠ u.val := Ne.symm u.property
    simp [ne,Subtype.ext_iff]
  · simp [mergeNode,h,Subtype.ext_iff]

private noncomputable def keptParent (t : Kept c) : Kept c :=
  D.mergeNode c positive (D.parent t.val)

private theorem keptParent_decreases {t : Kept c} (nonroot : D.depth t.val ≠ 0) :
    D.depth (D.keptParent c positive t).val < D.depth t.val := by
  classical
  have step := D.depth_step t.val nonroot
  unfold keptParent mergeNode
  by_cases h : D.parent t.val = c
  · simp only [dif_pos h]
    have low := D.depth_step c positive
    rw [h] at step
    omega
  · simp only [dif_neg h]
    omega

private noncomputable def keptDepth (t : Kept c) : Nat :=
  if _h : D.depth t.val = 0 then 0 else keptDepth (D.keptParent c positive t) + 1
termination_by D.depth t.val
decreasing_by exact D.keptParent_decreases c positive _h

private theorem keptDepth_zero (t : Kept c) :
    D.keptDepth c positive t = 0 ↔ D.depth t.val = 0 := by
  rw [keptDepth]
  split <;> simp_all

private theorem keptDepth_step (t : Kept c) (h : D.keptDepth c positive t ≠ 0) :
    D.keptDepth c positive (D.keptParent c positive t) + 1 = D.keptDepth c positive t := by
  conv_rhs => rw [keptDepth]
  rw [dif_neg (fun eq => h ((D.keptDepth_zero c positive t).mpr eq))]

omit positive in
private theorem roots_in_cone (connected : ∀ t, (G.induce (D.cone t)).Connected)
    {t : T} {u v : Fin n} (hu : u ∈ D.cone t) (hv : v ∈ D.cone t) : D.root u = D.root v := by
  have travel {a b : D.cone t} (w : (G.induce (D.cone t)).Walk a b) :
      D.root a.val = D.root b.val := by
    induction w with
    | nil => rfl
    | cons edge _ ih => exact (D.root_agree edge).trans ih
  obtain ⟨p⟩ := (connected t) ⟨u,hu⟩ ⟨v,hv⟩
  exact travel p

/-- Contract the parent edge of c. The parent bag absorbs the margin of c,
and every other surviving margin and adhesion is inherited verbatim. -/
noncomputable def merge (connected : ∀ t, (G.induce (D.cone t)).Connected) : ForestBags (T := Kept c) G where
  parent := D.keptParent c positive
  depth := D.keptDepth c positive
  kind := fun t => D.kind t.val
  home := fun v => D.mergeNode c positive (D.home v)
  root := fun v => D.mergeNode c positive (D.root v)
  adhesion := fun t => D.adhesion t.val
  depth_step := D.keptDepth_step c positive
  leaders := fun t => by
    obtain ⟨v,h⟩ := D.leaders t.val
    exact ⟨v,by rw [h,D.mergeNode_kept]⟩
  root_depth := fun v => by
    have ne : D.root v ≠ c := fun eq => positive (eq ▸ D.root_depth v)
    apply (D.keptDepth_zero c positive _).mpr
    have key := D.mergeNode_kept c positive ⟨D.root v,ne⟩
    rw [key]
    exact D.root_depth v
  root_agree := fun {_ _} edge => congrArg (D.mergeNode c positive) (D.root_agree edge)
  home_root := by
    intro t v home zero
    have dep := (D.keptDepth_zero c positive t).mp zero
    rcases (D.mergeNode_fiber c positive).mp home with kept | ⟨removed,par⟩
    · exact (congrArg (D.mergeNode c positive) (D.home_root t.val v kept dep)).trans
        (D.mergeNode_kept c positive t)
    · have atC : v ∈ D.cone t.val := by
        change D.Descends t.val (D.home v)
        rw [removed,← par]
        exact .down (.self _) positive
      obtain ⟨x,xh⟩ := D.leaders t.val
      have inMargin : x ∈ D.cone t.val := by
        change D.Descends t.val (D.home x)
        rw [xh]
        exact .self _
      have child : D.root v = t.val :=
        (D.roots_in_cone connected atC inMargin).trans (D.home_root t.val x xh dep)
      rw [child,D.mergeNode_kept]
  root_walk := by
    intro t x y ex ey
    have old (v : Fin n) (h : D.mergeNode c positive (D.root v) = t) : D.root v = t.val := by
      rcases (D.mergeNode_fiber c positive).mp h with h | ⟨eq,_⟩
      · exact h
      · exact (positive (eq ▸ D.root_depth v)).elim
    obtain ⟨p,hp⟩ := D.root_walk t.val x y (old x ex) (old y ey)
    exact ⟨p,fun v mem => by rw [hp v mem,D.mergeNode_kept]⟩
  adhesion_empty := fun t => (D.adhesion_empty t.val).trans (D.keptDepth_zero c positive t).symm
  adhesion_size := fun t => D.adhesion_size t.val
  parent_bag := by
    intro t v mem
    rcases D.parent_bag t.val v mem with home | adh
    · exact Or.inl (congrArg (D.mergeNode c positive) home)
    · classical
      by_cases h : D.parent t.val = c
      · have ha : v ∈ D.adhesion c := h ▸ adh
        rcases D.parent_bag c v ha with parentHome | parentAdh
        · apply Or.inl
          rw [keptParent,h,parentHome,D.mergeNode_child]
          exact D.mergeNode_kept c positive ⟨D.parent c,D.parent_ne c positive⟩
        · exact Or.inr (by simpa [keptParent,h] using parentAdh)
      · exact Or.inr (by simpa [keptParent,mergeNode,h] using adh)
  coverage := by
    intro v u edge
    have go (x y : Fin n) (mem : y ∈ D.adhesion (D.home x)) :
        D.mergeNode c positive (D.home x) = D.mergeNode c positive (D.home y) ∨
        y ∈ D.adhesion (D.mergeNode c positive (D.home x)).val := by
      classical
      by_cases h : D.home x = c
      · rw [h,D.mergeNode_child]
        rcases D.parent_bag c y (h ▸ mem) with home | adh
        · exact Or.inl (by
            rw [home]
            exact (D.mergeNode_kept c positive ⟨D.parent c,D.parent_ne c positive⟩).symm)
        · exact Or.inr adh
      · exact Or.inr (by simpa [mergeNode,h] using mem)
    rcases D.coverage edge with eq | adh | adh
    · exact Or.inl (congrArg (D.mergeNode c positive) eq)
    · exact (go v u adh).imp_right Or.inl
    · exact (go u v adh).imp Eq.symm Or.inr

variable (connected : ∀ t, (G.induce (D.cone t)).Connected)

theorem merge_desc {a b : T} (h : D.Descends a b) :
    (D.merge c positive connected).Descends (D.mergeNode c positive a) (D.mergeNode c positive b) := by
  classical
  induction h with
  | self => exact .self _
  | @down b _ dep ih =>
    by_cases removed : b = c
    · subst b
      have rep : D.mergeNode c positive (D.parent c) = D.mergeNode c positive c := by
        rw [D.mergeNode_child]
        exact D.mergeNode_kept c positive ⟨D.parent c,D.parent_ne c positive⟩
      exact rep ▸ ih
    · let kept : Kept c := ⟨b,removed⟩
      have step : (D.merge c positive connected).depth kept ≠ 0 :=
        fun h => dep ((D.keptDepth_zero c positive kept).mp h)
      have next : (D.merge c positive connected).Descends (D.mergeNode c positive a) kept :=
        .down ih step
      have eq : D.mergeNode c positive b = kept := D.mergeNode_kept c positive kept
      exact eq.symm ▸ next

theorem desc_of_merge {a b : Kept c} (h : (D.merge c positive connected).Descends a b) :
    D.Descends a.val b.val := by
  classical
  induction h with
  | self => exact .self _
  | @down b _ dep ih =>
    have nonzero : D.depth b.val ≠ 0 := fun h => dep ((D.keptDepth_zero c positive b).mpr h)
    change D.Descends a.val (D.mergeNode c positive (D.parent b.val)).val at ih
    by_cases h : D.parent b.val = c
    · rw [h,D.mergeNode_child] at ih
      have path : D.Descends a.val c := .down ih positive
      exact .down (h.symm ▸ path) nonzero
    · have eq : D.mergeNode c positive (D.parent b.val) = ⟨D.parent b.val,h⟩ :=
        D.mergeNode_kept c positive ⟨D.parent b.val,h⟩
      rw [eq] at ih
      exact .down ih nonzero

/-- Contracting a node with its parent preserves the original cone at
every surviving node. Hence sanity is preserved by the contraction. -/
theorem merge_cone (a : Kept c) : (D.merge c positive connected).cone a = D.cone a.val := by
  classical
  ext v
  change (D.merge c positive connected).Descends a (D.mergeNode c positive (D.home v)) ↔
    D.Descends a.val (D.home v)
  constructor
  · intro h
    have path := D.desc_of_merge c positive connected h
    by_cases removed : D.home v = c
    · rw [removed,D.mergeNode_child] at path
      rw [removed]
      exact .down path positive
    · have eq : D.mergeNode c positive (D.home v) = ⟨D.home v,removed⟩ :=
        D.mergeNode_kept c positive ⟨D.home v,removed⟩
      rw [eq] at path
      exact path
  · intro h
    have path := D.merge_desc c positive connected h
    rw [D.mergeNode_kept] at path
    exact path

def merge_keeps_sanity
    (contact : ∀ t a, a ∈ D.adhesion t → ∃ v ∈ D.cone t, G.Adj v a) :
    SaneCones (D.merge c positive connected) :=
  (D.merge c positive connected).saneConesOf
    (fun t => by rw [D.merge_cone c positive connected]; exact connected t.val)
    (fun t a h => by rw [D.merge_cone c positive connected]; exact contact t.val a h)

/-- Incidence in the merged parent bag is precisely the union of the old
parent and child incidences. -/
theorem merge_parent_bag (v : Fin n) :
    (D.merge c positive connected).bag ⟨D.parent c,D.parent_ne c positive⟩ v ↔
      D.bag (D.parent c) v ∨ D.bag c v := by
  change (D.mergeNode c positive (D.home v) =
    ⟨D.parent c,D.parent_ne c positive⟩ ∨ v ∈ D.adhesion (D.parent c)) ↔ _
  rw [D.mergeNode_fiber c positive]
  constructor
  · rintro ((h | ⟨h,_⟩) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
  · rintro ((h | h) | (h | h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨h,rfl⟩)
    · rcases D.parent_bag c v h with home | adh
      · exact Or.inl (Or.inl home)
      · exact Or.inr adh

theorem merge_other_bag {t : Kept c} (different : t.val ≠ D.parent c) (v : Fin n) :
    (D.merge c positive connected).bag t v ↔ D.bag t.val v := by
  change (D.mergeNode c positive (D.home v) = t ∨ v ∈ D.adhesion t.val) ↔
    (D.home v = t.val ∨ v ∈ D.adhesion t.val)
  rw [D.mergeNode_fiber c positive]
  simp [Ne.symm different]

/-- At a surviving node other than the merged parent, all its torso edges
are unchanged, including the edges contributed by neighboring bags. -/
theorem merge_other_torso {t : Kept c} (different : t.val ≠ D.parent c) :
    (D.merge c positive connected).torso t = D.torso t.val := by
  ext u v
  constructor
  · rintro ⟨ne,hu,hv,kind⟩
    refine ⟨ne,(D.merge_other_bag c positive connected different u).mp hu,
      (D.merge_other_bag c positive connected different v).mp hv,?_⟩
    rcases kind with e | both | ⟨a,dep,par,c1,c2⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl both)
    · have parOld : D.parent a.val = t.val := by
        change D.mergeNode c positive (D.parent a.val) = t at par
        exact ((D.mergeNode_fiber c positive).mp par).resolve_right (fun h => different h.2.symm)
      have depthOld : D.depth a.val ≠ 0 := fun h => dep ((D.keptDepth_zero c positive a).mpr h)
      exact Or.inr (Or.inr ⟨a.val,depthOld,parOld,c1,c2⟩)
  · rintro ⟨ne,hu,hv,kind⟩
    refine ⟨ne,(D.merge_other_bag c positive connected different u).mpr hu,
      (D.merge_other_bag c positive connected different v).mpr hv,?_⟩
    rcases kind with e | both | ⟨a,dep,par,c1,c2⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl both)
    · have stays : a ≠ c := fun h => different (par.symm.trans (congrArg D.parent h))
      let b : Kept c := ⟨a,stays⟩
      have dp : (D.merge c positive connected).depth b ≠ 0 :=
        fun h => dep ((D.keptDepth_zero c positive b).mp h)
      have parent : (D.merge c positive connected).parent b = t := by
        change D.mergeNode c positive (D.parent a) = t
        rw [par,D.mergeNode_kept]
      exact Or.inr (Or.inr ⟨b,dp,parent,c1,c2⟩)

theorem parent_child_intersection (v : Fin n) :
    D.bag (D.parent c) v ∧ D.bag c v ↔ v ∈ D.adhesion c := by
  have step := D.depth_step c positive
  rw [and_comm]
  exact K5Audit.exact_parent_intersection D.home (fun t u => u ∈ D.adhesion t) D.parent D.depth
    c v (by omega) D.parent_bag D.earlier

omit positive in
theorem torso_exterior_margin (v : Fin n) :
    D.bag c v ∧ v ∉ D.adhesion c ↔ D.home v = c := by
  constructor
  · rintro ⟨h,notAdh⟩
    exact h.resolve_right notAdh
  · intro home
    exact ⟨Or.inl home,fun mem => by have h := D.earlier c v mem; rw [home] at h; omega⟩

/-- The new torso can retain only edges already present in one of the
two original torsos, even when some adhesion edges were virtual. -/
theorem merge_parent_torso_le :
    (D.merge c positive connected).torso ⟨D.parent c,D.parent_ne c positive⟩ ≤
      D.torso (D.parent c) ⊔ D.torso c := by
  intro u v newEdge
  obtain ⟨ne,hu,hv,source⟩ := newEdge
  have inU := (D.merge_parent_bag c positive connected u).mp hu
  have inV := (D.merge_parent_bag c positive connected v).mp hv
  change (D.torso (D.parent c)).Adj u v ∨ (D.torso c).Adj u v
  rcases source with real | ⟨ua,va⟩ | ⟨d,dep,par,uda,vda⟩
  · have covered (a b : Fin n) (pa : D.bag (D.parent c) a) (cb : D.bag c b)
        (edge : G.Adj a b) : D.bag c a ∨ D.bag (D.parent c) b := by
      classical
      by_cases pb : D.bag (D.parent c) b
      · exact Or.inr pb
      · have hb : D.home b = c := by
          apply cb.resolve_right
          intro h
          exact pb (D.parent_bag c b h)
        have cone : b ∈ D.cone c := by
          change D.Descends c (D.home b)
          rw [hb]
          exact .self _
        have out : a ∉ D.cone c := by
          intro h
          have lower := Descends.depth_le D h
          have step := D.depth_step c positive
          change D.depth c ≤ D.depth (D.home a) at lower
          rcases pa with eq | mem
          · rw [eq] at lower
            omega
          · have top := D.earlier (D.parent c) a mem
            omega
        exact Or.inl (Or.inr (D.cone_separates cone out (G.symm edge)))
    rcases inU with aParent | aChild <;> rcases inV with bParent | bChild
    · exact Or.inl ⟨ne,aParent,bParent,Or.inl real⟩
    · rcases covered u v aParent bChild real with ac | bp
      · exact Or.inr ⟨ne,ac,bChild,Or.inl real⟩
      · exact Or.inl ⟨ne,aParent,bp,Or.inl real⟩
    · rcases covered v u bParent aChild (G.symm real) with bc | ap
      · exact Or.inr ⟨ne,aChild,bc,Or.inl real⟩
      · exact Or.inl ⟨ne,ap,bParent,Or.inl real⟩
    · exact Or.inr ⟨ne,aChild,bChild,Or.inl real⟩
  · exact Or.inl ⟨ne,Or.inr ua,Or.inr va,Or.inr (Or.inl ⟨ua,va⟩)⟩
  · change D.mergeNode c positive (D.parent d.val) = ⟨D.parent c,D.parent_ne c positive⟩ at par
    have oldDep : D.depth d.val ≠ 0 := fun h => dep ((D.keptDepth_zero c positive _).mpr h)
    rcases (D.mergeNode_fiber c positive).mp par with par | ⟨par,_⟩
    · change D.parent d.val = D.parent c at par
      have beforeU : D.bag (D.parent d.val) u := D.parent_bag d.val u uda
      have beforeV : D.bag (D.parent d.val) v := D.parent_bag d.val v vda
      rw [par] at beforeU beforeV
      exact Or.inl ⟨ne,beforeU,beforeV,Or.inr (Or.inr ⟨d.val,oldDep,par,uda,vda⟩)⟩
    · exact Or.inr ⟨ne,par ▸ D.parent_bag d.val u uda,par ▸ D.parent_bag d.val v vda,
        Or.inr (Or.inr ⟨d.val,oldDep,par,uda,vda⟩)⟩

#print axioms merge_parent_torso_le
#print axioms merge_other_torso

#print axioms merge_cone
#print axioms merge_keeps_sanity
end K5Audit.Local.ForestBags
