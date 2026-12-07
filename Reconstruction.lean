import RecordSoundness
import K5Core

namespace K5Audit.Local
open Target

variable {V : Type} {adj : V → V → Prop} {id : V → Nat} {torso : TorsoVerifier}

abbrev Nodes (views : AcceptedViews adj id torso) := { r : Record // views.HasRecord r }

def homeNode (views : AcceptedViews adj id torso) (v : V) : Nodes views :=
  ⟨(views.vertex v).home, views.homeHasRecord v⟩

def adhesion (views : AcceptedViews adj id torso) (t : Nodes views) (v : V) : Prop :=
  ∃ a ∈ t.val.adhesion, a.id = id v

def depth {views : AcceptedViews adj id torso} (t : Nodes views) : Nat := t.val.depth

theorem leader_injective (views : AcceptedViews adj id torso)
    (injective : Function.Injective id) :
    Function.Injective (fun t : Nodes views => t.val.leader) := by
  rintro ⟨r, hr⟩ ⟨s, hs⟩ same
  obtain ⟨v,h,hv,rfl⟩ := hr
  obtain ⟨w,k,hw,rfl⟩ := hs
  exact Subtype.ext (views.uniqueRecord injective hv hw same)

theorem existsParent (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x)
    (t : Nodes views) (positive : depth t ≠ 0) :
    ∃ p : Nodes views, t.val.parent = some p.val.leader ∧ depth p + 1 = depth t := by
  obtain ⟨w,h,hh,eq⟩ := t.property
  have shape := views.shape w h hh
  have hshape : recordShape t.val = true := eq ▸ shape
  have hasBoundary : t.val.adhesion ≠ [] := by
    intro empty
    simp [recordShape, depth, empty, show t.val.depth ≠ 0 from positive] at hshape
  cases hlist : t.val.adhesion with
  | nil => exact (hasBoundary hlist).elim
  | cons a tail =>
    have ha : a ∈ t.val.adhesion := by simp [hlist]
    obtain ⟨_, p, _, hp, link, d, _⟩ := views.ancestryStep symm t.property ha
    exact ⟨⟨p,hp⟩, link, d⟩

noncomputable def parentNode (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (t : Nodes views) : Nodes views :=
  if h : depth t = 0 then t else Classical.choose (existsParent views symm t h)

theorem parent_spec (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (t : Nodes views) (positive : depth t ≠ 0) :
    t.val.parent = some (parentNode views symm t).val.leader ∧
      depth (parentNode views symm t) + 1 = depth t := by
  simpa [parentNode, positive] using Classical.choose_spec (existsParent views symm t positive)

theorem boundary_parent (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (injective : Function.Injective id)
    (t : Nodes views) (v : V) (ha : adhesion views t v) :
    depth (parentNode views symm t) < depth t ∧
      Bag (homeNode views) (adhesion views) (parentNode views symm t) v := by
  obtain ⟨a, ha, aid⟩ := ha
  obtain ⟨u, r, uid, held, link, dep, member⟩ := views.ancestryStep symm t.property ha
  have huv : u = v := injective (uid.trans aid)
  subst u
  have positive : depth t ≠ 0 := by
    change t.val.depth ≠ 0
    omega
  obtain ⟨pLink,pDepth⟩ := parent_spec views symm t positive
  have same : parentNode views symm t = (⟨r, held⟩ : Nodes views) :=
    leader_injective views injective (Option.some.inj (pLink.symm.trans link))
  refine ⟨by omega, ?_⟩
  rw [same]
  rcases member with home | ⟨b,hb,bid⟩
  · exact Or.inl (leader_injective views injective home)
  · exact Or.inr ⟨b,hb,bid.trans aid⟩

theorem bag_intersection (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (injective : Function.Injective id)
    (t : Nodes views) (v : V) (positive : depth t ≠ 0) :
    Bag (homeNode views) (adhesion views) t v ∧
      Bag (homeNode views) (adhesion views) (parentNode views symm t) v ↔
      adhesion views t v := by
  have step := boundary_parent views symm injective
  have hdepth : ∀ u w, adhesion views u w → depth (homeNode views w) < depth u :=
    fun u w hw => (adhesion_home_depth (homeNode views) (adhesion views)
      (parentNode views symm) depth step u w hw).1
  have dep := (parent_spec views symm t positive).2
  exact exact_parent_intersection (homeNode views) (adhesion views) (parentNode views symm)
    depth t v (by omega) (fun u w hw => (step u w hw).2) hdepth

theorem bags_cover_edges (views : AcceptedViews adj id torso)
    (injective : Function.Injective id) {v w : V} (e : adj v w) :
    ∃ t : Nodes views, Bag (homeNode views) (adhesion views) t v ∧
      Bag (homeNode views) (adhesion views) t w := by
  apply edge_coverage
  rcases views.edgeCoverage e with equal | right | left
  · exact Or.inl (leader_injective views injective equal.symm)
  · exact Or.inr (Or.inr right)
  · exact Or.inr (Or.inl left)

theorem root_agrees_along_walk (views : AcceptedViews adj id torso) {x y : V}
    (walk : Relation.ReflTransGen adj x y) : (views.vertex x).root = (views.vertex y).root := by
  induction walk with
  | refl => rfl
  | @tail z w _ edge ih =>
    have neighbor := (views.exactNeighbors z (views.vertex w)).mpr ⟨w, edge, rfl⟩
    exact ih.trans (((check_agrees_on_root _ _ _ _ (views.accepted z)).2 _ neighbor).symm)

def rootNode (views : AcceptedViews adj id torso) (v : V) : Nodes views :=
  ⟨(views.vertex v).root, by
    obtain ⟨h, hh, eq⟩ := views.rootHeld v
    exact ⟨v,h,hh,eq⟩⟩

theorem zero_is_root (views : AcceptedViews adj id torso) (start : V)
    (reachable : ∀ v, Relation.ReflTransGen adj start v) (t : Nodes views) :
    depth t = 0 ↔ t = rootNode views start := by
  constructor
  · intro zero
    obtain ⟨v,h,hh,eq⟩ := t.property
    have hz : h.record.depth = 0 := (congrArg Record.depth eq).trans zero
    apply Subtype.ext
    exact eq.symm.trans ((check_depthZero_is_root _ _ _ _ (views.accepted v) hh hz).trans
      (root_agrees_along_walk views (reachable v)).symm)
  · rintro rfl
    exact (check_agrees_on_root _ _ _ _ (views.accepted start)).1

theorem reaches_root (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (start : V)
    (reachable : ∀ v, Relation.ReflTransGen adj start v) (t : Nodes views) :
    Relation.ReflTransGen (fun u p => depth u ≠ 0 ∧ parentNode views symm u = p)
      t (rootNode views start) := by
  have descend : ∀ n (u : Nodes views), depth u = n →
      Relation.ReflTransGen (fun u p => depth u ≠ 0 ∧ parentNode views symm u = p)
        u (rootNode views start) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      rw [(zero_is_root views start reachable u).mp hu]
    | succ n ih =>
      intro u hu
      have positive : depth u ≠ 0 := by omega
      have dep := (parent_spec views symm u positive).2
      exact Relation.ReflTransGen.head ⟨positive, rfl⟩
        (ih (parentNode views symm u) (by omega))
  exact descend (depth t) t rfl

theorem occurrences_reach_home (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (injective : Function.Injective id)
    (v : V) (t : Nodes views) (member : Bag (homeNode views) (adhesion views) t v) :
    Relation.ReflTransGen (fun u p => depth u ≠ 0 ∧ parentNode views symm u = p ∧
      Bag (homeNode views) (adhesion views) p v) t (homeNode views v) := by
  have descend : ∀ n (u : Nodes views), depth u = n →
      Bag (homeNode views) (adhesion views) u v →
      Relation.ReflTransGen (fun u p => depth u ≠ 0 ∧ parentNode views symm u = p ∧
        Bag (homeNode views) (adhesion views) p v) u (homeNode views v) := by
    intro n
    induction n with
    | zero =>
      intro u hu hm
      rcases hm with eq | inBoundary
      · rw [eq]
      · have small := (boundary_parent views symm injective u v inBoundary).1
        omega
    | succ n ih =>
      intro u hu hm
      rcases hm with eq | inBoundary
      · rw [eq]
      · have pos : depth u ≠ 0 := by omega
        have dep := (parent_spec views symm u pos).2
        obtain ⟨_, parentMember⟩ := boundary_parent views symm injective u v inBoundary
        exact Relation.ReflTransGen.head ⟨pos, rfl, parentMember⟩
          (ih (parentNode views symm u) (by omega) parentMember)
  exact descend (depth t) t rfl member

theorem bag_runs_torso_check (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (injective : Function.Injective id)
    (v : V) (t : Nodes views) (member : Bag (homeNode views) (adhesion views) t v) :
    let boundaryRecords := (visibleRecords (views.vertex v) (views.neighbors v)).filter
      (fun r => (findBoundary r (id v)).isSome)
    torsoOK torso (id v) (views.vertex v) (views.neighbors v) boundaryRecords t.val = true := by
  apply accepted_torso_checks _ _ _ _ (views.accepted v)
  rcases member with home | ⟨a, ha, aid⟩
  · exact List.mem_cons.mpr (Or.inl (congrArg Subtype.val home.symm))
  · obtain ⟨z,h,hh,eq⟩ := t.property
    obtain ⟨w,u,k,edge,hid,hk,record⟩ := views.boundaryVisibleOfMem z h hh (eq.symm ▸ ha)
    have uv : u = v := injective (hid.trans aid)
    subst u
    apply List.mem_cons.mpr
    right
    apply List.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · apply List.mem_flatMap.mpr
      exact ⟨views.vertex w, List.mem_cons_of_mem _
        ((views.exactNeighbors v _).mpr ⟨w, symm edge, rfl⟩),
        List.mem_map.mpr ⟨k,hk,record.trans eq⟩⟩
    · simp only [findBoundary, List.find?_isSome]
      exact ⟨a,ha,by simp [aid]⟩

theorem adhesion_length (views : AcceptedViews adj id torso) (t : Nodes views) :
    t.val.adhesion.length ≤ 3 := by
  obtain ⟨v,h,hh,eq⟩ := t.property
  have sz := views.shape v h hh
  simp only [recordShape, Bool.and_eq_true_iff, decide_eq_true_eq] at sz
  exact eq ▸ sz.1.1.1.1

/-- Structural guarantees of the certificate verifier before interpreting torso labels. -/
structure Reconstructed {n : Nat} (G : SimpleGraph (Fin n)) (id : Fin n → Nat)
    (planar : PlanarVerifier) where
  views : AcceptedViews G.Adj id (checkTorso planar)
  edgeCoverage : ∀ ⦃u v⦄, G.Adj u v →
    ∃ t : Nodes views, Bag (homeNode views) (adhesion views) t u ∧
      Bag (homeNode views) (adhesion views) t v
  intersections : ∀ (t : Nodes views) (v : Fin n), depth t ≠ 0 →
    (Bag (homeNode views) (adhesion views) t v ∧
      Bag (homeNode views) (adhesion views) (parentNode views G.symm t) v ↔ adhesion views t v)
  width : ∀ (t : Nodes views), t.val.adhesion.length ≤ 3
  runsTorso : ∀ (v : Fin n) (t : Nodes views),
    Bag (homeNode views) (adhesion views) t v →
    let boundary := (visibleRecords (views.vertex v) (views.neighbors v)).filter
      (fun r => (findBoundary r (id v)).isSome)
    torsoOK (checkTorso planar) (id v) (views.vertex v) (views.neighbors v) boundary t.val = true

noncomputable def reconstruct {n : Nat} (G : SimpleGraph (Fin n))
    (dec : DecidableRel G.Adj) (id : Fin n → Nat) (bits : Fin n → Bits)
    (planar : PlanarVerifier) (injective : Function.Injective id)
    (accepted : AcceptAll (verifier planar) G dec id bits) : Reconstructed G id planar := by
  let views := acceptedViewsOfBits G dec id bits planar accepted
  exact ⟨views, @fun _ _ edge => bags_cover_edges views injective edge,
    bag_intersection views G.symm injective, adhesion_length views,
    bag_runs_torso_check views G.symm injective⟩

#print axioms reconstruct
#print axioms bag_runs_torso_check
#print axioms reaches_root
#print axioms occurrences_reach_home
#print axioms bag_intersection
#print axioms bags_cover_edges
end K5Audit.Local
