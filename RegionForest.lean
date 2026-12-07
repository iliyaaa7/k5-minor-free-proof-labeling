import ForestCones
import ConeProjection

namespace K5Audit.Local
open SimpleGraph

/-- A laminar family of connected regions labelled by the vertices whose
smallest region they are. Boundaries consist of actual exterior neighbors. -/
structure RegionFamily {n : Nat} {T : Type} (G : SimpleGraph (Fin n)) where
  region : T → Finset (Fin n)
  home : Fin n → T
  unique : Function.Injective region
  leaders : ∀ t, ∃ v, home v = t
  atHome : ∀ v, v ∈ region (home v)
  homeSmall : ∀ t v, v ∈ region t → region (home v) ⊆ region t
  nested : ∀ {s t} {v}, v ∈ region s → v ∈ region t → region s ⊆ region t ∨ region t ⊆ region s
  edgeNested : ∀ ⦃u v⦄, G.Adj u v → region (home u) ⊆ region (home v) ∨
    region (home v) ⊆ region (home u)
  connected : ∀ t, (G.induce (region t : Set (Fin n))).Connected
  boundaryBound : by
    classical
    exact ∀ t, (Finset.univ.filter (fun v =>
      v ∉ region t ∧ ∃ u ∈ region t, G.Adj u v)).card ≤ 3

namespace RegionFamily
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (R : RegionFamily (T := T) G)

def Above (s t : T) : Prop := R.region t ⊆ R.region s

def StrictAbove (s t : T) : Prop := R.region t ⊂ R.region s

noncomputable def boundary (t : T) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun v => v ∉ R.region t ∧ ∃ u ∈ R.region t, G.Adj u v)

theorem mem_boundary (t : T) (v : Fin n) :
    v ∈ R.boundary t ↔ v ∉ R.region t ∧ ∃ u ∈ R.region t, G.Adj u v := by
  classical
  simp [boundary]

theorem boundary_size (t : T) : (R.boundary t).card ≤ 3 := by
  classical
  exact R.boundaryBound t

private theorem region_nonempty (t : T) : (R.region t).Nonempty := by
  obtain ⟨v,rfl⟩ := R.leaders t
  exact ⟨v,R.atHome v⟩

theorem boundary_home {t : T} {v : Fin n} (b : v ∈ R.boundary t) :
    R.StrictAbove (R.home v) t := by
  obtain ⟨outside,u,inU,edge⟩ := (R.mem_boundary t v).mp b
  have inT : R.region (R.home u) ⊆ R.region t := R.homeSmall _ _ inU
  have incl : R.region (R.home u) ⊆ R.region (R.home v) :=
    (R.edgeNested edge).resolve_right (fun h => outside (inT (h (R.atHome v))))
  have around : R.region t ⊆ R.region (R.home v) :=
    (R.nested inU (incl (R.atHome u))).resolve_right (fun h => outside (h (R.atHome v)))
  exact (Finset.ssubset_iff_of_subset around).mpr ⟨v,R.atHome v,outside⟩

private theorem has_cut_edge {V : Type} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (S : Set V) (hi : u ∈ S) (ho : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, H.Adj a b := by
  classical
  induction p with
  | nil => exact (ho hi).elim
  | @cons a b _ e _ ih =>
    by_cases h : b ∈ S
    · exact ih h ho
    · exact ⟨a,hi,b,h,e⟩

theorem strict_boundary {t s : T} (h : R.StrictAbove s t) : (R.boundary t).Nonempty := by
  have sub : R.region t ⊆ R.region s := h.1
  obtain ⟨u,um⟩ := R.region_nonempty t
  obtain ⟨v,vm,vout⟩ := (Finset.ssubset_iff_of_subset sub).mp h
  obtain ⟨p⟩ := (R.connected s) ⟨u,sub um⟩ ⟨v,vm⟩
  obtain ⟨a,am,b,bout,e⟩ := has_cut_edge p {w | w.val ∈ R.region t} um vout
  exact ⟨b.val,(R.mem_boundary t _).mpr ⟨bout,a.val,am,e⟩⟩

private theorem parent_exists {t : T} (h : ∃ s, R.StrictAbove s t) :
    ∃ s, R.StrictAbove s t ∧ ∀ u, R.StrictAbove u t → R.Above u s := by
  classical
  have existsCard : ∃ k, ∃ s, R.StrictAbove s t ∧ (R.region s).card = k :=
    by obtain ⟨s,hs⟩ := h; exact ⟨_,s,hs,rfl⟩
  obtain ⟨s,hs,card⟩ := Nat.find_spec existsCard
  refine ⟨s,hs,?_⟩
  intro u hu
  obtain ⟨v,vm⟩ := R.region_nonempty t
  rcases R.nested (hs.1 vm) (hu.1 vm) with m | m
  · exact m
  · have enough := Nat.find_min' existsCard ⟨u,hu,rfl⟩
    rw [← card] at enough
    exact (Finset.eq_of_subset_of_card_le m enough).symm.le

noncomputable def parent (t : T) : T := by
  classical
  exact if h : ∃ s, R.StrictAbove s t then Classical.choose (R.parent_exists h) else t

theorem parent_spec {t : T} (h : ∃ s, R.StrictAbove s t) :
    R.StrictAbove (R.parent t) t ∧ ∀ u, R.StrictAbove u t → R.Above u (R.parent t) := by
  classical
  simpa only [parent,dif_pos h] using Classical.choose_spec (R.parent_exists h)

private theorem parent_measure {t : T} (h : ∃ s, R.StrictAbove s t) :
    n - (R.region (R.parent t)).card < n - (R.region t).card := by
  have top : (R.region (R.parent t)).card ≤ n := by simpa using Finset.card_le_univ (R.region (R.parent t))
  have grows := Finset.card_lt_card (R.parent_spec h).1
  omega

noncomputable def depth (t : T) : Nat := by
  classical
  exact if h : ∃ s, R.StrictAbove s t then depth (R.parent t) + 1 else 0
termination_by n - (R.region t).card
decreasing_by apply R.parent_measure; assumption

theorem depth_zero (t : T) : R.depth t = 0 ↔ ¬ ∃ s, R.StrictAbove s t := by
  rw [depth]
  split <;> simp_all

theorem positive_iff (t : T) : R.depth t ≠ 0 ↔ ∃ s, R.StrictAbove s t := by
  classical
  simpa only [ne_eq,R.depth_zero,not_not]

theorem depth_step (t : T) (h : R.depth t ≠ 0) : R.depth (R.parent t) + 1 = R.depth t := by
  conv_rhs => rw [depth]
  rw [dif_pos ((R.positive_iff t).mp h)]

noncomputable def top (t : T) : T := by
  classical
  exact if h : ∃ s, R.StrictAbove s t then top (R.parent t) else t
termination_by n - (R.region t).card
decreasing_by apply R.parent_measure; assumption

theorem top_spec (t : T) : R.Above (R.top t) t ∧ ¬ ∃ s, R.StrictAbove s (R.top t) := by
  rw [top]
  split
  · next h =>
    have prev := top_spec (R.parent t)
    exact ⟨(R.parent_spec h).1.1.trans prev.1,prev.2⟩
  · exact ⟨Finset.Subset.refl _,by assumption⟩
termination_by n - (R.region t).card
decreasing_by apply R.parent_measure; assumption

theorem top_mono {u v : T} (h : R.Above v u) : R.top u = R.top v := by
  obtain ⟨a,am⟩ := R.region_nonempty u
  have bothU := (R.top_spec u).1 am
  have bothV := (R.top_spec v).1 (h am)
  have normal (x y : T)
      (sub : R.region (R.top x) ⊆ R.region (R.top y)) : R.top x = R.top y := by
    by_contra ne
    have proper : R.StrictAbove (R.top y) (R.top x) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => ne (R.unique eq)⟩
    exact (R.top_spec x).2 ⟨_,proper⟩
  exact (R.nested bothU bothV).elim (normal u v) (fun h => (normal v u h).symm)

theorem top_at_zero {t : T} (h : R.depth t = 0) : R.top t = t := by
  rw [top,dif_neg ((R.depth_zero t).mp h)]

private theorem boundary_parent (t : T) (v : Fin n) (h : v ∈ R.boundary t) :
    R.home v = R.parent t ∨ v ∈ R.boundary (R.parent t) := by
  have up := R.boundary_home h
  have available : ∃ s, R.StrictAbove s t := ⟨_,up⟩
  obtain ⟨parent,small⟩ := R.parent_spec available
  by_cases mem : v ∈ R.region (R.parent t)
  · exact Or.inl (R.unique (Finset.Subset.antisymm (R.homeSmall _ _ mem) (small _ up)))
  · obtain ⟨_,u,um,edge⟩ := (R.mem_boundary t v).mp h
    exact Or.inr ((R.mem_boundary _ _).mpr ⟨mem,u,parent.1 um,edge⟩)

private theorem coverage {u v : Fin n} (e : G.Adj u v) :
    R.home u = R.home v ∨ v ∈ R.boundary (R.home u) ∨ u ∈ R.boundary (R.home v) := by
  classical
  by_cases eq : R.home u = R.home v
  · exact Or.inl eq
  · have one {a b : Fin n} (ne : R.home a ≠ R.home b)
        (h : R.region (R.home a) ⊆ R.region (R.home b)) (e : G.Adj a b) :
        b ∈ R.boundary (R.home a) := by
      refine (R.mem_boundary _ _).mpr ⟨?_,a,R.atHome a,e⟩
      intro m
      exact ne (R.unique (Finset.Subset.antisymm h (R.homeSmall _ _ m)))
    exact (R.edgeNested e).elim (fun h => Or.inr (Or.inl (one eq h e)))
      (fun h => Or.inr (Or.inr (one (Ne.symm eq) h (G.symm e))))

private theorem top_walk (t : T) (u v : Fin n) (hu : R.top (R.home u) = t)
    (hv : R.top (R.home v) = t) :
    ∃ p : G.Walk u v, ∀ w ∈ p.support, R.top (R.home w) = t := by
  have um : u ∈ R.region t := hu ▸ (R.top_spec (R.home u)).1 (R.atHome u)
  have vm : v ∈ R.region t := hv ▸ (R.top_spec (R.home v)).1 (R.atHome v)
  obtain ⟨p⟩ := (R.connected t) ⟨u,um⟩ ⟨v,vm⟩
  let f : (G.induce (R.region t : Set (Fin n))) →g G := ⟨Subtype.val,fun e => e⟩
  refine ⟨p.map f,?_⟩
  intro w wm
  rw [Walk.support_map] at wm
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp wm
  have zero : R.depth t = 0 := (R.depth_zero t).mpr (hu ▸ (R.top_spec (R.home u)).2)
  exact (R.top_mono (R.homeSmall t z.val z.property)).trans (R.top_at_zero zero)

noncomputable def forest (kind : T → Kind) : ForestBags (T := T) G where
  parent := R.parent
  depth := R.depth
  kind := kind
  home := R.home
  root := fun v => R.top (R.home v)
  adhesion := R.boundary
  depth_step := R.depth_step
  leaders := R.leaders
  root_depth := fun v => (R.depth_zero _).mpr (R.top_spec (R.home v)).2
  root_agree := fun {_ _} e => (R.edgeNested e).elim R.top_mono (fun h => (R.top_mono h).symm)
  home_root := fun _ v home zero => home ▸ R.top_at_zero (t := R.home v) (home.symm ▸ zero)
  root_walk := R.top_walk
  adhesion_empty := by
    intro t
    rw [R.depth_zero]
    constructor
    · rintro empty ⟨u,above⟩
      obtain ⟨v,mem⟩ := R.strict_boundary above
      simp [empty] at mem
    · intro maximal
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      exact fun v mem => maximal ⟨R.home v,R.boundary_home mem⟩
  adhesion_size := R.boundary_size
  parent_bag := R.boundary_parent
  coverage := @R.coverage

variable (kind : T → Kind)

theorem descends_iff {t s : T} : (R.forest kind).Descends t s ↔ R.Above t s := by
  constructor
  · intro path
    induction path with
    | self => exact Finset.Subset.refl _
    | @down c _ h ih =>
      exact (R.parent_spec ((R.positive_iff c).mp h)).1.1.trans ih
  · intro sub
    have aux (k : Nat) : ∀ u : T, n - (R.region u).card ≤ k → R.Above t u →
        (R.forest kind).Descends t u := by
      induction k with
      | zero =>
        intro u bound sub
        have h : R.region u = R.region t := by
          have top : (R.region t).card ≤ n := by simpa using Finset.card_le_univ (R.region t)
          exact Finset.eq_of_subset_of_card_le sub (by omega)
        obtain rfl : u = t := R.unique h
        exact .self _
      | succ k ih =>
        intro u bound sub
        by_cases eq : u = t
        · subst u
          exact .self _
        · have strict : R.StrictAbove t u :=
            Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq' => eq (R.unique eq')⟩
          have parent := R.parent_spec (t := u) ⟨t,strict⟩
          have decrease := R.parent_measure (t := u) ⟨t,strict⟩
          have prev := ih (R.parent u) (by omega) (parent.2 t strict)
          exact .down prev ((R.positive_iff u).mpr ⟨t,strict⟩)
    exact aux _ s le_rfl sub

theorem cone_eq (t : T) : (R.forest kind).cone t = (R.region t : Set (Fin n)) := by
  ext v
  change (R.forest kind).Descends t (R.home v) ↔ v ∈ R.region t
  rw [R.descends_iff kind]
  exact ⟨fun incl => incl (R.atHome v),R.homeSmall t v⟩

theorem sane_connected (t : T) : (G.induce ((R.forest kind).cone t)).Connected := by
  rw [R.cone_eq kind]
  exact R.connected t

theorem sane_contact (t : T) (a : Fin n) (h : a ∈ (R.forest kind).adhesion t) :
    ∃ v ∈ (R.forest kind).cone t, G.Adj v a := by
  rw [R.cone_eq kind]
  exact ((R.mem_boundary t a).mp h).2

#print axioms cone_eq
#print axioms sane_connected
#print axioms sane_contact
end RegionFamily
end K5Audit.Local
