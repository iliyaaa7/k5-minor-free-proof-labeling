import RootedBags
import ForestCones

namespace K5Audit.Local

namespace RawBags
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (R : RawBags (T := T) G)

noncomputable def bagFinset (t : T) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (R.bag t)

theorem mem_bagFinset (t : T) (v : Fin n) : v ∈ R.bagFinset t ↔ R.bag t v := by
  classical
  simp [bagFinset]

private theorem adhesion_inter (t : T) (positive : R.depth t ≠ 0) :
    R.bagFinset t ∩ R.bagFinset (R.parent t) = R.adhesion t := by
  classical
  ext v
  simp only [Finset.mem_inter,R.mem_bagFinset]
  constructor
  · rintro ⟨home | here,atParent⟩
    · have lower := R.depthStep t positive
      rcases atParent with par | mem
      · have equal : R.parent t = t := par.symm.trans home
        rw [equal] at lower
        omega
      · have earlier := R.adhesion_early _ _ mem
        rw [home] at earlier
        omega
    · exact here
  · intro h
    exact ⟨Or.inr h,R.parentBag _ _ h⟩

private theorem occurrence_path (t : T) (v : Fin n) (hv : R.bag t v) :
    DownIn R.parent R.depth (fun x => v ∈ R.bagFinset x) (R.home v) t := by
  rcases hv with home | haveAdhesion
  · subst t
    exact .refl ((R.mem_bagFinset _ _).mpr (Or.inl rfl))
  · have pos : R.depth t ≠ 0 := by
      intro zero
      simp [R.rootEmpty t zero] at haveAdhesion
    exact .down (occurrence_path (R.parent t) v (R.parentBag t v haveAdhesion)) pos
      ((R.mem_bagFinset _ _).mpr (Or.inr haveAdhesion))
termination_by R.depth t
decreasing_by have := R.depthStep t pos; omega

/-- The rooted bag representation is recovered from the home and
adhesion representation, preserving every bag and completed torso. -/
noncomputable def toRooted : RootedTreeBags (T := T) G where
  parent := R.parent
  depth := R.depth
  bag := R.bagFinset
  depthStep := R.depthStep
  all_vertices := fun v => ⟨R.home v,(R.mem_bagFinset _ _).mpr (Or.inl rfl)⟩
  all_edges := by
    intro u v edge
    rcases R.cover edge with eq | mem | mem
    · exact ⟨R.home u,(R.mem_bagFinset _ _).mpr (Or.inl rfl),(R.mem_bagFinset _ _).mpr (Or.inl eq.symm)⟩
    · exact ⟨R.home u,(R.mem_bagFinset _ _).mpr (Or.inl rfl),(R.mem_bagFinset _ _).mpr (Or.inr mem)⟩
    · exact ⟨R.home v,(R.mem_bagFinset _ _).mpr (Or.inr mem),(R.mem_bagFinset _ _).mpr (Or.inl rfl)⟩
  running := fun v t u ht hu => ⟨R.home v,R.occurrence_path t v ((R.mem_bagFinset _ _).mp ht),
    R.occurrence_path u v ((R.mem_bagFinset _ _).mp hu)⟩
  width := fun t pos => by rw [R.adhesion_inter t pos]; exact R.width t

theorem toRooted_adhesion (t : T) : R.toRooted.adhesion t = R.adhesion t := by
  by_cases pos : R.depth t ≠ 0
  · rw [R.toRooted.adhesion_eq (t := t) pos]
    exact R.adhesion_inter t pos
  · have zero : R.toRooted.depth t = 0 := Classical.not_not.mp pos
    rw [RootedTreeBags.adhesion,if_pos zero,R.rootEmpty t zero]

private theorem same_below (t u : T) : R.toRooted.raw.Below t u ↔ R.Below t u := by
  constructor
  · intro path
    induction path with
    | refl => exact .refl _
    | down _ dep prev => exact .down prev dep
  · intro path
    induction path with
    | refl => exact .refl _
    | down _ dep prev => exact .down prev dep

theorem toRooted_cone (t : T) : R.toRooted.raw.cone t = R.cone t := by
  ext v
  rw [R.toRooted.raw.cone_iff_occurs,R.cone_iff_occurs]
  change (v ∉ R.toRooted.adhesion t ∧ _) ↔ (v ∉ R.adhesion t ∧ _)
  rw [R.toRooted_adhesion]
  have mem (u : T) : R.toRooted.raw.bag u v ↔ R.bag u v :=
    (R.toRooted.raw_bag_eq u v).trans (R.mem_bagFinset u v)
  simp only [mem,R.same_below]

theorem toRooted_torso (t : T) : R.toRooted.completedTorso t = R.torso t := by
  ext u v
  have bag (c : T) (a : Fin n) : a ∈ R.toRooted.bag c ↔ R.bag c a := R.mem_bagFinset c a
  have depth (c : T) : R.toRooted.depth c = R.depth c := rfl
  have parent (c : T) : R.toRooted.parent c = R.parent c := rfl
  simp only [RootedTreeBags.completedTorso,RawBags.torso,
    bag,depth,parent,R.toRooted_adhesion]

end RawBags

namespace ForestBags
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : ForestBags (T := T) G)

def toRaw : RawBags (T := T) G where
  parent := D.parent
  depth := D.depth
  home := D.home
  adhesion := D.adhesion
  depthStep := D.depth_step
  rootEmpty := fun t zero => (D.adhesion_empty t).mpr zero
  width := D.adhesion_size
  parentBag := D.parent_bag
  cover := @D.coverage

noncomputable abbrev toRooted := D.toRaw.toRooted

theorem toRooted_torso (t : T) : D.toRooted.completedTorso t = D.torso t :=
  D.toRaw.toRooted_torso t

private theorem below_descends (t u : T) : D.toRaw.Below t u ↔ D.Descends t u := by
  constructor
  · intro path
    induction path with
    | refl => exact .self _
    | down _ dep prev => exact .down prev dep
  · intro path
    induction path with
    | self => exact .refl _
    | down _ dep prev => exact .down prev dep

theorem toRooted_cone (t : T) : D.toRooted.raw.cone t = D.cone t := by
  rw [D.toRaw.toRooted_cone]
  ext v
  exact D.below_descends _ _

#print axioms toRooted_torso
#print axioms toRooted_cone
end ForestBags
end K5Audit.Local
