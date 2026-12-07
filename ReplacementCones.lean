import BagReplacement
import RootedBags

namespace K5Audit.Local.BagReplacement

variable {n : Nat} {T L : Type} {G : SimpleGraph (Fin n)}
    {D : RootedTreeBags (T := T) G} {pivot : T}
    (R : BagReplacement (L := L) D pivot)

theorem project_below {a b : T ⊕ L} (below : R.rooted.raw.Below a b) :
    D.raw.Below (origin (pivot := pivot) a) (origin (pivot := pivot) b) := by
  induction below with
  | refl => exact .refl _
  | @down c _ dep ih =>
    cases c with
    | inl c =>
      have eq := R.parent_origin c
      have prev : D.raw.Below _ (D.parent c) := eq ▸ ih
      exact .down prev ((R.old_depth_positive c).mp dep)
    | inr l => exact ih

theorem lift_below {a b : T} (below : D.raw.Below a b) :
    R.rooted.raw.Below (.inl a) (.inl b) := by
  induction below with
  | refl => exact .refl _
  | @down c _ dep ih =>
    have pos : R.rooted.raw.depth (.inl c) ≠ 0 := (R.old_depth_positive c).mpr dep
    apply RawBags.Below.down _ pos
    cases h : R.rooted.raw.parent (.inl c) with
    | inl u =>
      have orig := R.parent_origin c
      change origin (pivot := pivot) (R.rooted.raw.parent (.inl c)) = D.parent c at orig
      rw [h] at orig
      change u = D.parent c at orig
      rw [orig]
      exact ih
    | inr j =>
      have eq : D.parent c = pivot := by
        have orig := R.parent_origin c
        change origin (pivot := pivot) (R.rooted.raw.parent (.inl c)) = D.parent c at orig
        rw [h] at orig
        exact orig.symm
      have p : R.rooted.raw.depth (.inr j) ≠ 0 := R.leaf_depth_positive j
      exact RawBags.Below.down (eq ▸ ih) p

theorem lift_below_to {a : T} {b : T ⊕ L}
    (below : D.raw.Below a (origin (pivot := pivot) b)) :
    R.rooted.raw.Below (.inl a) b := by
  cases b with
  | inl b => exact R.lift_below below
  | inr l => exact RawBags.Below.down (R.lift_below below) (R.leaf_depth_positive l)

/-- The center retains the whole cone of the pivot. Each other old node
also retains its original cone, regardless of which leaf receives an old
child. -/
theorem old_cone_eq (c : T) : R.rooted.raw.cone (.inl c) = D.raw.cone c := by
  ext v
  rw [R.rooted.raw.cone_iff_occurs, D.raw.cone_iff_occurs]
  change (v ∉ R.rooted.adhesion (.inl c) ∧ _) ↔ (v ∉ D.adhesion c ∧ _)
  rw [R.rooted_adhesion_old c]
  constructor
  · rintro ⟨out,b,below,mem⟩
    exact ⟨out,origin (pivot := pivot) b,R.project_below below,
      (D.raw_bag_eq _ _).mpr (R.bag_sub b ((R.rooted.raw_bag_eq _ _).mp mem))⟩
  · rintro ⟨out,b,below,mem⟩
    obtain ⟨x,orig,hx⟩ := R.old_bag_occurs ((D.raw_bag_eq _ _).mp mem)
    exact ⟨out,x,R.lift_below_to (orig.symm ▸ below),(R.rooted.raw_bag_eq _ _).mpr hx⟩

#print axioms old_cone_eq
end K5Audit.Local.BagReplacement
