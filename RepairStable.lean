import SplitChordRepair
import SplitStable

namespace K5Audit.Local.WagnerRepair

variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} {D : ForestBags (T := T) G}
    {pivot : T} (C : ChordTorso D.toRooted pivot)

private theorem center_margin : ∃ v, C.refined.home v = Sum.inl pivot := by
  classical
  have card : ∀ i : Fin 3, 3 < (piece i).card := by decide
  have wide : 3 < (C.refined.bag (.inl pivot)).card := by
    rw [C.refined_bag (x := .inl pivot) rfl]
    simpa [ChordTorso.liftedPiece,ChordTorso.newIndex] using card C.centerIndex
  have narrow : (C.refined.adhesion (.inl pivot)).card ≤ 3 :=
    C.refined.raw.width _
  by_contra! none
  have sub : C.refined.bag (.inl pivot) ⊆ C.refined.adhesion (.inl pivot) :=
    fun v h => ((C.refined.bag_eq _ _).mp h).resolve_left (none v)
  have := Finset.card_le_card sub
  omega

private theorem old_margin (t : T) : ∃ v, C.refined.home v = Sum.inl t := by
  classical
  by_cases hp : t = pivot
  · subst t
    exact center_margin C
  · obtain ⟨v,hv⟩ := D.leaders t
    have mem : v ∈ C.refined.bag (.inl t) := by
      change v ∈ C.replacement.bag (.inl t)
      simp [BagReplacement.bag,hp,ChordTorso.replacement]
      exact (D.toRaw.mem_bagFinset t v).mpr (Or.inl hv)
    have out : v ∉ C.refined.adhesion (.inl t) := by
      rw [C.replacement.rooted_adhesion_old,D.toRaw.toRooted_adhesion]
      intro bad
      have before := D.toRaw.adhesion_early t v bad
      change D.depth (D.home v) < D.depth t at before
      rw [hv] at before
      omega
    exact ⟨v,((C.refined.bag_eq _ _).mp mem).resolve_right out⟩

/-- All old nodes, including the center of the repair, retain a
nonempty margin, connected cone and full contact with their boundary. -/
theorem old_stable
    (conn : ∀ t, (G.induce (D.cone t)).Connected)
    (contact : ∀ t a, a ∈ D.adhesion t → ∃ v ∈ D.cone t, G.Adj v a)
    (t : T) : C.refined.raw.Stable (.inl t) :=
  ⟨old_margin C t,by
    change (G.induce (C.refined.raw.cone (.inl t))).Connected
    rw [repair_preserves_cone D pivot C]
    exact conn t,
    repair_preserves_contact D pivot C contact t⟩

/-- An old torso outside the repair is unchanged even after splitting
the new cones and deleting components with an empty margin. -/
theorem unaffected_after_split (kind : T ⊕ C.Leaf → Kind)
    (conn : ∀ t, (G.induce (D.cone t)).Connected)
    (contact : ∀ t a, a ∈ D.adhesion t → ∃ v ∈ D.cone t, G.Adj v a)
    (t : T) (hp : t ≠ pivot) :
    (C.refined.raw.split kind).torso (C.refined.raw.whole (old_stable C conn contact t)) =
      D.torso t := by
  rw [C.refined.raw.whole_torso kind (old_stable C conn contact t)]
  · rw [C.refined.raw_torso_eq, C.unaffected_torso_eq hp, D.toRooted_torso]
  · intro c _ par
    cases c with
    | inl u => exact old_stable C conn contact u
    | inr l => exact (hp (Sum.inl.inj par).symm).elim

#print axioms old_stable
#print axioms unaffected_after_split
end K5Audit.Local.WagnerRepair
