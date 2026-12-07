import RootedTreeCore
import RawCones

namespace K5Audit.Local.RootedTreeBags

variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : RootedTreeBags (T := T) G)

noncomputable def raw : RawBags (T := T) G where
  parent := D.parent
  depth := D.depth
  home := D.home
  adhesion := D.adhesion
  depthStep := D.depthStep
  rootEmpty := fun t zero => by simp [adhesion,zero]
  width := by
    intro t
    by_cases dep : D.depth t = 0
    · simp [adhesion,dep]
    · rw [D.adhesion_eq dep]
      exact D.width t dep
  parentBag := by
    intro t v mem
    have dep : D.depth t ≠ 0 := fun hz => by simp [adhesion,hz] at mem
    rw [D.adhesion_eq dep] at mem
    exact (D.bag_eq _ _).mp (Finset.mem_inter.mp mem).2
  cover := @D.home_edge

theorem raw_bag_eq (t : T) (v : Fin n) : D.raw.bag t v ↔ v ∈ D.bag t :=
  (D.bag_eq t v).symm

theorem raw_torso_eq (t : T) : D.raw.torso t = D.completedTorso t := by
  ext u v
  constructor
  · rintro ⟨ne,bu,bv,source⟩
    exact ⟨ne,(D.raw_bag_eq t u).mp bu,(D.raw_bag_eq t v).mp bv,source⟩
  · rintro ⟨ne,bu,bv,source⟩
    exact ⟨ne,(D.raw_bag_eq t u).mpr bu,(D.raw_bag_eq t v).mpr bv,source⟩

theorem split_torso_le (kind : T → Kind) (s : D.raw.Node) :
    (D.raw.split kind).torso s ≤ D.completedTorso s.1 := by
  rw [← D.raw_torso_eq]
  exact D.raw.split_torso_le kind s

#print axioms raw
#print axioms split_torso_le
end K5Audit.Local.RootedTreeBags
