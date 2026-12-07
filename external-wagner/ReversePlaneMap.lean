import LeanPool.K5MinorFreeChoosability.Wagner.Facial

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm SimpleGraph LeanPool.K5MinorFreeChoosability

/-- Reading every vertex rotation backwards gives a plane map. -/
noncomputable def reversePlaneMap {V : Type} [Finite V] {G : SimpleGraph V}
    (M : PlaneMap G) : PlaneMap G := by
  let α := dartSymm G
  let σ := M.rot

  have cycle_inv (π : Perm G.Dart) : cycleCount π⁻¹ = cycleCount π :=
    numClasses_congr (fun _ _ => sameCycle_inv)
  have old_left : ∀ z, compSetoid σ⁻¹ α z (σ z) := by
    intro z
    have h := compSetoid_left σ⁻¹ α (σ z)
    rw [show σ⁻¹ (σ z) = z from σ.symm_apply_apply z] at h
    exact (compSetoid σ⁻¹ α).symm h
  have new_left : ∀ z, compSetoid σ α z (σ⁻¹ z) := by
    intro z
    have h := compSetoid_left σ α (σ⁻¹ z)
    rw [show σ (σ⁻¹ z) = z from σ.apply_symm_apply z] at h
    exact (compSetoid σ α).symm h
  have comps : numComponents σ⁻¹ α = numComponents σ α :=
    numClasses_congr (fun _ _ => ⟨compSetoid_le _ new_left (compSetoid_right σ α),
      compSetoid_le _ old_left (compSetoid_right σ⁻¹ α)⟩)
  have face : σ⁻¹ * α = α.permCongr (σ * α)⁻¹ := by
    apply Equiv.ext
    intro d
    rw [Equiv.permCongr_apply,mul_inv_rev]
    simp only [Perm.mul_apply]
    change σ⁻¹ (α d) = α (α⁻¹ (σ⁻¹ (α.symm d)))
    rw [show α (α⁻¹ (σ⁻¹ (α.symm d))) = σ⁻¹ (α.symm d) from α.apply_symm_apply _]
    rfl
  refine ⟨σ⁻¹,⟨M.fst_rot_inv,fun d e h => sameCycle_inv.mpr (M.isRotationSystem.sameCycle d e h)⟩,?_⟩
  change eulerDefect σ⁻¹ α = 0
  have flat : eulerDefect σ α = 0 := M.eulerDefect_eq_zero
  unfold eulerDefect at flat ⊢
  rw [comps,cycle_inv,face,cycleCount_permCongr,cycle_inv]
  exact flat

/-- Reversing the rotation reverses all facial dart cycles. -/
theorem reverse_face {V : Type} [Finite V] {G : SimpleGraph V}
    (M : PlaneMap G) {d e : G.Dart} (h : M.facePerm d = e) :
    (reversePlaneMap M).facePerm e.symm = d.symm := by
  change M.rot d.symm = e at h
  change M.rot⁻¹ e.symm.symm = d.symm
  rw [SimpleGraph.Dart.symm_symm,← h]
  exact M.rot.symm_apply_apply _

#print axioms reversePlaneMap
end K5Audit.Local.ExternalWagner
