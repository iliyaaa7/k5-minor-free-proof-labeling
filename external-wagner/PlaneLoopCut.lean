import LeanPool.K5MinorFreeChoosability.Wagner.HypermapKit

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

variable {D : Type} [Finite D] [DecidableEq D]

theorem switch_pair_face (σ α : Perm D) {x y : D}
    (pair : α x = y) (back : α y = x) :
    (σ * swap x y) * (α * swap x y) = σ * α := by
  ext z
  simp only [Perm.mul_apply]
  by_cases hx : z = x
  · subst z
    rw [swap_apply_left,back,swap_apply_left,pair]
  by_cases hy : z = y
  · subst z
    rw [swap_apply_right,pair,swap_apply_right,back]
  have nx : α z ≠ x := fun h => hy (α.injective (h.trans back.symm))
  have ny : α z ≠ y := fun h => hx (α.injective (h.trans pair.symm))
  rw [swap_apply_of_ne_of_ne hx hy,swap_apply_of_ne_of_ne nx ny]

/-- Cutting a loop of an Euler-zero map disconnects its two sides.
The face permutation stays unchanged when the dart pair is detached. -/
theorem cut_plane_loop (σ α : Perm D) {x y : D}
    (neq : x ≠ y) (pair : α x = y) (back : α y = x)
    (loop : SameCycle σ x y) (flat : eulerDefect σ α = 0) :
    ¬ compSetoid (σ * swap x y) (α * swap x y) x y := by
  let σ' := σ * swap x y
  let α' := α * swap x y
  intro joined
  let r := compSetoid σ' α'
  have oldR : ∀ a b, compSetoid σ α a b → r a b := by
    refine fun _ _ => compSetoid_le r ?_ ?_
    · have h := rel_apply_of_mulSwap r σ x y (compSetoid_left σ' α') joined
      simpa only [σ',mulSwap_mulSwap] using h
    · have h := rel_apply_of_mulSwap r α x y (compSetoid_right σ' α') joined
      simpa only [α',mulSwap_mulSwap] using h
  have components : numComponents σ' α' ≤ numComponents σ α :=
    numClasses_le_of_le oldR
  have rotations : cycleCount σ' = cycleCount σ + 1 :=
    cycleCount_mul_swap_of_sameCycle neq loop
  have pairs : cycleCount α' = cycleCount α + 1 :=
    cycleCount_mul_swap_of_sameCycle neq (⟨1,by simpa using pair⟩ : SameCycle α x y)
  have faces := switch_pair_face σ α pair back
  have nonneg := eulerDefect_nonneg σ' α'
  unfold eulerDefect at flat nonneg
  rw [show σ' * α' = σ * α from faces,rotations,pairs] at nonneg
  omega

theorem sameCycle_of_merge {σ : Perm D} {x y : D}
    (apart : ¬ SameCycle σ x y) {a b : D} (h : SameCycle σ a b) :
    SameCycle (σ * swap x y) a b := by
  have join := sameCycle_mulSwap_of_not apart
  have same : SameCycle (σ * swap x y * swap x y) a b := by rwa [mulSwap_mulSwap]
  exact sameCycle_of_sameCycle_mulSwap join same

#print axioms cut_plane_loop
end K5Audit.Local.ExternalWagner
