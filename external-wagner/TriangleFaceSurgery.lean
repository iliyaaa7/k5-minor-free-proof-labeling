import LeanPool.K5MinorFreeChoosability.Wagner.HypermapKit

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

variable {D : Type} [Finite D] [DecidableEq D]

/-- Splicing the three matching corners of two oppositely oriented triangular
faces preserves genus zero. The first splice joins components. The next two
each use two darts within a single current face. -/
theorem splice_triangle_faces (σ α : Perm D) (a b : Fin 3 ↪ D)
    (disjoint : ∀ i j, a i ≠ b j)
    (differentComponents : ¬ compSetoid σ α (α (a 0)) (α (b 0)))
    (faceA : ∀ i : Fin 3, (σ * α) (a i) = a (i + 1))
    (faceB : ∀ i : Fin 3, (σ * α) (b i) = b (i - 1))
    (flat : eulerDefect σ α = 0) :
    eulerDefect
      (σ * swap (α (a 0)) (α (b 0)) *
        swap (α (a 1)) (α (b 1)) *
        swap (α (a 2)) (α (b 2))) α = 0 := by
  let σ₀ := σ
  let σ₁ := σ₀ * swap (α (a 0)) (α (b 0))
  let σ₂ := σ₁ * swap (α (a 1)) (α (b 1))
  let σ₃ := σ₂ * swap (α (a 2)) (α (b 2))
  let φ₀ := σ₀ * α
  let φ₁ := σ₁ * α
  let φ₂ := σ₂ * α
  have inv_swap (π : Perm D) (x y : D) :
      π * swap (α x) (α y) * α = (π * α) * swap x y := by
    rw [mulSwap_mul_eq]
    simp
  have φ₁eq : φ₁ = φ₀ * swap (a 0) (b 0) := inv_swap σ₀ _ _
  have φ₂eq : φ₂ = φ₁ * swap (a 1) (b 1) := inv_swap σ₁ _ _
  have aNe (i j : Fin 3) (neq : i ≠ j) : a i ≠ a j := fun h => neq (a.injective h)
  have bNe (i j : Fin 3) (neq : i ≠ j) : b i ≠ b j := fun h => neq (b.injective h)
  have cycle_step (π : Perm D) {x y : D} (h : π x = y) : SameCycle π x y :=
    ⟨1,by simpa using h⟩
  have stepA₁ : φ₁ (a 1) = a 2 := by
    rw [φ₁eq,Perm.mul_apply,swap_apply_of_ne_of_ne (aNe _ _ (by decide)) (disjoint _ _)]
    exact faceA 1
  have stepA₂ : φ₁ (a 2) = a 0 := by
    rw [φ₁eq,Perm.mul_apply,swap_apply_of_ne_of_ne (aNe _ _ (by decide)) (disjoint _ _)]
    exact faceA 2
  have stepA₀ : φ₁ (a 0) = b 2 := by
    rw [φ₁eq,Perm.mul_apply,swap_apply_left]
    exact faceB 0
  have stepB₂ : φ₁ (b 2) = b 1 := by
    rw [φ₁eq,Perm.mul_apply,swap_apply_of_ne_of_ne (disjoint _ _).symm (bNe _ _ (by decide))]
    exact faceB 2
  have face₁ : SameCycle φ₁ (a 1) (b 1) :=
    (cycle_step _ stepA₁).trans ((cycle_step _ stepA₂).trans
      ((cycle_step _ stepA₀).trans (cycle_step _ stepB₂)))
  have stepA₂' : φ₂ (a 2) = a 0 := by
    rw [φ₂eq,Perm.mul_apply,swap_apply_of_ne_of_ne (aNe _ _ (by decide)) (disjoint _ _)]
    exact stepA₂
  have stepA₀' : φ₂ (a 0) = b 2 := by
    rw [φ₂eq,Perm.mul_apply,swap_apply_of_ne_of_ne (aNe _ _ (by decide)) (disjoint _ _)]
    exact stepA₀
  have face₂ : SameCycle φ₂ (a 2) (b 2) :=
    (cycle_step _ stepA₂').trans (cycle_step _ stepA₀')
  have first : eulerDefect σ₁ α = 0 :=
    (eulerDefect_mulSwap_merge_of_not_rel differentComponents).trans flat
  have second : eulerDefect σ₂ α ≤ eulerDefect σ₁ α :=
    eulerDefect_mulSwap_le_of_face (fun h => disjoint 1 1 (α.injective h)) (by simpa using face₁)
  have third : eulerDefect σ₃ α ≤ eulerDefect σ₂ α :=
    eulerDefect_mulSwap_le_of_face (fun h => disjoint 2 2 (α.injective h)) (by simpa using face₂)
  exact le_antisymm (third.trans (second.trans first.le)) (eulerDefect_nonneg _ _)

#print axioms splice_triangle_faces
end K5Audit.Local.ExternalWagner
