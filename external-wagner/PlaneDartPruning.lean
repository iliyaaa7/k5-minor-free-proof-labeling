import ContourInterlacement
import LeanPool.K5MinorFreeChoosability.Wagner.Glue

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

variable {D : Type} [Finite D] [DecidableEq D]

/-- Isolate a finite collection of darts in the rotation. The label of a
rotation orbit remains constant and each removed dart adds at most one orbit. -/
theorem detach_rotation_darts {V : Type} (F : D → V) (σ α : Perm D)
    (label : ∀ x, F (σ x) = F x) (erase : Finset D) :
    ∃ π : Perm D, (∀ x ∈ erase, π x = x) ∧ (∀ x, F (π x) = F x) ∧
      eulerDefect π α ≤ eulerDefect σ α ∧ cycleCount π ≤ cycleCount σ + erase.card := by
  induction erase using Finset.induction_on generalizing σ with
  | empty => exact ⟨σ,by simp,label,le_rfl,by simp⟩
  | @insert a rest ha ih =>
    obtain ⟨π,fix,preserve,defect,count⟩ := ih σ label
    let π' := removeFromCycle π a
    refine ⟨π',?_,removeFromCycle_preserves F preserve a,
      (eulerDefect_removeFromCycle π α a).trans defect,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact removeFromCycle_apply_self π x
      · by_cases eq : x = a
        · subst x; exact removeFromCycle_apply_self π a
        · exact removeFromCycle_fix (fix x hx) eq
    · have h : cycleCount π' ≤ cycleCount π + 1 := by
        by_cases eat : π a = a
        · have inv : π⁻¹ a = a := π.injective (by simpa using eat.symm)
          rw [show π' = π from removeFromCycle_eq_of_fixed inv]
          omega
        · rw [show π' = _ from rfl,cycleCount_removeFromCycle eat]
      rw [Finset.card_insert_of_notMem ha]
      omega

/-- Keeping exactly one copy of each surviving dart realizes a plane graph.
Discarded darts are detached from both permutations before taking the subtype. -/
theorem planar_of_pruned_darts {V : Type} [Finite V] {G : SimpleGraph V}
    (σ α : Perm D) (inv : Function.Involutive α) (flat : eulerDefect σ α = 0)
    (τ : D → G.Dart) (keep : Finset D) (stable : ∀ x ∈ keep, α x ∈ keep)
    (reverse : ∀ x ∈ keep, τ (α x) = (τ x).symm)
    (label : ∀ x, (τ (σ x)).fst = (τ x).fst)
    (inj : ∀ x y, x ∈ keep → y ∈ keep → τ x = τ y → x = y)
    (onto : ∀ d, ∃ x ∈ keep, τ x = d)
    (count : cycleCount σ ≤ Nat.card {v // ∃ u, G.Adj v u}) : IsPlanar G := by
  classical
  letI := Fintype.ofFinite D
  obtain ⟨β,flat',agree,fix⟩ := detach_pairs_outside σ α keep inv stable flat
  obtain ⟨π,fix',label',defect,cycles⟩ :=
    detach_rotation_darts (fun z => (τ z).fst) σ β label (Finset.univ \ keep)
  have size : (Finset.univ \ keep).card = Nat.card {x // x ∉ keep} := by
    rw [← Fintype.card_coe (Finset.univ \ keep), ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp)
  exact isPlanar_of_hypermap_sub (fun x => x ∈ keep) π β
    (fun x hx => ⟨fix' x (by simp [hx]),fix x hx⟩) (defect.trans flat'.le) τ
    (fun x hx => by rw [agree x hx]; exact reverse x hx) (fun x _ => label' x)
    inj onto (by omega)

#print axioms planar_of_pruned_darts
end K5Audit.Local.ExternalWagner
