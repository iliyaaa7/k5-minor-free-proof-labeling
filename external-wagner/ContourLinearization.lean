import ContourInterlacement

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

variable {D : Type} [Finite D] [DecidableEq D]

/-- Every cycle of a finite permutation with just one orbit can be numbered in successor order. -/
theorem exists_cycle_numbering (σ : Perm D) (one : cycleCount σ = 1) :
    ∃ (m : Nat) (rank : D ≃ Fin m),
      ∀ x, (rank (σ x)).val = ((rank x).val + 1) % m := by
  classical
  have ncard : Nat.card (Quotient (SameCycle.setoid σ)) = 1 := one
  letI : Subsingleton (Quotient (SameCycle.setoid σ)) :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  letI : Nonempty D := by
    have q : Nonempty (Quotient (SameCycle.setoid σ)) := (Nat.card_pos_iff.mp (by omega)).1
    let ⟨Q⟩ := q
    exact ⟨Q.out⟩
  let x : D := Classical.arbitrary D
  have single (a b : D) : SameCycle σ a b :=
    Quotient.exact (Subsingleton.elim (Quotient.mk (SameCycle.setoid σ) a) (Quotient.mk _ b))
  let m := orderOf σ
  let enumerate (i : Fin m) := (σ ^ i.val) x
  have fixed_all {k : Nat} (fix : (σ ^ k) x = x) : σ ^ k = 1 := by
    ext y
    obtain ⟨i, rfl⟩ := (single x y).exists_fin_pow_eq
    change (σ ^ k) ((σ ^ (i : Nat)) x) = (σ ^ (i : Nat)) x
    rw [← Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Perm.mul_apply, fix]
  have early {i j : Nat} (less : i < j) (bound : j < m)
      (equal : (σ ^ i) x = (σ ^ j) x) : False := by
    have splitting : i + (j-i) = j := by omega
    rw [← splitting, pow_add, Perm.mul_apply] at equal
    have fix : (σ ^ (j-i)) x = x := ((σ ^ i).injective equal).symm
    have dvd : m ∣ j-i := orderOf_dvd_iff_pow_eq_one.mpr (fixed_all fix)
    have upper := Nat.le_of_dvd (show 0 < j-i by omega) dvd
    omega
  have injective : Function.Injective enumerate := by
    intro i j eq
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (early h j.isLt eq).elim
    · exact h
    · exact (early h i.isLt eq.symm).elim
  have surjective : Function.Surjective enumerate := fun y => (single x y).exists_fin_pow_eq
  let e := Equiv.ofBijective enumerate ⟨injective,surjective⟩
  refine ⟨m,e.symm,?_⟩
  intro y
  let i := e.symm y
  have ey : e i = y := e.apply_symm_apply y
  have pos : 0 < m := orderOf_pos σ
  let j : Fin m := ⟨(i.val + 1) % m,Nat.mod_lt _ pos⟩
  have ej : e j = σ y := by
    change (σ ^ ((i.val + 1) % orderOf σ)) x = σ y
    rw [pow_mod_orderOf, pow_succ', Perm.mul_apply]
    have hi : (σ ^ i.val) x = y := ey
    rw [hi]
  exact congrArg Fin.val ((e.symm_apply_eq).mpr ej.symm)

/-- In the linear order obtained by cutting a rotation cycle, swapping at
positions `a` and `c` preserves the arc `(a,c]`. -/
theorem split_arc (σ : Perm D) {m : Nat} (rank : D ≃ Fin m)
    (step : ∀ x, (rank (σ x)).val = ((rank x).val + 1) % m)
    {a c : D} (ac : (rank a).val < (rank c).val) (x : D) :
    ((rank a).val < (rank ((σ * swap a c) x)).val ∧
      (rank ((σ * swap a c) x)).val ≤ (rank c).val) ↔
      ((rank a).val < (rank x).val ∧ (rank x).val ≤ (rank c).val) := by
  have bound (z : D) : (rank z).val < m := (rank z).isLt
  have ne : a ≠ c := fun h => by subst c; omega
  by_cases xa : x = a
  · subst x
    rw [Perm.mul_apply, swap_apply_left, step]
    by_cases wrap : (rank c).val + 1 < m
    · rw [Nat.mod_eq_of_lt wrap]; omega
    · have h : (rank c).val + 1 = m := by have := bound c; omega
      rw [h, Nat.mod_self]; omega
  by_cases xc : x = c
  · subst x
    rw [Perm.mul_apply, swap_apply_right, step,
      Nat.mod_eq_of_lt (by have := bound c; omega)]
    omega
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne xa xc, step]
  have va : (rank x).val ≠ (rank a).val := fun h => xa (rank.injective (Fin.ext h))
  have vc : (rank x).val ≠ (rank c).val := fun h => xc (rank.injective (Fin.ext h))
  by_cases wrap : (rank x).val + 1 < m
  · rw [Nat.mod_eq_of_lt wrap]; omega
  · have h : (rank x).val + 1 = m := by have := bound x; omega
    rw [h, Nat.mod_self]
    have := bound c
    omega

/-- After linearization, two retained edges in the contracted genus-zero map
cannot have alternating endpoints in the ordinary strict numeric order. -/
theorem no_linear_crossing (σ α : Perm D)
    (inv : Function.Involutive α) (plane : eulerDefect σ α = 0)
    (single : ∀ a b, SameCycle σ a b)
    {m : Nat} (rank : D ≃ Fin m)
    (step : ∀ x, (rank (σ x)).val = ((rank x).val + 1) % m)
    {a b c d : D} (ab : (rank a).val < (rank b).val)
    (bc : (rank b).val < (rank c).val) (cd : (rank c).val < (rank d).val)
    (edge₁ : α a = c) (edge₂ : α b = d) : False := by
  have different {x y : D} (less : (rank x).val < (rank y).val) : x ≠ y :=
    fun h => by subst y; omega
  have ac := ab.trans bc
  have ps := no_interlaced_darts σ α inv plane (different ab) (different ac)
    (different (ac.trans cd)) (different bc) (different (bc.trans cd))
    (different cd) edge₁ edge₂ (single a c) (single b d)
  let inside (x : D) := (rank a).val < (rank x).val ∧ (rank x).val ≤ (rank c).val
  have stable (x : D) : inside ((σ * swap a c) x) ↔ inside x := split_arc σ rank step ac x
  have all (i : Nat) : inside (((σ * swap a c) ^ i) b) ↔ inside b := by
    induction i with
    | zero => simp
    | succ i hyp => rw [pow_succ', Perm.mul_apply, stable, hyp]
  obtain ⟨i, h⟩ := ps.exists_nat_pow_eq
  have outside : ¬ inside d := fun h => (Nat.not_le_of_lt cd) h.2
  exact outside (h ▸ (all i).mpr ⟨ab,bc.le⟩)

/-- The dart numbering and the numeric noncrossing property of the final
rotation are obtained together from the connected genus-zero hypermap. -/
theorem contract_to_numbered_noncrossing (σ α : Perm D)
    (inv : Function.Involutive α) (plane : eulerDefect σ α = 0)
    (connected : numComponents σ α = 1) :
    ∃ (σ' α' : Perm D) (m : Nat) (rank : D ≃ Fin m),
      RotationContractions σ α σ' α' ∧ cycleCount σ' = 1 ∧ σ' * α' = σ * α ∧
      (∀ x, (rank (σ' x)).val = ((rank x).val + 1) % m) ∧
      ∀ a b c d, (rank a).val < (rank b).val →
        (rank b).val < (rank c).val → (rank c).val < (rank d).val →
        α' a = c → α' b = d → False := by
  obtain ⟨σ',α',contractions,one,inv',plane',face⟩ :=
    contract_to_one_rotation σ α inv plane connected
  obtain ⟨m,rank,next⟩ := exists_cycle_numbering σ' one
  have ncard : Nat.card (Quotient (SameCycle.setoid σ')) = 1 := one
  letI : Subsingleton (Quotient (SameCycle.setoid σ')) :=
    Finite.card_le_one_iff_subsingleton.mp (by omega)
  have every (a b : D) : SameCycle σ' a b :=
    Quotient.exact (Subsingleton.elim (Quotient.mk (SameCycle.setoid σ') a) (Quotient.mk _ b))
  exact ⟨σ',α',m,rank,contractions,one,face,next,
    fun _ _ _ _ => no_linear_crossing σ' α' inv' plane' every rank next⟩

#print axioms contract_to_numbered_noncrossing
end K5Audit.Local.ExternalWagner
