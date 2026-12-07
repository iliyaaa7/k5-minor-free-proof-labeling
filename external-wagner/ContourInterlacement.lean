import LeanPool.K5MinorFreeChoosability.Wagner.HypermapKit

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

variable {D : Type} [Finite D] [DecidableEq D]

/-- Detaching unused pairs from an involution preserves genus zero. -/
theorem detach_pairs_outside (σ α : Perm D) (S : Finset D)
    (inv : Function.Involutive α) (stable : ∀ z ∈ S, α z ∈ S)
    (flat : eulerDefect σ α = 0) :
    ∃ β : Perm D, eulerDefect σ β = 0 ∧
      (∀ z ∈ S, β z = α z) ∧ (∀ z ∉ S, β z = z) := by
  classical
  letI := Fintype.ofFinite D
  let count (p : Perm D) := (Finset.univ.filter (fun z => z ∉ S ∧ p z ≠ z)).card
  have go (k : Nat) (p : Perm D) (hk : count p = k)
      (inv : Function.Involutive p) (stable : ∀ z ∈ S, p z ∈ S)
      (flat : eulerDefect σ p = 0) :
      ∃ β : Perm D, eulerDefect σ β = 0 ∧
        (∀ z ∈ S, β z = p z) ∧ (∀ z ∉ S, β z = z) := by
    induction k using Nat.strong_induction_on generalizing p with
    | h k ih =>
      by_cases done : ∀ z ∉ S, p z = z
      · exact ⟨p,flat,fun _ _ => rfl,done⟩
      push Not at done
      obtain ⟨x,hx,moved⟩ := done
      let y := p x
      have hy : y ∉ S := fun h => hx (inv x ▸ stable y h)
      let q := p * swap x y
      have different : x ≠ y := moved.symm
      have px : p x = y := rfl
      have py : p y = x := inv x
      have qx : q x = x := by simp [q,py]
      have qy : q y = y := by simp [q,px]
      have rest (z : D) (nx : z ≠ x) (ny : z ≠ y) : q z = p z := by
        simp [q,swap_apply_of_ne_of_ne nx ny]
      have nextInv : Function.Involutive q := by
        intro z
        by_cases nx : z = x
        · subst z
          rw [qx,qx]
        by_cases ny : z = y
        · subst z
          rw [qy,qy]
        rw [rest z nx ny,rest (p z) (fun h => ny (p.injective (h.trans py.symm)))
          (fun h => nx (p.injective (h.trans px.symm))),inv]
      have agrees (z) (hz : z ∈ S) : q z = p z :=
        rest z (fun eq => hx (eq ▸ hz)) (fun eq => hy (eq ▸ hz))
      have lower : count q < k := by
        rw [← hk]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
        · intro z hz
          obtain ⟨outside,neq⟩ := (Finset.mem_filter.mp hz).2
          have pneq : p z ≠ z := by
            have nx : z ≠ x := fun h => neq (h.symm ▸ qx)
            have ny : z ≠ y := fun h => neq (h.symm ▸ qy)
            rwa [rest z nx ny] at neq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,outside,pneq⟩
        · intro eq
          have hit : x ∈ Finset.univ.filter (fun z => z ∉ S ∧ p z ≠ z) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx,moved⟩
          exact (Finset.mem_filter.mp (eq.symm ▸ hit)).2.2 qx
      have xy : SameCycle p x y := ⟨1,by simp [px]⟩
      have down := eulerDefect_mul_swap_right (σ := σ) different xy
      have flat' : eulerDefect σ q = 0 := by
        change eulerDefect σ q ≤ eulerDefect σ p at down
        have up := eulerDefect_nonneg σ q
        omega
      obtain ⟨β,bflat,agree,bfix⟩ := ih _ lower q rfl nextInv
        (fun z hz => agrees z hz ▸ stable z hz) flat'
      exact ⟨β,bflat,fun z hz => (agree z hz).trans (agrees z hz),bfix⟩
  exact go (count α) α rfl inv stable flat

private theorem same_components (σ τ : Perm D)
    (in_rotation : ∀ z, SameCycle σ z (τ z)) :
    numComponents σ τ = cycleCount σ := by
  refine numClasses_congr (fun a b => ⟨?_,compSetoid_of_sameCycle_left⟩)
  exact compSetoid_le (SameCycle.setoid σ) (fun z => ⟨1,by simp⟩) in_rotation

/-- Two retained edges cannot interlace on a rotation cycle of a
genus-zero map. Interlacement is expressed by the other endpoints
falling into different cycles after cutting at the first pair. -/
theorem no_interlaced_darts (σ α : Perm D) (inv : Function.Involutive α)
    (plane : eulerDefect σ α = 0) {a b c d : D}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (edge₁ : α a = c) (edge₂ : α b = d)
    (on₁ : SameCycle σ a c) (on₂ : SameCycle σ b d) :
    SameCycle (σ * swap a c) b d := by
  classical
  have ca : α c = a := edge₁ ▸ inv a
  have db : α d = b := edge₂ ▸ inv b
  let S : Finset D := {a,b,c,d}
  obtain ⟨β,flat,agree,fixed⟩ := detach_pairs_outside σ α S inv (by
    intro z hz
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · simp [edge₁]
    · simp [edge₂]
    · simp [ca]
    · simp [db]) plane
  have permutation : β = swap a c * swap b d := by
    ext z
    by_cases hz : z ∈ S
    · rw [agree _ hz]
      simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [edge₁,Perm.mul_apply,swap_apply_of_ne_of_ne ab ad,swap_apply_left]
      · rw [edge₂,Perm.mul_apply,swap_apply_left,swap_apply_of_ne_of_ne ad.symm cd.symm]
      · rw [ca,Perm.mul_apply,swap_apply_of_ne_of_ne bc.symm cd,swap_apply_right]
      · rw [db,Perm.mul_apply,swap_apply_right,swap_apply_of_ne_of_ne ab.symm bc]
    · rw [fixed _ hz]
      simp only [S,Finset.mem_insert,Finset.mem_singleton,not_or] at hz
      simp [swap_apply_of_ne_of_ne hz.1 hz.2.2.1,
        swap_apply_of_ne_of_ne hz.2.1 hz.2.2.2]
  have oneSwap (x y : D) (h : SameCycle σ x y) (z : D) :
      SameCycle σ z (swap x y z) := by
    by_cases hx : z = x
    · subst z; simpa using h
    by_cases hy : z = y
    · subst z; simpa using h.symm
    rw [swap_apply_of_ne_of_ne hx hy]
  have both (z : D) : SameCycle σ z (β z) := by
    rw [permutation,Perm.mul_apply]
    exact (oneSwap b d on₂ z).trans (oneSwap a c on₁ _)
  have k₁ := same_components σ (swap a c) (oneSwap a c on₁)
  have k₂ := same_components σ β both
  by_contra apart
  have αsplit : ¬ SameCycle (swap a c) b d :=
    fun h => bd (h.eq_of_left (swap_apply_of_ne_of_ne ab.symm bc))
  have alpha_one : ¬ SameCycle (1 : Perm D) a c := fun h => ac (by simpa using h)
  have first := cycleCount_mul_swap_of_not_sameCycle alpha_one
  simp only [one_mul] at first
  have second := cycleCount_mul_swap_of_not_sameCycle αsplit
  have face₁ := cycleCount_mul_swap_of_sameCycle ac on₁
  have face₂ := cycleCount_mul_swap_of_not_sameCycle apart
  have planarOne := eulerDefect_one_right σ
  unfold eulerDefect at flat planarOne
  rw [k₂,permutation,← mul_assoc] at flat
  rw [same_components σ 1 (fun z => by simpa using SameCycle.refl σ z),mul_one] at planarOne
  omega

/-- Contract only edges whose darts are in distinct rotation cycles.
The detached darts stay in the ambient type as fixed points of alpha. -/
inductive RotationContractions : Perm D → Perm D → Perm D → Perm D → Prop where
  | refl (σ α) : RotationContractions σ α σ α
  | contract {σ α σ' α'} (x y : D)
      (pair : α x = y) (back : α y = x) (apart : ¬ SameCycle σ x y)
      (rest : RotationContractions (σ * swap x y) (α * swap x y) σ' α') :
      RotationContractions σ α σ' α'

private theorem detach_involutive (α : Perm D) (inv : Function.Involutive α)
    {x y : D} (pair : α x = y) (back : α y = x) :
    Function.Involutive (α * swap x y) := by
  let β := α * swap x y
  have atX : β x = x := by simp [β,back]
  have atY : β y = y := by simp [β,pair]
  have rest (z) (hx : z ≠ x) (hy : z ≠ y) : β z = α z := by
    simp [β,swap_apply_of_ne_of_ne hx hy]
  intro z
  change β (β z) = z
  by_cases hx : z = x
  · subst z
    rw [atX,atX]
  by_cases hy : z = y
  · subst z
    rw [atY,atY]
  rw [rest _ hx hy,rest _ (fun h => hy (α.injective (h.trans back.symm)))
    (fun h => hx (α.injective (h.trans pair.symm))),inv]

/-- An Euler-zero connected map can be contracted to a single rotation
cycle. The contraction sequence keeps the face permutation unchanged. -/
theorem contract_to_one_rotation (σ α : Perm D) (inv : Function.Involutive α)
    (plane : eulerDefect σ α = 0) (connected : numComponents σ α = 1) :
    ∃ σ' α' : Perm D, RotationContractions σ α σ' α' ∧ cycleCount σ' = 1 ∧
      Function.Involutive α' ∧ eulerDefect σ' α' = 0 ∧ σ' * α' = σ * α := by
  classical
  have solve (k : Nat) (p q : Perm D) (count : cycleCount p = k)
      (inv : Function.Involutive q) (flat : eulerDefect p q = 0)
      (con : numComponents p q = 1) :
      ∃ p' q' : Perm D, RotationContractions p q p' q' ∧ cycleCount p' = 1 ∧
        Function.Involutive q' ∧ eulerDefect p' q' = 0 ∧ p' * q' = p * q := by
    induction k using Nat.strong_induction_on generalizing p q with
    | h k ih =>
      by_cases done : cycleCount p = 1
      · exact ⟨p,q,.refl p q,done,inv,flat,rfl⟩
      have crosses : ∃ x, ¬ SameCycle p x (q x) := by
        by_contra notCross
        push Not at notCross
        exact done ((same_components p q notCross).symm.trans con)
      obtain ⟨x,apart⟩ := crosses
      let y := q x
      have ne : x ≠ y := by
        intro eq
        apply apart
        change SameCycle p x y
        rw [← eq]
      have back : q y = x := inv x
      let p₁ := p * swap x y
      let q₁ := q * swap x y
      have face : p₁ * q₁ = p * q := by
        ext z
        simp only [p₁,q₁,Perm.mul_apply]
        by_cases hx : z = x
        · subst z
          rw [swap_apply_left,back,swap_apply_left]
        by_cases hy : z = y
        · subst z
          rw [swap_apply_right,show q x = y from rfl,swap_apply_right,back]
        have nx : q z ≠ x := fun eq => hy (q.injective (eq.trans back.symm))
        have ny : q z ≠ y := fun eq => hx (q.injective eq)
        rw [swap_apply_of_ne_of_ne hx hy,swap_apply_of_ne_of_ne nx ny]
      have down := eulerDefect_merge (σ := p) (α := q) ne (rfl : q x = y) back apart
      have flat₁ : eulerDefect p₁ q₁ = 0 := by
        change eulerDefect p₁ q₁ ≤ eulerDefect p q at down
        have lower := eulerDefect_nonneg p₁ q₁
        omega
      have fewerRotations := cycleCount_mul_swap_of_not_sameCycle apart
      have pairCycle : SameCycle q x y := ⟨1,by simp [y]⟩
      have morePairs := cycleCount_mul_swap_of_sameCycle ne pairCycle
      change cycleCount p₁ + 1 = cycleCount p at fewerRotations
      change cycleCount q₁ = cycleCount q + 1 at morePairs
      have con₁ : numComponents p₁ q₁ = 1 := by
        unfold eulerDefect at flat flat₁
        rw [face] at flat₁
        omega
      obtain ⟨p',q',steps,endCount,endInv,endFlat,endFace⟩ :=
        ih (cycleCount p₁) (by omega) p₁ q₁ rfl (detach_involutive q inv rfl back) flat₁ con₁
      exact ⟨p',q',.contract x y rfl back apart steps,endCount,endInv,endFlat,endFace.trans face⟩
  exact solve (cycleCount σ) σ α rfl inv plane connected

#print axioms no_interlaced_darts
#print axioms contract_to_one_rotation
end K5Audit.Local.ExternalWagner
