import PlaneDartPruning
import TriangleFaceSurgery

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm SimpleGraph LeanPool.K5MinorFreeChoosability

theorem invariant_on_cycle {D V : Type} [Finite D] (π : Perm D) (F : D → V)
    (inv : ∀ x, F (π x) = F x) {u v : D} (cycle : SameCycle π u v) : F u = F v := by
  obtain ⟨k, rfl⟩ := cycle.exists_nat_pow_eq
  clear cycle
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Perm.mul_apply, inv, ← ih]

/-- Gluing across facial triangles with opposite orientations produces a plane
map. Parallel copies of the three shared edges are removed at the end. -/
theorem planar_union_of_facial_triangles {V : Type} [Finite V] {A B : SimpleGraph V}
    (MA : PlaneMap A) (MB : PlaneMap B) (t : Fin 3 ↪ V)
    (common : ∀ v, (∃ u, A.Adj v u) ∧ (∃ u, B.Adj v u) ↔ v ∈ Set.range t)
    (clique : ∀ i j, i ≠ j → A.Adj (t i) (t j))
    (a : Fin 3 ↪ A.Dart) (b : Fin 3 ↪ B.Dart)
    (headA : ∀ i, (a i).snd = t i) (headB : ∀ i, (b i).snd = t i)
    (faceA : ∀ i : Fin 3, MA.facePerm (a i) = a (i + 1))
    (faceB : ∀ i : Fin 3, MB.facePerm (b i) = b (i - 1)) :
    IsPlanar (A ⊔ B) := by
  classical
  letI := Fintype.ofFinite V
  let σ₀ := Perm.sumCongr MA.rot MB.rot
  let α := Perm.sumCongr (dartSymm A) (dartSymm B)
  let a' : Fin 3 ↪ A.Dart ⊕ B.Dart := ⟨fun i => Sum.inl (a i),fun _ _ h => a.injective (Sum.inl.inj h)⟩
  let b' : Fin 3 ↪ A.Dart ⊕ B.Dart := ⟨fun i => Sum.inr (b i),fun _ _ h => b.injective (Sum.inr.inj h)⟩
  let L (i : Fin 3) := α (a' i)
  let R (i : Fin 3) := α (b' i)
  let σ₁ := σ₀ * swap (L 0) (R 0)
  let σ₂ := σ₁ * swap (L 1) (R 1)
  let σ₃ := σ₂ * swap (L 2) (R 2)
  let F (d : A.Dart ⊕ B.Dart) := (sumDart d).fst
  have inv : Function.Involutive α := by rintro (d | d) <;> simp [α,dartSymm]
  have flat₀ : eulerDefect σ₀ α = 0 := by
    change eulerDefect (Perm.sumCongr MA.rot MB.rot) (Perm.sumCongr (dartSymm A) (dartSymm B)) = 0
    rw [eulerDefect_sumCongr,MA.eulerDefect_eq_zero,MB.eulerDefect_eq_zero,add_zero]
  have preserved₀ : ∀ x, F (σ₀ x) = F x := by
    rintro (d | d)
    · exact MA.isRotationSystem.fst_apply d
    · exact MB.isRotationSystem.fst_apply d
  have leftTail (i : Fin 3) : F (L i) = t i := headA i
  have rightTail (i : Fin 3) : F (R i) = t i := headB i
  have sameTail (i : Fin 3) : F (L i) = F (R i) := (leftTail i).trans (rightTail i).symm
  have preserved₁ : ∀ x, F (σ₁ x) = F x := mulSwap_preserves F preserved₀ (sameTail 0)
  have preserved₂ : ∀ x, F (σ₂ x) = F x := mulSwap_preserves F preserved₁ (sameTail 1)
  have preserved₃ : ∀ x, F (σ₃ x) = F x := mulSwap_preserves F preserved₂ (sameTail 2)
  have flat₃ : eulerDefect σ₃ α = 0 := by
    apply splice_triangle_faces σ₀ α a' b' (fun _ _ => Sum.inl_ne_inr)
    · exact not_compSetoid_sumCongr (a 0).symm (b 0).symm
    · intro i
      change Sum.inl (MA.facePerm (a i)) = Sum.inl (a (i+1))
      rw [faceA]
    · intro i
      change Sum.inr (MB.facePerm (b i)) = Sum.inr (b (i-1))
      rw [faceB]
    · exact flat₀
  let sideAt (i : Fin 3) (z : A.Dart ⊕ B.Dart) : Prop := F z = t i ∧ z.isLeft
  have side₀ (i : Fin 3) (z) : sideAt i (σ₀ z) = sideAt i z := by
    change (F (σ₀ z) = t i ∧ (σ₀ z).isLeft) = (F z = t i ∧ z.isLeft)
    rw [preserved₀]
    cases z <;> rfl
  have matches_other (i j : Fin 3) (ne : i ≠ j) : sideAt i (L j) = sideAt i (R j) := by
    have d : t j ≠ t i := fun e => ne (t.injective e.symm)
    change (F (L j) = t i ∧ (L j).isLeft) = (F (R j) = t i ∧ (R j).isLeft)
    simp [leftTail,rightTail,d]
  have opposite (i : Fin 3) : sideAt i (L i) ≠ sideAt i (R i) := by
    have h₁ : sideAt i (L i) := ⟨leftTail i, rfl⟩
    have h₂ : ¬ sideAt i (R i) := by
      intro h
      exact Bool.false_ne_true h.2
    exact fun e => h₂ (e ▸ h₁)
  have separate₀ : ¬ SameCycle σ₀ (L 0) (R 0) :=
    fun h => opposite 0 (invariant_on_cycle σ₀ (sideAt 0) (side₀ 0) h)
  have side₁ (i : Fin 3) (ne : i ≠ 0) : ∀ z, sideAt i (σ₁ z) = sideAt i z :=
    mulSwap_preserves (sideAt i) (side₀ i) (matches_other i 0 ne)
  have separate₁ : ¬ SameCycle σ₁ (L 1) (R 1) :=
    fun h => opposite 1 (invariant_on_cycle σ₁ (sideAt 1) (side₁ 1 (by decide)) h)
  have side₂ : ∀ z, sideAt 2 (σ₂ z) = sideAt 2 z :=
    mulSwap_preserves (sideAt 2) (side₁ 2 (by decide)) (matches_other 2 1 (by decide))
  have separate₂ : ¬ SameCycle σ₂ (L 2) (R 2) :=
    fun h => opposite 2 (invariant_on_cycle σ₂ (sideAt 2) side₂ h)
  have shared : Nat.card {v // (∃ u, A.Adj v u) ∧ (∃ u, B.Adj v u)} = 3 := by
    let f (i : Fin 3) : {v // (∃ u, A.Adj v u) ∧ (∃ u, B.Adj v u)} :=
      ⟨t i,(common (t i)).mpr ⟨i,rfl⟩⟩
    have onto : Function.Surjective f := by
      rintro ⟨v,hv⟩
      obtain ⟨i,e⟩ := (common v).mp hv
      exact ⟨i,Subtype.ext e⟩
    have inj : Function.Injective f := fun _ _ h => t.injective (congrArg Subtype.val h)
    simpa using (Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)).symm
  have count₀ : cycleCount σ₀ =
      Nat.card {v // ∃ u, A.Adj v u} + Nat.card {v // ∃ u, B.Adj v u} := by
    dsimp only [σ₀]
    rw [cycleCount_sumCongr,cycleCount_eq_card_nonisolated MA.isRotationSystem,
      cycleCount_eq_card_nonisolated MB.isRotationSystem]
  have count₁ : cycleCount σ₁ + 1 = cycleCount σ₀ :=
    cycleCount_mul_swap_of_not_sameCycle separate₀
  have count₂ : cycleCount σ₂ + 1 = cycleCount σ₁ :=
    cycleCount_mul_swap_of_not_sameCycle separate₁
  have count₃ : cycleCount σ₃ + 1 = cycleCount σ₂ :=
    cycleCount_mul_swap_of_not_sameCycle separate₂
  have finalCount : cycleCount σ₃ ≤ Nat.card {v // ∃ u, (A ⊔ B).Adj v u} := by
    have countSup := natCard_nonisolated_sup (GA := A) (GB := B)
    omega
  let kept (z : A.Dart ⊕ B.Dart) : Prop := match z with
    | .inl _ => True
    | .inr e => ¬ (e.fst ∈ Set.range t ∧ e.snd ∈ Set.range t)
  let keep := Finset.univ.filter kept
  have keep_iff (z) : z ∈ keep ↔ kept z := by simp [keep]
  have stable : ∀ z ∈ keep, α z ∈ keep := by
    intro z h
    rw [keep_iff] at h ⊢
    cases z with
    | inl d => trivial
    | inr d =>
      change ¬ (d.snd ∈ Set.range t ∧ d.fst ∈ Set.range t)
      exact fun q => h ⟨q.2,q.1⟩
  have noDuplicate (c : A.Dart) (d : B.Dart) (e : c.toProd = d.toProd) :
      ¬ kept (Sum.inr d) := by
    have x : c.fst = d.fst := congrArg Prod.fst e
    have y : c.snd = d.snd := congrArg Prod.snd e
    exact fun h => h ⟨(common _).mp ⟨⟨c.snd,x ▸ c.adj⟩,⟨d.snd,d.adj⟩⟩,
      (common _).mp ⟨⟨c.fst,y ▸ c.adj.symm⟩,⟨d.fst,d.adj.symm⟩⟩⟩
  have inj : ∀ x y, x ∈ keep → y ∈ keep → sumDart x = sumDart y → x = y := by
    rintro (c | d) (c' | d') hx hy h
    all_goals have e := congrArg SimpleGraph.Dart.toProd h
    · exact congrArg Sum.inl ((SimpleGraph.Dart.ext_iff _ _).mpr e)
    · exact (noDuplicate c d' e ((keep_iff _).mp hy)).elim
    · exact (noDuplicate c' d e.symm ((keep_iff _).mp hx)).elim
    · exact congrArg Sum.inr ((SimpleGraph.Dart.ext_iff _ _).mpr e)
  have onto : ∀ d : (A ⊔ B).Dart, ∃ z ∈ keep, sumDart z = d := by
    intro d
    by_cases edge : A.Adj d.fst d.snd
    · exact ⟨Sum.inl ⟨d.toProd,edge⟩,(keep_iff _).mpr trivial,rfl⟩
    · have edgeB := ((SimpleGraph.sup_adj _ _ _ _).mp d.adj).resolve_left edge
      refine ⟨Sum.inr ⟨d.toProd,edgeB⟩,(keep_iff _).mpr ?_,rfl⟩
      rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
      have ne : i ≠ j := fun e => d.adj.ne (hi.symm.trans (e ▸ hj))
      exact edge (hi ▸ hj ▸ clique i j ne)
  exact planar_of_pruned_darts σ₃ α inv flat₃ sumDart keep stable
    (fun z _ => sumDart_symm z) preserved₃ inj onto finalCount

#print axioms planar_union_of_facial_triangles
end K5Audit.Local.ExternalWagner
