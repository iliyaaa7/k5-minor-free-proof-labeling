import PlaneLoopCut
import FacialTriangleGlue
import LeanPool.K5MinorFreeChoosability.Wagner.Facial

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm SimpleGraph LeanPool.K5MinorFreeChoosability

/-- A triangle has an empty side if all outside darts can be joined through
the exterior. Contract two edges of the triangle and cut its remaining loop.
The two sides of the cut cannot belong to the same plane-map component. -/
theorem triangle_facial_of_connected_exterior {V : Type} [Finite V] {G : SimpleGraph V}
    (M : PlaneMap G) {u v w : V} (uv : G.Adj u v) (vw : G.Adj v w) (wu : G.Adj w u)
    (X : Set V) (outU : u ∉ X) (outV : v ∉ X) (outW : w ∉ X)
    (conn : ConnSet G X)
    (cover : ∀ d : G.Dart, (d.fst = u ∨ d.fst = v ∨ d.fst = w) →
      (d.snd = u ∨ d.snd = v ∨ d.snd = w) ∨ d.snd ∈ X)
    (cover' : ∀ d : G.Dart, (d.fst = u ∨ d.fst = v ∨ d.fst = w) ∨ d.fst ∈ X) :
    let p : G.Dart := ⟨(u,v),uv⟩
    let q : G.Dart := ⟨(v,w),vw⟩
    let r : G.Dart := ⟨(w,u),wu⟩
    (M.facePerm p = q ∧ M.facePerm q = r ∧ M.facePerm r = p) ∨
    (M.facePerm p.symm = r.symm ∧ M.facePerm q.symm = p.symm ∧ M.facePerm r.symm = q.symm) := by
  classical
  letI := Fintype.ofFinite V
  dsimp only
  let p : G.Dart := ⟨(u,v),uv⟩
  let q : G.Dart := ⟨(v,w),vw⟩
  let r : G.Dart := ⟨(w,u),wu⟩
  change (M.facePerm p = q ∧ M.facePerm q = r ∧ M.facePerm r = p) ∨
    (M.facePerm p.symm = r.symm ∧ M.facePerm q.symm = p.symm ∧ M.facePerm r.symm = q.symm)
  have nuv := uv.ne
  have nvw := vw.ne
  have nwu := wu.ne
  have dNe {a b : G.Dart} (ne : a.fst ≠ b.fst ∨ a.snd ≠ b.snd) : a ≠ b :=
    fun h => ne.elim (fun h' => h' (congrArg (fun z : G.Dart => z.fst) h)) (fun h' => h' (congrArg (fun z : G.Dart => z.snd) h))
  have pNe : p ≠ p.symm := dNe (Or.inl nuv)
  have qNe : q ≠ q.symm := dNe (Or.inl nvw)
  have rNe : r ≠ r.symm := dNe (Or.inl nwu)
  have qp : q ≠ p := dNe (Or.inl nuv.symm)
  have qps : q ≠ p.symm := dNe (Or.inr nwu)
  have qsp : q.symm ≠ p := dNe (Or.inl nwu)
  have qsps : q.symm ≠ p.symm := dNe (Or.inl nvw.symm)
  have rp : r ≠ p := dNe (Or.inl nwu)
  have rps : r ≠ p.symm := dNe (Or.inl nvw.symm)
  have rsp : r.symm ≠ p := dNe (Or.inr nvw.symm)
  have rsps : r.symm ≠ p.symm := dNe (Or.inl nuv)
  have rq : r ≠ q := dNe (Or.inl nvw.symm)
  have rqs : r ≠ q.symm := dNe (Or.inr nuv)
  have rsq : r.symm ≠ q := dNe (Or.inl nuv)
  have rsqs : r.symm ≠ q.symm := dNe (Or.inl nwu.symm)
  let σ₀ := M.rot
  let α₀ := dartSymm G
  let σ₁ := σ₀ * swap p p.symm
  let α₁ := α₀ * swap p p.symm
  let σ₂ := σ₁ * swap q q.symm
  let α₂ := α₁ * swap q q.symm
  let σ₃ := σ₂ * swap r r.symm
  let α₃ := α₂ * swap r r.symm
  have a₀ (d : G.Dart) : α₀ d = d.symm := rfl
  have a₁ (z : G.Dart) (h : z ≠ p) (h' : z ≠ p.symm) : α₁ z = z.symm := by
    simp [α₁,swap_apply_of_ne_of_ne h h',a₀]
  have a₂ (z : G.Dart) (hp : z ≠ p) (hps : z ≠ p.symm) (hq : z ≠ q) (hqs : z ≠ q.symm) :
      α₂ z = z.symm := by
    simp [α₂,swap_apply_of_ne_of_ne hq hqs,a₁ z hp hps]
  have qPair : α₁ q = q.symm := a₁ q qp qps
  have qBack : α₁ q.symm = q := (a₁ _ qsp qsps).trans q.symm_symm
  have rPair : α₂ r = r.symm := a₂ r rp rps rq rqs
  have rBack : α₂ r.symm = r := (a₂ _ rsp rsps rsq rsqs).trans r.symm_symm
  have σ₀tail (d : G.Dart) : (σ₀ d).fst = d.fst := M.isRotationSystem.fst_apply _
  have apart₀ : ¬ SameCycle σ₀ p p.symm := by
    intro h
    exact nuv (invariant_on_cycle σ₀ (fun z : G.Dart => z.fst) σ₀tail h)
  let flag (d : G.Dart) : Prop := d.fst = w
  have flag₀ (d : G.Dart) : flag (σ₀ d) = flag d := by simp [flag,σ₀tail]
  have flag₁ : ∀ d, flag (σ₁ d) = flag d :=
    mulSwap_preserves flag flag₀ (by change (u = w) = (v = w); simp [nwu.symm,nvw])
  have apart₁ : ¬ SameCycle σ₁ q q.symm := by
    intro h
    have e := invariant_on_cycle σ₁ flag flag₁ h
    have yes : flag q.symm := rfl
    rw [← e] at yes
    exact nvw yes
  have twoMerges : SameCycle σ₂ r r.symm := by
    have one : SameCycle σ₁ q r.symm := by
      have l := sameCycle_of_merge apart₀ (M.isRotationSystem.sameCycle q p.symm rfl)
      have join := sameCycle_mulSwap_of_not apart₀
      have rt := sameCycle_of_merge apart₀ (M.isRotationSystem.sameCycle p r.symm rfl)
      exact l.trans (join.symm.trans rt)
    have two : SameCycle σ₁ r q.symm :=
      sameCycle_of_merge apart₀ (M.isRotationSystem.sameCycle r q.symm rfl)
    exact (sameCycle_of_merge apart₁ two).trans
      ((sameCycle_mulSwap_of_not apart₁).symm.trans (sameCycle_of_merge apart₁ one))
  have flat₁ : eulerDefect σ₁ α₁ = 0 := by
    have lo := eulerDefect_nonneg σ₁ α₁
    have hi := eulerDefect_merge (σ := σ₀) (α := α₀) pNe rfl p.symm_symm apart₀
    exact le_antisymm (hi.trans M.eulerDefect_eq_zero.le) lo
  have flat₂ : eulerDefect σ₂ α₂ = 0 := by
    have lo := eulerDefect_nonneg σ₂ α₂
    have hi := eulerDefect_merge (σ := σ₁) (α := α₁) qNe qPair qBack apart₁
    exact le_antisymm (hi.trans flat₁.le) lo
  let C := compSetoid σ₃ α₃
  have separated : ¬ C r r.symm :=
    cut_plane_loop σ₂ α₂ rNe rPair rBack twoMerges flat₂
  have face : σ₃ * α₃ = M.facePerm :=
    (switch_pair_face σ₂ α₂ rPair rBack).trans
      ((switch_pair_face σ₁ α₁ qPair qBack).trans (switch_pair_face σ₀ α₀ rfl p.symm_symm))
  let triangle (d : G.Dart) : Prop :=
    d = p ∨ d = p.symm ∨ d = q ∨ d = q.symm ∨ d = r ∨ d = r.symm
  have triangleEnds (d : G.Dart) :
      (d.fst = u ∨ d.fst = v ∨ d.fst = w) →
      (d.snd = u ∨ d.snd = v ∨ d.snd = w) → triangle d := by
    intro h k
    have extD (a b : G.Dart) (h : a.fst = b.fst) (k : a.snd = b.snd) : a = b :=
      (Dart.ext_iff _ _).mpr (Prod.ext h k)
    rcases h with h | h | h <;> rcases k with k | k | k
    · exact (d.adj.ne (h.trans k.symm)).elim
    · exact Or.inl (extD d p h k)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (extD d r.symm h k)))))
    · exact Or.inr (Or.inl (extD d p.symm h k))
    · exact (d.adj.ne (h.trans k.symm)).elim
    · exact Or.inr (Or.inr (Or.inl (extD d q h k)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (extD d r h k)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (extD d q.symm h k))))
    · exact (d.adj.ne (h.trans k.symm)).elim
  have off (d : G.Dart) (h : ¬ triangle d) :
      d ≠ p ∧ d ≠ p.symm ∧ d ≠ q ∧ d ≠ q.symm ∧ d ≠ r ∧ d ≠ r.symm := by
    simpa only [triangle,not_or] using h
  have notTri (d : G.Dart) (h : d.fst ∈ X ∨ d.snd ∈ X) : ¬ triangle d := by
    intro hd
    rcases hd with hd | hd | hd | hd | hd | hd
    all_goals subst d
    all_goals first | exact h.elim outU outV | exact h.elim outV outU |
      exact h.elim outV outW | exact h.elim outW outV | exact h.elim outW outU |
      exact h.elim outU outW
  have ordinary (d : G.Dart) (h : ¬ triangle d) : α₃ d = d.symm := by
    obtain ⟨hp,hps,hq,hqs,hr,hrs⟩ := off d h
    simp [α₃,swap_apply_of_ne_of_ne hr hrs,a₂ d hp hps hq hqs]
  have unrotated (d : G.Dart) (h : ¬ triangle d) : σ₃ d = σ₀ d := by
    obtain ⟨hp,hps,hq,hqs,hr,hrs⟩ := off d h
    simp [σ₃,σ₂,σ₁,swap_apply_of_ne_of_ne hr hrs,swap_apply_of_ne_of_ne hq hqs,
      swap_apply_of_ne_of_ne hp hps]
  have sameTail (d e : G.Dart) (hd : d.fst ∈ X) (he : d.fst = e.fst) : C d e :=
    compSetoid_of_sameCycle_left (sameCycle_of_agree (fun z : G.Dart => z.fst) σ₀tail
      (fun z hz => unrotated z (notTri z (Or.inl (hz.symm ▸ hd)))) rfl
      (M.isRotationSystem.sameCycle d e he))
  have together (d e : G.Dart) (hd : d.fst ∈ X) (he : e.fst ∈ X) : C d e := by
    have all (x y : V) (h : RIn G X x y) :
        ∀ d e : G.Dart, d.fst ∈ X → d.fst = x → e.fst = y → C d e := by
      induction h with
      | refl => exact fun d e hd xEq yEq => sameTail d e hd (xEq.trans yEq.symm)
      | @tail a b _ edge ih =>
        intro d e hd de ee
        let hit : G.Dart := ⟨(a,b),edge.1⟩
        have h₁ := ih d hit hd de rfl
        have h₂ : C hit hit.symm := by
          have k := compSetoid_right σ₃ α₃ hit
          rwa [ordinary hit (notTri hit (Or.inl edge.2.1))] at k
        exact C.trans h₁ (C.trans h₂ (sameTail hit.symm e edge.2.2 ee.symm))
    exact all _ _ (conn.2 _ hd _ he) d e hd rfl rfl
  have inExterior (d : G.Dart) (h : ¬ triangle d) : ∃ e : G.Dart, e.fst ∈ X ∧ C d e := by
    rcases cover' d with inner | ext
    · rcases cover d inner with j | ext
      · exact (h (triangleEnds d inner j)).elim
      · have k := compSetoid_right σ₃ α₃ d
        rw [ordinary d h] at k
        exact ⟨d.symm,ext,k⟩
    · exact ⟨d,ext,C.refl _⟩
  have pure : (∀ d, C r d → triangle d) ∨ (∀ d, C r.symm d → triangle d) := by
    by_cases h : ∀ d, C r d → triangle d
    · exact Or.inl h
    · push Not at h
      obtain ⟨d,rd,nd⟩ := h
      obtain ⟨e,he,de⟩ := inExterior d nd
      right
      intro f rf
      by_contra nf
      obtain ⟨g,hg,fg⟩ := inExterior f nf
      exact separated (C.trans rd (C.trans de
        (C.trans (together e g he hg) (C.symm (C.trans rf fg)))))
  have advance (d : G.Dart) : C d (M.facePerm d) := by
    rw [← face,Perm.mul_apply]
    exact C.trans (compSetoid_right _ _ _) (compSetoid_left _ _ _)
  have forward (d : G.Dart) : (M.facePerm d).fst = d.snd := by
    rw [PlaneMap.facePerm_apply,M.isRotationSystem.fst_apply]
    rfl
  have noReverse {d e : G.Dart} (same : d.snd = e.fst) (different : d.symm ≠ e)
      (bad : M.facePerm d = d.symm) : False := by
    have cycle := M.isRotationSystem.sameCycle d.symm e same
    have fixed : M.rot d.symm = d.symm := bad
    exact different (cycle.eq_of_left fixed)
  have nextR (h : triangle (M.facePerm r)) : M.facePerm r = p := by
    have e := forward r
    change (M.facePerm r).fst = u at e
    rcases h with h | h | h | h | h | h
    all_goals rw [h] at e
    · exact h
    · exact (nuv e.symm).elim
    · exact (nuv e.symm).elim
    · exact (nwu e).elim
    · exact (nwu e).elim
    · exact (noReverse rfl rsp h).elim
  have nextP (h : triangle (M.facePerm p)) : M.facePerm p = q := by
    have e := forward p
    change (M.facePerm p).fst = v at e
    rcases h with h | h | h | h | h | h
    all_goals rw [h] at e
    · exact (nuv e).elim
    · exact (noReverse rfl qps.symm h).elim
    · exact h
    · exact (nvw e.symm).elim
    · exact (nvw e.symm).elim
    · exact (nuv e).elim
  have nextQ (h : triangle (M.facePerm q)) : M.facePerm q = r := by
    have e := forward q
    change (M.facePerm q).fst = w at e
    rcases h with h | h | h | h | h | h
    all_goals rw [h] at e
    · exact (nwu e.symm).elim
    · exact (nvw e).elim
    · exact (nvw e).elim
    · exact (noReverse rfl rqs.symm h).elim
    · exact h
    · exact (nwu e.symm).elim
  have nextRS (h : triangle (M.facePerm r.symm)) : M.facePerm r.symm = q.symm := by
    have e := forward r.symm
    change (M.facePerm r.symm).fst = w at e
    rcases h with h | h | h | h | h | h
    all_goals rw [h] at e
    · exact (nwu e.symm).elim
    · exact (nvw e).elim
    · exact (nvw e).elim
    · exact h
    · exact (noReverse (d := r.symm) (e := q.symm) rfl (by simpa using rqs) (by simpa using h)).elim
    · exact (nwu e.symm).elim
  have nextQS (h : triangle (M.facePerm q.symm)) : M.facePerm q.symm = p.symm := by
    have e := forward q.symm
    change (M.facePerm q.symm).fst = v at e
    rcases h with h | h | h | h | h | h
    all_goals rw [h] at e
    · exact (nuv e).elim
    · exact h
    · exact (noReverse (d := q.symm) (e := p.symm) rfl (by simpa using qps) (by simpa using h)).elim
    · exact (nvw e.symm).elim
    · exact (nvw e.symm).elim
    · exact (nuv e).elim
  have nextPS (h : triangle (M.facePerm p.symm)) : M.facePerm p.symm = r.symm := by
    have e := forward p.symm
    change (M.facePerm p.symm).fst = u at e
    rcases h with h | h | h | h | h | h
    all_goals rw [h] at e
    · exact (noReverse (d := p.symm) (e := r.symm) rfl (by simpa using rsp.symm) (by simpa using h)).elim
    · exact (nuv e.symm).elim
    · exact (nuv e.symm).elim
    · exact (nwu e).elim
    · exact (nwu e).elim
    · exact h
  rcases pure with h | h
  · have rp' := nextR (h _ (advance r))
    have stepP : C r (M.facePerm p) := C.trans (rp' ▸ advance r) (advance p)
    have pq' := nextP (h _ stepP)
    have stepQ : C r (M.facePerm q) := C.trans (pq' ▸ stepP) (advance q)
    exact Or.inl ⟨pq',nextQ (h _ stepQ),rp'⟩
  · have rq' := nextRS (h _ (advance r.symm))
    have stepQ : C r.symm (M.facePerm q.symm) := C.trans (rq' ▸ advance r.symm) (advance q.symm)
    have qp' := nextQS (h _ stepQ)
    have stepP : C r.symm (M.facePerm p.symm) := C.trans (qp' ▸ stepQ) (advance p.symm)
    exact Or.inr ⟨nextPS (h _ stepP),qp',rq'⟩

#print axioms triangle_facial_of_connected_exterior
end K5Audit.Local.ExternalWagner
