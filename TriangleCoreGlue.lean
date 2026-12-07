import WagnerAssembly
import CliqueSum

namespace K5Audit.Local

open Target SimpleGraph

/-- The remaining geometric triangle lemma can be restricted to two
pieces with connected exteriors. -/
def ConnectedTriangleGlue (P : BagPlanarity) : Prop :=
  ∀ {n : Nat} (A B : SimpleGraph (Fin n)) (left right : Fin n → Prop) (S : Finset (Fin n)),
    P A left → P B right → (∀ v, left v ∧ right v ↔ v ∈ S) →
    Triangle.Clique A.Adj S → Triangle.Clique B.Adj S → S.card = 3 →
    (A.induce {v | left v ∧ v ∉ S}).Connected →
    (B.induce {v | right v ∧ v ∉ S}).Connected →
    P (A ⊔ B) (fun v => left v ∨ right v)

def SmallCliqueGlue (P : BagPlanarity) : Prop :=
  ∀ {n : Nat} (A B : SimpleGraph (Fin n)) (left right : Fin n → Prop) (S : Finset (Fin n)),
    P A left → P B right → (∀ v, left v ∧ right v ↔ v ∈ S) →
    Triangle.Clique A.Adj S → Triangle.Clique B.Adj S → S.card ≤ 2 →
    P (A ⊔ B) (fun v => left v ∨ right v)

def HasSupport (P : BagPlanarity) : Prop :=
  ∀ {n : Nat} {A : SimpleGraph (Fin n)} {left : Fin n → Prop}, P A left →
    ∀ ⦃u v⦄, A.Adj u v → left u ∧ left v

private theorem inside_walk {n : Nat} {G : SimpleGraph (Fin n)}
    {X : Set (Fin n)} {S : Finset (Fin n)} (sub : ∀ v ∈ X, v ∈ S)
    {u v : X} (w : (G.induce X).Walk u v) : Triangle.WalkIn G.Adj S u.val v.val := by
  induction w using SimpleGraph.Walk.concatRec with
  | @Hnil u => exact .refl (sub _ u.property)
  | @Hconcat a b c w e ih => exact .tail ih e (sub _ c.property)

private theorem walk_on_subgraph {n : Nat} {G H : SimpleGraph (Fin n)}
    {S : Finset (Fin n)} {u v : Fin n} (h : G ≤ H) (w : Triangle.WalkIn G.Adj S u v) :
    Triangle.WalkIn H.Adj S u v := by
  induction w with
  | refl hm => exact .refl hm
  | tail _ e hm ih => exact .tail ih (h e) hm

private theorem start_mem {n : Nat} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {u v : Fin n} (w : Triangle.WalkIn G.Adj S u v) : u ∈ S := by
  induction w with
  | refl h => exact h
  | tail _ _ _ ih => exact ih

private theorem comp_bridge {n : Nat} (A : SimpleGraph (Fin n)) (L : Fin n → Prop)
    (S : Finset (Fin n)) (support : ∀ ⦃u v⦄, A.Adj u v → L u ∧ L v)
    (c : (A.induce {v | L v ∧ v ∉ S}).ConnectedComponent)
    (full : ∀ a ∈ S, ∃ v : {v // L v ∧ v ∉ S}, v ∈ c.supp ∧ A.Adj a v.val) :
    ∃ C : Finset (Fin n), Triangle.FullBridge A.Adj S C ∧
      ∀ v, v ∈ C ↔ ∃ z : {v // L v ∧ v ∉ S}, z ∈ c.supp ∧ z.val = v := by
  classical
  let C := Finset.univ.filter (fun v => ∃ z : {v // L v ∧ v ∉ S}, z ∈ c.supp ∧ z.val = v)
  have mem (v) : v ∈ C ↔ ∃ z : {v // L v ∧ v ∉ S}, z ∈ c.supp ∧ z.val = v := by simp [C]
  refine ⟨C,?_,mem⟩
  constructor
  · obtain ⟨⟨z,hz⟩⟩ := c.connected_induce_supp.nonempty
    exact ⟨z.val,(mem _).mpr ⟨z,hz,rfl⟩⟩
  · intro v hv
    obtain ⟨z,_,rfl⟩ := (mem _).mp hv
    exact z.property.2
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := (mem _).mp ha
    obtain ⟨y,hy,rfl⟩ := (mem _).mp hb
    obtain ⟨w⟩ := c.connected_induce_supp ⟨x,hx⟩ ⟨y,hy⟩
    let incl : ((A.induce {v | L v ∧ v ∉ S}).induce c.supp) →g
        A.induce {v | v ∈ C} :=
      ⟨fun z => ⟨z.val.val,(mem _).mpr ⟨z.val,z.property,rfl⟩⟩,fun e => e⟩
    exact inside_walk (fun _ h => h) (w.map incl)
  · intro a ha b hb e
    obtain ⟨x,hx,rfl⟩ := (mem _).mp ha
    let y : {v // L v ∧ v ∉ S} := ⟨b,(support e).2,hb⟩
    have edge : (A.induce {v | L v ∧ v ∉ S}).Adj x y := e
    exact (mem _).mpr ⟨y,(ConnectedComponent.connectedComponentMk_eq_of_adj edge).symm.trans hx,rfl⟩
  · intro a ha
    obtain ⟨x,hx,e⟩ := full a ha
    exact ⟨x.val,(mem _).mpr ⟨x,hx,rfl⟩,e⟩

private theorem pick_partial {n : Nat} (A : SimpleGraph (Fin n)) (L : Fin n → Prop)
    (S : Finset (Fin n)) (support : ∀ ⦃u v⦄, A.Adj u v → L u ∧ L v)
    (nonempty : Nonempty {v // L v ∧ v ∉ S})
    (disconnect : ¬ (A.induce {v | L v ∧ v ∉ S}).Connected)
    (noTwo : ¬ HasTwoFullBridges A S) :
    ∃ c : (A.induce {v | L v ∧ v ∉ S}).ConnectedComponent,
      ∃ a ∈ S, ∀ v : {v // L v ∧ v ∉ S}, v ∈ c.supp → ¬ A.Adj a v.val := by
  classical
  by_contra! all
  let J := A.induce {v | L v ∧ v ∉ S}
  letI := nonempty
  have notPre : ¬ J.Preconnected := fun h => disconnect (@SimpleGraph.Connected.mk _ _ h nonempty)
  obtain ⟨x,y,unreachable⟩ := not_forall.mp notPre |>.imp (fun x hx => not_forall.mp hx)
  let a := J.connectedComponentMk x
  let b := J.connectedComponentMk y
  have ne : a ≠ b := fun e => unreachable (ConnectedComponent.exact e)
  obtain ⟨X,hX,memX⟩ := comp_bridge A L S @support a (all a)
  obtain ⟨Y,hY,memY⟩ := comp_bridge A L S @support b (all b)
  apply noTwo
  refine ⟨X,Y,hX,hY,?_⟩
  intro v hx hy
  obtain ⟨p,pa,rfl⟩ := (memX _).mp hx
  obtain ⟨q,qb,eq⟩ := (memY _).mp hy
  have same : q = p := Subtype.ext eq
  exact ne (pa.symm.trans (same ▸ qb))

private theorem inherit_noTwo {n : Nat} {A : SimpleGraph (Fin n)} {L : Fin n → Prop}
    {S C : Finset (Fin n)}
    (support : ∀ ⦃u v⦄, A.Adj u v → L u ∧ L v)
    (closed : ∀ x ∈ C, ∀ y, y ∉ S → A.Adj x y → y ∈ C)
    (hs : S.Nonempty) (noTwo : ¬ HasTwoFullBridges A S) :
    ¬ HasTwoFullBridges (Side A (fun v => L v ∧ v ∉ C)) S := by
  intro set
  obtain ⟨X,Y,hX,hY,disjoint⟩ := set
  let M := Side A (fun v => L v ∧ v ∉ C)
  have lift {D : Finset (Fin n)} (h : Triangle.FullBridge M.Adj S D) (s : S.Nonempty) :
      Triangle.FullBridge A.Adj S D := by
    obtain ⟨a,ha⟩ := s
    obtain ⟨b,hb,e⟩ := h.full a ha
    have exterior : ∀ x ∈ D, x ∉ C := by
      intro x hx
      have w := h.connected b hb x hx
      have liftMem {y z : Fin n} (w : Triangle.WalkIn M.Adj D y z) (hy : y ∉ C) : z ∉ C := by
        induction w with
        | refl => exact hy
        | tail _ e _ _ => exact e.2.2.2
      exact liftMem w e.2.2.2
    refine ⟨h.nonempty,h.avoids,?_,?_,?_⟩
    · intro x xD y yD
      exact walk_on_subgraph (fun {_ _} (edge : M.Adj _ _) => edge.1) (h.connected x xD y yD)
    · intro x xD y hy xy
      have yout : y ∉ C := fun hc => exterior x xD (closed y hc x (h.avoids x xD) (A.symm xy))
      exact h.closed x xD y hy ⟨xy,⟨(support xy).1,exterior x xD⟩,⟨(support xy).2,yout⟩⟩
    · intro x hx
      obtain ⟨y,hy,edge⟩ := h.full x hx
      exact ⟨y,hy,edge.1⟩
  exact noTwo ⟨X,Y,lift hX hs,lift hY hs,disjoint⟩

theorem triangle_glue_of_connected {P : BagPlanarity}
    (hereditary : PlanarityRestriction P) (supported : HasSupport P)
    (small : SmallCliqueGlue P) (core : ConnectedTriangleGlue P)
    {n : Nat} (A B : SimpleGraph (Fin n)) (L R : Fin n → Prop) (S : Finset (Fin n))
    (left : P A L) (right : P B R) (seam : ∀ v, L v ∧ R v ↔ v ∈ S)
    (aClique : Triangle.Clique A.Adj S) (bClique : Triangle.Clique B.Adj S)
    (three : S.card = 3) (rightConn : (B.induce {v | R v ∧ v ∉ S}).Connected)
    (noTwo : ¬ HasTwoFullBridges A S) :
    P (A ⊔ B) (fun v => L v ∨ R v) := by
  classical
  let size (L : Fin n → Prop) := (Finset.univ.filter L).card
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  have solve (k : Nat) (A : SimpleGraph (Fin n)) (L : Fin n → Prop)
      (hk : size L = k) (left : P A L) (seam : ∀ v, L v ∧ R v ↔ v ∈ S)
      (aClique : Triangle.Clique A.Adj S) (noTwo : ¬ HasTwoFullBridges A S) :
      P (A ⊔ B) (fun v => L v ∨ R v) := by
    induction k using Nat.strong_induction_on generalizing A L with
    | h k ih =>
      have sup {u v} (e : A.Adj u v) := supported left e
      by_cases connected : (A.induce {v | L v ∧ v ∉ S}).Connected
      · exact core A B L R S left right seam aClique bClique three connected rightConn
      by_cases existsOutside : Nonempty {v // L v ∧ v ∉ S}
      · obtain ⟨c,b,hb,missing⟩ := pick_partial A L S @sup existsOutside connected noTwo
        let C := Finset.univ.filter (fun v => ∃ x : {v // L v ∧ v ∉ S}, x ∈ c.supp ∧ x.val = v)
        have memC (v) : v ∈ C ↔ ∃ x : {v // L v ∧ v ∉ S}, x ∈ c.supp ∧ x.val = v := by simp [C]
        have Csub {x} (hx : x ∈ C) : L x ∧ x ∉ S := by
          obtain ⟨u,_,rfl⟩ := (memC _).mp hx
          exact u.property
        have cn : C.Nonempty := by
          obtain ⟨⟨x,hx⟩⟩ := c.connected_induce_supp.nonempty
          exact ⟨x.val,(memC _).mpr ⟨x,hx,rfl⟩⟩
        have closed (x) (hx : x ∈ C) (y) (ys : y ∉ S) (xy : A.Adj x y) : y ∈ C := by
          obtain ⟨u,hu,rfl⟩ := (memC _).mp hx
          let v : {v // L v ∧ v ∉ S} := ⟨y,(sup xy).2,ys⟩
          have e : (A.induce {v | L v ∧ v ∉ S}).Adj u v := xy
          exact (memC y).mpr ⟨v,(ConnectedComponent.connectedComponentMk_eq_of_adj e).symm.trans hu,rfl⟩
        let N := S.filter (fun s => ∃ v ∈ C, A.Adj s v)
        have nsub : N ⊆ S := Finset.filter_subset _ _
        have absent : b ∉ N := by
          intro h
          obtain ⟨v,hv,e⟩ := (Finset.mem_filter.mp h).2
          obtain ⟨z,hz,rfl⟩ := (memC v).mp hv
          exact missing z hz e
        have nsmall : N.card ≤ 2 := by
          have lt : N.card < S.card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨nsub,fun eq => absent (eq.symm ▸ hb)⟩)
          omega
        let L₀ (v : Fin n) := L v ∧ v ∉ C
        letI : DecidablePred L₀ := fun v => Classical.propDecidable (L₀ v)
        let L₁ (v : Fin n) := v ∈ C ∨ v ∈ N
        let A₀ := Side A L₀
        let A₁ := Side A L₁
        have s0 {v} (h : v ∈ S) : L₀ v := ⟨((seam v).mpr h).1,fun hc => (Csub hc).2 h⟩
        have inLeft {v} (h : L₁ v) : L v := h.elim (fun hc => (Csub hc).1) (fun hn => (s0 (nsub hn)).1)
        have seam₀ (v) : L₀ v ∧ R v ↔ v ∈ S :=
          ⟨fun h => (seam v).mp ⟨h.1.1,h.2⟩,fun h => ⟨s0 h,((seam v).mpr h).2⟩⟩
        have clique₀ : Triangle.Clique A₀.Adj S :=
          fun u hu v hv ne => ⟨aClique u hu v hv ne,s0 hu,s0 hv⟩
        have fewer : size L₀ < k := by
          rw [← hk]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
          · intro x hx
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1⟩
          · obtain ⟨x,hx⟩ := cn
            intro eq
            have mem : x ∈ Finset.univ.filter L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Csub hx).1⟩
            exact (Finset.mem_filter.mp (eq.symm ▸ mem)).2.2 hx
        have peeled : P (A₀ ⊔ B) (fun v => L₀ v ∨ R v) :=
          ih _ fewer A₀ L₀ rfl
            (hereditary _ _ _ _ (fun {_ _} e => e.1) (fun _ h => h.1) (fun {_ _} e => e.2) left)
            seam₀ clique₀ (inherit_noTwo @sup closed hs noTwo)
        have planarChunk : P A₁ L₁ :=
          hereditary _ _ _ _ (fun {_ _} e => e.1) (fun _ h => inLeft h) (fun {_ _} e => e.2) left
        have seam₁ (v) : (L₀ v ∨ R v) ∧ L₁ v ↔ v ∈ N := by
          refine ⟨?_,fun h => ⟨Or.inl (s0 (nsub h)),Or.inr h⟩⟩
          rintro ⟨stay,inside | border⟩
          · rcases stay with lo | ri
            · exact (lo.2 inside).elim
            · exact ((Csub inside).2 ((seam v).mp ⟨(Csub inside).1,ri⟩)).elim
          · exact border
        have cp₀ : Triangle.Clique (A₀ ⊔ B).Adj N :=
          fun u hu v hv ne => Or.inl (clique₀ u (nsub hu) v (nsub hv) ne)
        have cp₁ : Triangle.Clique A₁.Adj N :=
          fun u hu v hv ne => ⟨aClique u (nsub hu) v (nsub hv) ne,Or.inr hu,Or.inr hv⟩
        have combined := small (A₀ ⊔ B) A₁ _ L₁ N peeled planarChunk seam₁ cp₀ cp₁ nsmall
        apply hereditary _ _ _ _ ?_ ?_ ?_ combined
        · intro x y edge
          rcases edge with e | e
          · by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
            · exact Or.inr ⟨e,Or.inl hx,Or.inl hy⟩
            · have ys : y ∈ S := by
                by_cases seamMem : y ∈ S
                · exact seamMem
                · exact (hy (closed x hx y seamMem e)).elim
              exact Or.inr ⟨e,Or.inl hx,Or.inr (Finset.mem_filter.mpr ⟨ys,x,hx,A.symm e⟩)⟩
            · have xs : x ∈ S := by
                by_cases seamMem : x ∈ S
                · exact seamMem
                · exact (hx (closed y hy x seamMem (A.symm e))).elim
              exact Or.inr ⟨e,Or.inr (Finset.mem_filter.mpr ⟨xs,y,hy,e⟩),Or.inl hy⟩
            · exact Or.inl (Or.inl ⟨e,⟨(sup e).1,hx⟩,⟨(sup e).2,hy⟩⟩)
          · exact Or.inl (Or.inr e)
        · intro v hv
          rcases hv with lv | rv
          · by_cases h : v ∈ C
            · exact Or.inr (Or.inl h)
            · exact Or.inl (Or.inl ⟨lv,h⟩)
          · exact Or.inl (Or.inr rv)
        · intro u v e
          exact e.elim (fun el => ⟨Or.inl (sup el).1,Or.inl (sup el).2⟩)
            (fun er => ⟨Or.inr (supported right er).1,Or.inr (supported right er).2⟩)
      · have inS (v) (h : L v) : v ∈ S := by
          by_cases hS : v ∈ S
          · exact hS
          · exact (existsOutside ⟨⟨v,h,hS⟩⟩).elim
        apply hereditary _ _ _ _ ?_ ?_ ?_ right
        · intro u v e
          exact e.elim (fun el => bClique u (inS u (sup el).1) v (inS v (sup el).2)
            (A.ne_of_adj el)) id
        · intro v h
          exact h.elim (fun lv => ((seam v).mpr (inS v lv)).2) id
        · intro u v e
          exact e.elim (fun el => ⟨Or.inl (sup el).1,Or.inl (sup el).2⟩)
            (fun er => ⟨Or.inr (supported right er).1,Or.inr (supported right er).2⟩)
  exact solve (size L) A L rfl left seam aClique noTwo

#print axioms triangle_glue_of_connected
end K5Audit.Local
