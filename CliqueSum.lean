import MainTarget

namespace K5Audit.Target
variable {n : Nat} {G : SimpleGraph (Fin n)}
abbrev Side (G : SimpleGraph (Fin n)) (L : Fin n → Prop) : SimpleGraph (Fin n) where
  Adj x y := G.Adj x y ∧ L x ∧ L y
  symm := by
    try constructor
    exact fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := by
    try constructor
    exact fun _ h => h.1.ne rfl

/-- Compress a walk onto L. While outside L, keep its last boundary vertex. -/
private theorem traceSide (L S : Fin n → Prop) [DecidablePred L]
    (border : ∀ x y, G.Adj x y → L x → ¬ L y → S x)
    (clique : ∀ x y, S x → S y → x ≠ y → G.Adj x y)
    {B : Finset (Fin n)} {a b : Fin n} (ha : L a) (p : InWalk G B a b) :
    ∃ z ∈ B, L z ∧ InWalk (Side G L) (B.filter L) a z ∧
      ((L b ∧ z = b) ∨ (¬ L b ∧ S z)) := by
  induction p with
  | refl hab => exact ⟨_, hab, ha, .refl (Finset.mem_filter.mpr ⟨hab,ha⟩), Or.inl ⟨ha,rfl⟩⟩
  | @tail y b _ e hb ih =>
    obtain ⟨z,hz,hl,w,hin | hout⟩ := ih
    · obtain ⟨hy,rfl⟩ := hin
      by_cases h : L b
      · exact ⟨b,hb,h,.tail w ⟨e,hl,h⟩ (Finset.mem_filter.mpr ⟨hb,h⟩),Or.inl ⟨h,rfl⟩⟩
      · exact ⟨_,hz,hl,w,Or.inr ⟨h,border _ _ e hy h⟩⟩
    · by_cases h : L b
      · have sb := border _ _ (e.symm) h hout.1
        by_cases eq : z = b
        · subst b
          exact ⟨_,hz,hl,w,Or.inl ⟨hl,rfl⟩⟩
        · exact ⟨b,hb,h,.tail w ⟨clique _ _ hout.2 sb eq,hl,h⟩
            (Finset.mem_filter.mpr ⟨hb,h⟩),Or.inl ⟨h,rfl⟩⟩
      · exact ⟨z,hz,hl,w,Or.inr ⟨h,hout.2⟩⟩

/-- Branch-set minors with any prescribed pattern of adjacencies. -/
def ContainsMinor {W : Type} (G : SimpleGraph (Fin n)) (H : SimpleGraph W) : Prop :=
  ∃ B : W → Finset (Fin n), (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, InWalk G (B i) x y) ∧
    (∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)

theorem contains_top_iff : ContainsMinor G (⊤ : SimpleGraph (Fin 5)) ↔ HasK5Minor G := by
  rfl

theorem restrictWalkMinor {W : Type} (H : SimpleGraph W) (L S : Fin n → Prop)
    (border : ∀ x y, G.Adj x y → L x → ¬ L y → S x)
    (clique : ∀ x y, S x → S y → x ≠ y → G.Adj x y)
    (B : W → Finset (Fin n))
    (hit : ∀ i, ∃ x ∈ B i, L x)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (conn : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, InWalk G (B i) x y)
    (adj : ∀ i j, H.Adj i j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y) :
    ContainsMinor (Side G L) H := by
  classical
  refine ⟨fun i => (B i).filter L, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨x,hx,hl⟩ := hit i
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,hl⟩⟩
  · intro i j ij
    exact (dis i j ij).mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  · intro i x hx y hy
    obtain ⟨hx,hl⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hr⟩ := Finset.mem_filter.mp hy
    obtain ⟨z,_,_,w,hi | ho⟩ := traceSide L S border clique hl (conn i x hx y hy)
    · exact hi.2 ▸ w
    · exact (ho.1 hr).elim
  · have boundary (i) (x) (hx : x ∈ B i) (out : ¬ L x) :
        ∃ z ∈ B i, L z ∧ S z := by
      obtain ⟨a,ha,hl⟩ := hit i
      obtain ⟨z,hz,hlz,_,hi | ho⟩ := traceSide L S border clique hl (conn i a ha x hx)
      · exact (out hi.1).elim
      · exact ⟨z,hz,hlz,ho.2⟩
    intro i j ij
    obtain ⟨x,hx,y,hy,e⟩ := adj i j ij
    by_cases both : L x ∧ L y
    · exact ⟨x,Finset.mem_filter.mpr ⟨hx,both.1⟩,y,Finset.mem_filter.mpr ⟨hy,both.2⟩,e,both⟩
    have liftEnd (k) (a b) (ha : a ∈ B k) (ab : G.Adj a b) (h : ¬ (L a ∧ L b)) :
        ∃ z ∈ B k, L z ∧ S z := by
      by_cases la : L a
      · exact ⟨a,ha,la,border _ _ ab la (fun lb => h ⟨la,lb⟩)⟩
      · exact boundary k a ha la
    obtain ⟨a,ha,la,sa⟩ := liftEnd i x y hx e both
    obtain ⟨b,hb,lb,sb⟩ := liftEnd j y x hy (e.symm) (fun h => both h.symm)
    have ne : a ≠ b := fun eq => Finset.disjoint_left.mp (dis i j (H.ne_of_adj ij)) ha (eq ▸ hb)
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,la⟩,b,Finset.mem_filter.mpr ⟨hb,lb⟩,
      clique _ _ sa sb ne,la,lb⟩

/-- Every K5 model in a union glued along a clique localizes to one side.
    The two side graphs retain isolated vertices outside their side. -/
theorem cliqueSum_localizes (L R : Fin n → Prop)
    (edges : ∀ x y, G.Adj x y → (L x ∧ L y) ∨ (R x ∧ R y))
    (clique : ∀ x y, (L x ∧ R x) → (L y ∧ R y) → x ≠ y → G.Adj x y)
    (model : HasK5Minor G) : HasK5Minor (Side G L) ∨ HasK5Minor (Side G R) := by
  classical
  obtain ⟨B,_,dis,conn,adj⟩ := model
  by_cases left : ∀ i, ∃ x ∈ B i, L x
  · exact Or.inl (restrictWalkMinor (⊤ : SimpleGraph (Fin 5)) L (fun v => L v ∧ R v)
      (fun x y e lx ny => ⟨lx, ((edges x y e).resolve_left (fun h => ny h.2)).1⟩)
      clique B left dis conn adj)
  · push_neg at left
    obtain ⟨i,hi⟩ := left
    have right : ∀ j, ∃ y ∈ B j, R y := by
      intro j
      by_cases eq : i = j
      · subst j
        let k : Fin 5 := if i = 0 then 1 else 0
        have ne : i ≠ k := by dsimp [k]; split <;> omega
        obtain ⟨x,hx,y,_,e⟩ := adj i k ne
        exact ⟨x,hx,((edges x y e).resolve_left (fun h => hi x hx h.1)).1⟩
      · obtain ⟨x,hx,y,hy,e⟩ := adj i j eq
        exact ⟨y,hy,((edges x y e).resolve_left (fun h => hi x hx h.1)).2⟩
    exact Or.inr (restrictWalkMinor (⊤ : SimpleGraph (Fin 5)) R (fun v => L v ∧ R v)
      (fun x y e rx ny => ⟨((edges x y e).resolve_right (fun h => ny h.2)).1,rx⟩)
      clique B right dis conn adj)

/-- A finite binary gluing certificate over a fixed ambient vertex type. -/
inductive GluingProof {n : Nat} : SimpleGraph (Fin n) → Prop where
  | leaf {G : SimpleGraph (Fin n)} : (¬ HasK5Minor G) → GluingProof G
  | join {G : SimpleGraph (Fin n)} (L R : Fin n → Prop)
      (edges : ∀ x y, G.Adj x y → (L x ∧ L y) ∨ (R x ∧ R y))
      (clique : ∀ x y, (L x ∧ R x) → (L y ∧ R y) → x ≠ y → G.Adj x y) :
      GluingProof (Side G L) → GluingProof (Side G R) → GluingProof G

theorem gluing_sound (p : GluingProof G) : ¬ HasK5Minor G := by
  induction p with
  | leaf h => exact h
  | join L R edges clique _ _ ihL ihR =>
    intro model
    exact (cliqueSum_localizes L R edges clique model).elim ihL ihR

theorem subgraphWalkMinor {W : Type} (J : SimpleGraph W) {H : SimpleGraph (Fin n)}
    (incl : ∀ x y, G.Adj x y → H.Adj x y) (model : ContainsMinor G J) :
    ContainsMinor H J := by
  obtain ⟨B,ne,dis,conn,adj⟩ := model
  refine ⟨B,ne,dis,?_,?_⟩
  · intro i x hx y hy
    have walk := conn i x hx y hy
    clear hy
    induction walk with
    | refl h => exact .refl h
    | tail _ e h ih => exact .tail ih (incl _ _ e) h
  · intro i j ij
    obtain ⟨x,hx,y,hy,e⟩ := adj i j ij
    exact ⟨x,hx,y,hy,incl _ _ e⟩

theorem subgraph_model {H : SimpleGraph (Fin n)}
    (incl : ∀ x y, G.Adj x y → H.Adj x y) (model : HasK5Minor G) :
    HasK5Minor H :=
  subgraphWalkMinor (⊤ : SimpleGraph (Fin 5)) incl model

/-- The real input can omit any of the virtual torso edges. -/
theorem subgraph_of_gluing_free {H : SimpleGraph (Fin n)}
    (incl : ∀ x y, G.Adj x y → H.Adj x y) (p : GluingProof H) :
    ¬ HasK5Minor G :=
  fun model => gluing_sound p (subgraph_model incl model)

#print axioms subgraph_of_gluing_free
#print axioms cliqueSum_localizes
end K5Audit.Target
