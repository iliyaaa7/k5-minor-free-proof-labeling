import LinkRealization

namespace K5Audit.Local
open SimpleGraph

/-- Rooted bags with nonempty margins. Identifiers play no role in the
construction of their routing graphs. -/
structure ForestBags {n : Nat} {T : Type} (G : SimpleGraph (Fin n)) where
  parent : T → T
  depth : T → Nat
  kind : T → Kind
  home : Fin n → T
  root : Fin n → T
  adhesion : T → Finset (Fin n)
  depth_step : ∀ t, depth t ≠ 0 → depth (parent t) + 1 = depth t
  leaders : ∀ t, ∃ v, home v = t
  root_depth : ∀ v, depth (root v) = 0
  root_agree : ∀ ⦃v u⦄, G.Adj v u → root v = root u
  home_root : ∀ t v, home v = t → depth t = 0 → root v = t
  root_walk : ∀ t x y, root x = t → root y = t →
    ∃ p : G.Walk x y, ∀ w ∈ p.support, root w = t
  adhesion_empty : ∀ t, adhesion t = ∅ ↔ depth t = 0
  adhesion_size : ∀ t, (adhesion t).card ≤ 3
  parent_bag : ∀ t v, v ∈ adhesion t → home v = parent t ∨ v ∈ adhesion (parent t)
  coverage : ∀ ⦃v u⦄, G.Adj v u →
    home v = home u ∨ u ∈ adhesion (home v) ∨ v ∈ adhesion (home u)

namespace ForestBags
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : ForestBags (T := T) G)

def bag (t : T) (v : Fin n) : Prop := D.home v = t ∨ v ∈ D.adhesion t

def torso (t : T) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ D.bag t u ∧ D.bag t v ∧
    (G.Adj u v ∨ (u ∈ D.adhesion t ∧ v ∈ D.adhesion t) ∨
      ∃ c, D.depth c ≠ 0 ∧ D.parent c = t ∧ u ∈ D.adhesion c ∧ v ∈ D.adhesion c)
  symm := by
    rintro u v ⟨ne,bu,bv,e⟩
    refine ⟨ne.symm,bv,bu,?_⟩
    rcases e with edge | ⟨a,b⟩ | ⟨c,dep,par,a,b⟩
    · exact Or.inl (G.symm edge)
    · exact Or.inr (Or.inl ⟨b,a⟩)
    · exact Or.inr (Or.inr ⟨c,dep,par,b,a⟩)
  loopless := fun _ e => e.1 rfl

def proxy (t : T) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ D.bag t u ∧ D.bag t v ∧
    (G.Adj u v ∨ ∃ c, D.depth c ≠ 0 ∧ D.parent c = t ∧ (D.adhesion c).card = 2 ∧
      u ∈ D.adhesion c ∧ v ∈ D.adhesion c)
  symm := by
    rintro u v ⟨ne,bu,bv,e⟩
    refine ⟨ne.symm,bv,bu,?_⟩
    rcases e with edge | ⟨c,dep,par,card,a,b⟩
    · exact Or.inl (G.symm edge)
    · exact Or.inr ⟨c,dep,par,card,b,a⟩
  loopless := fun _ h => h.1 rfl

def linked (t : T) : Bool := decide ((D.adhesion t).card = 2)

private noncomputable def ends (t : T) : Fin n × Fin n := by
  classical
  by_cases h : (D.adhesion t).card = 2
  · exact ⟨Classical.choose (Finset.card_eq_two.mp h),
      Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h))⟩
  · exact ⟨Classical.choose (D.leaders t),Classical.choose (D.leaders t)⟩

def Exceptional (t : T) : Prop :=
  ∃ emb : Fin 8 ↪ Fin n,
    (∀ v, D.bag t v ↔ v ∈ Set.range emb) ∧
    ∀ i j, (D.torso t).Adj (emb i) (emb j) ↔ K5Audit.wagnerAdj i j = true

private theorem ends_pair (t : T) (h : D.linked t = true) :
    (D.ends t).1 ≠ (D.ends t).2 ∧ D.adhesion t = {(D.ends t).1,(D.ends t).2} := by
  classical
  have card : (D.adhesion t).card = 2 := by simpa [linked] using h
  unfold ends
  rw [dif_pos card]
  exact Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp card))

private theorem ends_equal (t : T) (h : D.linked t = false) :
    (D.ends t).1 = (D.ends t).2 := by
  classical
  have card : (D.adhesion t).card ≠ 2 := by simpa [linked] using h
  simp [ends,card]

private theorem depth_lt (t : T) : D.depth t < n := by
  classical
  have reach (m : Nat) (t : T) (bound : m ≤ D.depth t) :
      ∃ s, D.depth s = m := by
    have aux : ∀ k t, D.depth t ≤ k → m ≤ D.depth t → ∃ s, D.depth s = m := by
      intro k
      induction k with
      | zero =>
        intro c hc hm
        exact ⟨c,by omega⟩
      | succ k ih =>
        intro c hc hm
        by_cases eq : m = D.depth c
        · exact ⟨c,eq.symm⟩
        · have step := D.depth_step c (by omega)
          exact ih (D.parent c) (by omega) (by omega)
    exact aux _ t le_rfl bound
  let atDepth (i : Fin (D.depth t + 1)) :=
    Classical.choose (reach i.val t (by have := i.isLt; omega))
  have atLevel (i : Fin (D.depth t + 1)) : D.depth (atDepth i) = i.val :=
    Classical.choose_spec (reach i.val t (by have := i.isLt; omega))
  let f (i : Fin (D.depth t + 1)) := Classical.choose (D.leaders (atDepth i))
  have home (i : Fin (D.depth t + 1)) : D.home (f i) = atDepth i :=
    Classical.choose_spec (D.leaders (atDepth i))
  have unique : Function.Injective f := by
    intro i j e
    have eq := congrArg D.depth ((home i).symm.trans ((congrArg D.home e).trans (home j)))
    exact Fin.ext ((atLevel i).symm.trans (eq.trans (atLevel j)))
  have le := Fintype.card_le_of_injective f unique
  simpa using le

theorem earlier (t : T) (v : Fin n) (h : v ∈ D.adhesion t) :
    D.depth (D.home v) < D.depth t := by
  apply (K5Audit.adhesion_home_depth D.home (fun t v => v ∈ D.adhesion t) D.parent D.depth ?_ t v h).1
  intro c a mem
  have dep : D.depth c ≠ 0 := by
    intro zero
    simp [(D.adhesion_empty c).mpr zero] at mem
  have step := D.depth_step c dep
  exact ⟨by omega,D.parent_bag c a mem⟩

private theorem proxies_have_source (t : T) {u v : Fin n} (edge : (D.proxy t).Adj u v) :
    G.Adj u v ∨ ∃ c, D.parent c = t ∧ D.depth c ≠ 0 ∧ D.linked c = true ∧
      ((u = (D.ends c).1 ∧ v = (D.ends c).2) ∨ (u = (D.ends c).2 ∧ v = (D.ends c).1)) := by
  obtain ⟨ne,_,_,real | ⟨c,dep,par,card,a,b⟩⟩ := edge
  · exact Or.inl real
  · have link : D.linked c = true := by simp [linked,card]
    have spec := (D.ends_pair c link).2
    rw [spec] at a b
    simp only [Finset.mem_insert,Finset.mem_singleton] at a b
    refine Or.inr ⟨c,par,dep,link,?_⟩
    rcases a with a | a <;> rcases b with b | b
    · exact (ne (a.trans b.symm)).elim
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨a,b⟩
    · exact (ne (a.trans b.symm)).elim

private theorem child_card_two_of_wagner {t c : T} {u v : Fin n} (tW : D.Exceptional t)
    (par : D.parent c = t) (dep : D.depth c ≠ 0)
    (um : u ∈ D.adhesion c) (vm : v ∈ D.adhesion c) (ne : u ≠ v) :
    (D.adhesion c).card = 2 := by
  classical
  obtain ⟨f,bag,adj⟩ := tW
  have supported (a : Fin n) (am : a ∈ D.adhesion c) : D.bag t a :=
    par ▸ D.parent_bag c a am
  have touch (a b : Fin n) (am : a ∈ D.adhesion c) (bm : b ∈ D.adhesion c) (ne : a ≠ b) :
      (D.torso t).Adj a b :=
    ⟨ne,supported a am,supported b bm,Or.inr (Or.inr ⟨c,dep,par,am,bm⟩)⟩
  have triangle_free : ∀ x y z : Fin 8, K5Audit.wagnerAdj x y = true →
      K5Audit.wagnerAdj y z = true → K5Audit.wagnerAdj x z = false := by decide
  have pair : D.adhesion c = {u,v} := by
    ext w
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro wm
      by_contra outside
      have nu : u ≠ w := fun eq => outside (Or.inl eq.symm)
      have nv : v ≠ w := fun eq => outside (Or.inr eq.symm)
      obtain ⟨x,rfl⟩ := (bag u).mp (supported u um)
      obtain ⟨y,rfl⟩ := (bag v).mp (supported v vm)
      obtain ⟨z,rfl⟩ := (bag w).mp (supported w wm)
      have ab := (adj x y).mp (touch _ _ um vm ne)
      have bc := (adj y z).mp (touch _ _ vm wm nv)
      have ac := (adj x z).mp (touch _ _ um wm nu)
      simp [triangle_free x y z ab bc] at ac
    · rintro (rfl | rfl)
      · exact um
      · exact vm
  rw [pair]
  exact Finset.card_eq_two.mpr ⟨u,v,ne,rfl⟩

private theorem exceptional_walk_inputs (t : T) (tW : D.Exceptional t) (link : D.linked t = true) :
    ∃ (emb : Fin 8 ↪ Fin n) (x y : Fin 8),
      emb x = (D.ends t).1 ∧ emb y = (D.ends t).2 ∧ K5Audit.wagnerAdj x y = true ∧
      (∀ i, D.home (emb i) = t ∨ emb i ∈ D.adhesion t) ∧
      ∀ u v, K5Audit.wagnerAdj u v = true → s(u,v) ≠ s(x,y) →
        (D.proxy t).Adj (emb u) (emb v) := by
  classical
  obtain ⟨f,bag,adj⟩ := tW
  obtain ⟨ne,pair⟩ := D.ends_pair t link
  have first : (D.ends t).1 ∈ D.adhesion t := by simp [pair]
  have second : (D.ends t).2 ∈ D.adhesion t := by simp [pair]
  obtain ⟨x,ex⟩ := (bag _).mp (Or.inr first)
  obtain ⟨y,ey⟩ := (bag _).mp (Or.inr second)
  have edge : (D.torso t).Adj (f x) (f y) := by
    rw [ex,ey]
    exact ⟨ne,Or.inr first,Or.inr second,Or.inr (Or.inl ⟨first,second⟩)⟩
  refine ⟨f,x,y,ex,ey,(adj x y).mp edge,fun i => (bag (f i)).mpr ⟨i,rfl⟩,?_⟩
  intro i j good different
  obtain ⟨distinct,bi,bj,e⟩ := (adj i j).mpr good
  refine ⟨distinct,bi,bj,?_⟩
  rcases e with real | ⟨ti,tj⟩ | ⟨c,positive,pc,ci,cj⟩
  · exact Or.inl real
  · exfalso
    simp only [pair,Finset.mem_insert,Finset.mem_singleton] at ti tj
    rcases ti with ti | ti <;> rcases tj with tj | tj
    · exact distinct (ti.trans tj.symm)
    · exact different (Sym2.eq_iff.mpr (Or.inl ⟨f.injective (ti.trans ex.symm),f.injective (tj.trans ey.symm)⟩))
    · exact different (Sym2.eq_iff.mpr (Or.inr ⟨f.injective (ti.trans ey.symm),f.injective (tj.trans ex.symm)⟩))
    · exact distinct (ti.trans tj.symm)
  · exact Or.inr ⟨c,positive,pc,D.child_card_two_of_wagner ⟨f,bag,adj⟩ pc positive ci cj distinct,ci,cj⟩

/-- Construct the routing input from the two remaining normalized-graph
properties (margin connectivity and contact), and the torso types. -/
noncomputable def toLinkLayout
    (no_planar_link : ∀ t, D.depth t ≠ 0 → (D.adhesion t).card = 2 →
      D.kind (D.parent t) = .planar → D.kind t ≠ .planar)
    (wagner : ∀ t, D.kind t = .wagner → D.Exceptional t)
    (connected : ∀ t, ((D.proxy t).induce {v | D.home v = t}).Connected)
    (contact : ∀ t a, a ∈ D.adhesion t → ∃ v, D.home v = t ∧ (D.proxy t).Adj v a) :
    LinkLayout (T := T) G where
  parent := D.parent
  depth := D.depth
  kind := D.kind
  home := D.home
  root := D.root
  adhesion := D.adhesion
  linked := D.linked
  first := fun t => (D.ends t).1
  second := fun t => (D.ends t).2
  proxy := D.proxy
  depth_step := D.depth_step
  depth_bound := D.depth_lt
  no_planar_link := fun t h link => no_planar_link t h (by simpa [linked] using link)
  sources := fun t _ _ => D.proxies_have_source t
  boundary_contact := contact
  leaders := D.leaders
  root_depth := D.root_depth
  root_agree := @D.root_agree
  home_root := D.home_root
  root_walk := D.root_walk
  adhesion_empty := D.adhesion_empty
  adhesion_size := D.adhesion_size
  adhesion_earlier := D.earlier
  parent_bag := D.parent_bag
  coverage := @D.coverage
  linked_adhesion := fun t h => (D.ends_pair t h).2
  unlinked_ends := D.ends_equal
  margin_connected := connected
  exceptional := fun t w h => D.exceptional_walk_inputs t (wagner t w) h

#print axioms toLinkLayout
end ForestBags
end K5Audit.Local
