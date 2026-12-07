import NormalizedProxy

namespace K5Audit.Local
open SimpleGraph

/-- The cone partition, separator property and sanity of an already
normalized decomposition. No torso reachability is assumed here. -/
structure SaneCones {n : Nat} {T : Type} {G : SimpleGraph (Fin n)}
    (D : ForestBags (T := T) G) where
  cone : T → Set (Fin n)
  margin : ∀ t v, D.home v = t → v ∈ cone t
  partition : ∀ t v, v ∈ cone t → D.home v = t ∨
    ∃ c, D.depth c ≠ 0 ∧ D.parent c = t ∧ v ∈ cone c
  child_subset : ∀ c, D.depth c ≠ 0 → cone c ⊆ cone (D.parent c)
  child_not_margin : ∀ c, D.depth c ≠ 0 → ∀ v ∈ cone c, D.home v ≠ D.parent c
  child_unique : ∀ c d, D.depth c ≠ 0 → D.depth d ≠ 0 → D.parent c = D.parent d →
    ∀ v, v ∈ cone c → v ∈ cone d → c = d
  adhesion_outside : ∀ t v, v ∈ D.adhesion t → v ∉ cone t
  separation : ∀ t ⦃v u⦄, v ∈ cone t → u ∉ cone t → G.Adj v u → u ∈ D.adhesion t
  sane_connected : ∀ t, (G.induce (cone t)).Connected
  sane_contact : ∀ t a, a ∈ D.adhesion t → ∃ v ∈ cone t, G.Adj v a

private theorem crosses_cut {V : Type} {H : SimpleGraph V} {x y : V} (w : H.Walk x y) (S : Set V)
    (inside : x ∈ S) (outside : y ∉ S) : ∃ u ∈ S, ∃ v ∉ S, H.Adj u v := by
  classical
  induction w with
  | nil => exact (outside inside).elim
  | @cons a b c edge tail ih =>
    by_cases mem : b ∈ S
    · exact ih mem outside
    · exact ⟨a,inside,b,mem,edge⟩

namespace SaneCones
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} {D : ForestBags (T := T) G}
variable (C : SaneCones D)
include C

private theorem home_of_boundary_in_parent {c : T} {v : Fin n}
    (vm : v ∈ D.adhesion c) (inside : v ∈ C.cone (D.parent c)) : D.home v = D.parent c :=
  (D.parent_bag c v vm).resolve_right (fun h => C.adhesion_outside _ v h inside)

theorem child_attach (c : T) (dep : D.depth c ≠ 0) :
    ∃ m ∈ D.adhesion c, D.home m = D.parent c := by
  obtain ⟨⟨u,um⟩⟩ := (C.sane_connected c).nonempty
  obtain ⟨v,home⟩ := D.leaders (D.parent c)
  let start : C.cone (D.parent c) := ⟨u,C.child_subset c dep um⟩
  let stop : C.cone (D.parent c) := ⟨v,C.margin _ _ home⟩
  obtain ⟨w⟩ := (C.sane_connected (D.parent c)) start stop
  have outside : v ∉ C.cone c := fun m => C.child_not_margin c dep v m home
  obtain ⟨x,hx,y,hy,e⟩ := crosses_cut w {z | z.val ∈ C.cone c} um outside
  have yadh := C.separation c hx hy e
  exact ⟨y.val,yadh,C.home_of_boundary_in_parent yadh y.property⟩

private noncomputable def anchor (c : T) (dep : D.depth c ≠ 0) : Fin n :=
  Classical.choose (C.child_attach c dep)

private theorem anchor_mem (c : T) (dep : D.depth c ≠ 0) :
    C.anchor c dep ∈ D.adhesion c ∧ D.home (C.anchor c dep) = D.parent c :=
  Classical.choose_spec (C.child_attach c dep)

private noncomputable def project (t : T) (x : C.cone t) : {v // D.home v = t} := by
  classical
  by_cases h : D.home x.val = t
  · exact ⟨x.val,h⟩
  · have split := (C.partition t x.val x.property).resolve_left h
    let c := Classical.choose split
    have spec := Classical.choose_spec split
    exact ⟨C.anchor c spec.1,(C.anchor_mem c spec.1).2.trans spec.2.1⟩

private theorem project_margin {t : T} (x : C.cone t) (h : D.home x.val = t) :
    (C.project t x).val = x.val := by
  classical
  simp [project,h]

private theorem project_child {t c : T} (x : C.cone t) (dep : D.depth c ≠ 0)
    (par : D.parent c = t) (mem : x.val ∈ C.cone c) :
    (C.project t x).val = C.anchor c dep := by
  classical
  have notM : D.home x.val ≠ t := fun eq => C.child_not_margin c dep x.val mem (par ▸ eq)
  unfold project
  rw [dif_neg notM]
  let split := (C.partition t x.val x.property).resolve_left notM
  let d := Classical.choose split
  have spec := Classical.choose_spec split
  have eq : d = c := C.child_unique _ _ spec.1 dep (spec.2.1.trans par.symm) _ spec.2.2 mem
  subst c
  rfl

theorem torso_margin_connected (t : T) : ((D.torso t).induce {v | D.home v = t}).Connected := by
  classical
  let M : Set (Fin n) := {v | D.home v = t}
  let H := (D.torso t).induce M
  have attached (u v : C.cone t) (ne : (C.project t u).val ≠ (C.project t v).val)
      (e : G.Adj u.val v.val) : H.Adj (C.project t u) (C.project t v) := by
    have opposite (x y : C.cone t) (hm : D.home y.val = t) (e : G.Adj x.val y.val)
        (ne : (C.project t x).val ≠ (C.project t y).val) :
        H.Adj (C.project t x) (C.project t y) := by
      change (D.torso t).Adj (C.project t x).val (C.project t y).val
      have a := (C.project t x).property
      have b := (C.project t y).property
      by_cases home : D.home x.val = t
      · refine ⟨ne,Or.inl a,Or.inl b,Or.inl ?_⟩
        simpa only [C.project_margin x home,C.project_margin y hm] using e
      · obtain ⟨c,dep,par,mc⟩ := (C.partition t x.val x.property).resolve_left home
        have notCone : y.val ∉ C.cone c := fun h =>
          C.child_not_margin c dep y.val h (par ▸ hm)
        have adh := C.separation c mc notCone e
        refine ⟨ne,Or.inl a,Or.inl b,Or.inr (Or.inr ⟨c,dep,par,?_,?_⟩)⟩
        · rw [C.project_child x dep par mc]
          exact (C.anchor_mem c dep).1
        · rwa [C.project_margin y hm]
    by_cases homeV : D.home v.val = t
    · exact opposite u v homeV e ne
    · by_cases homeU : D.home u.val = t
      · exact H.symm (opposite v u homeU (G.symm e) ne.symm)
      · obtain ⟨c,cd,cp,uc⟩ := (C.partition t u.val u.property).resolve_left homeU
        have vc : v.val ∈ C.cone c := by
          by_contra out
          have a := C.separation c uc out e
          have inside : v.val ∈ C.cone (D.parent c) := by simpa only [cp] using v.property
          exact homeV ((C.home_of_boundary_in_parent a inside).trans cp)
        exact (ne ((C.project_child u cd cp uc).trans (C.project_child v cd cp vc).symm)).elim
  have projectWalk {u v : C.cone t} (w : (G.induce (C.cone t)).Walk u v) :
      H.Reachable (C.project t u) (C.project t v) := by
    induction w with
    | nil => exact ⟨.nil⟩
    | @cons a b _ edge tail ih =>
      by_cases same : (C.project t a).val = (C.project t b).val
      · exact (Subtype.ext same).symm ▸ ih
      · obtain ⟨p⟩ := ih
        exact ⟨.cons (attached a b same edge) p⟩
  refine { preconnected := ?_, nonempty := ?_ }
  · intro u v
    let a : C.cone t := ⟨u.val,C.margin _ _ u.property⟩
    let b : C.cone t := ⟨v.val,C.margin _ _ v.property⟩
    obtain ⟨w⟩ := (C.sane_connected t) a b
    have h := projectWalk w
    have eu : C.project t a = u := Subtype.ext (C.project_margin a u.property)
    have ev : C.project t b = v := Subtype.ext (C.project_margin b v.property)
    exact eu ▸ ev ▸ h
  · obtain ⟨v,home⟩ := D.leaders t
    exact ⟨⟨v,home⟩⟩

theorem torso_boundary_contact (t : T) (a : Fin n) (ha : a ∈ D.adhesion t) :
    ∃ v, D.home v = t ∧ (D.torso t).Adj v a := by
  obtain ⟨v,vm,e⟩ := C.sane_contact t a ha
  rcases C.partition t v vm with home | ⟨c,dep,par,child⟩
  · exact ⟨v,home,⟨G.ne_of_adj e,Or.inl home,Or.inr ha,Or.inl e⟩⟩
  · obtain ⟨w,am,home⟩ := C.child_attach c dep
    have ch : D.home w = t := home.trans par
    have ac : a ∈ D.adhesion c := C.separation c child (fun h =>
      C.adhesion_outside t a ha (par ▸ C.child_subset c dep h)) e
    have ne : w ≠ a := fun eq => C.adhesion_outside t a ha (eq ▸ C.margin t w ch)
    exact ⟨w,ch,⟨ne,Or.inl ch,Or.inr ha,Or.inr (Or.inr ⟨c,dep,par,am,ac⟩)⟩⟩

#print axioms torso_margin_connected
#print axioms torso_boundary_contact
end SaneCones
end K5Audit.Local
