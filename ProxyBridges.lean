import ConeProjection
import LinkRouting

namespace K5Audit.Local
open SimpleGraph
open Triangle (FullBridge Clique WalkIn Replaced)

namespace ForestBags
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : ForestBags (T := T) G)

def ChildTriangle (t : T) (S : Finset (Fin n)) : Prop :=
  ∃ c, D.depth c ≠ 0 ∧ D.parent c = t ∧ D.adhesion c = S ∧ S.card = 3

/-- The bridge conclusion of the nonmergeability lemma. -/
def TriangleBridges : Prop :=
  ∀ t S, D.ChildTriangle t S →
    ∃ A B, FullBridge (D.torso t).Adj S A ∧ FullBridge (D.torso t).Adj S B ∧
      ∀ v ∈ A, v ∉ B

private theorem child_clique {t S} (tri : D.ChildTriangle t S) : Clique (D.torso t).Adj S := by
  obtain ⟨c,dep,par,rfl,_⟩ := tri
  intro x xm y ym ne
  exact ⟨ne,par ▸ D.parent_bag c x xm,par ▸ D.parent_bag c y ym,
    Or.inr (Or.inr ⟨c,dep,par,xm,ym⟩)⟩

private theorem parent_clique (t : T) : Clique (D.torso t).Adj (D.adhesion t) :=
  fun _ x _ y ne => ⟨ne,Or.inr x,Or.inr y,Or.inr (Or.inl ⟨x,y⟩)⟩

private theorem missing_at_margin {t} {u v : Fin n} (home : D.home u = t)
    (edge : (D.torso t).Adj u v) (missing : ¬ (D.proxy t).Adj u v) :
    ∃ S, D.ChildTriangle t S ∧ u ∈ S ∧ v ∈ S := by
  obtain ⟨ne,bu,bv,source⟩ := edge
  rcases source with real | ⟨ua,_⟩ | ⟨c,dep,par,uc,vc⟩
  · exact (missing ⟨ne,bu,bv,Or.inl real⟩).elim
  · have bad := D.earlier t u ua
    rw [home] at bad
    omega
  · have lower : 2 ≤ (D.adhesion c).card := by
      have mem : ({u,v} : Finset (Fin n)) ⊆ D.adhesion c := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        exact hz.elim (· ▸ uc) (· ▸ vc)
      have count : ({u,v} : Finset (Fin n)).card = 2 := Finset.card_eq_two.mpr ⟨u,v,ne,rfl⟩
      simpa [count] using Finset.card_le_card mem
    have notTwo : (D.adhesion c).card ≠ 2 := fun h =>
      missing ⟨ne,bu,bv,Or.inr ⟨c,dep,par,h,uc,vc⟩⟩
    have upper := D.adhesion_size c
    exact ⟨D.adhesion c,⟨c,dep,par,rfl,by omega⟩,uc,vc⟩

private theorem fullBridge_bag {t S A} (tri : D.ChildTriangle t S)
    (full : FullBridge (D.torso t).Adj S A) :
    ∀ v ∈ A, D.bag t v := by
  obtain ⟨c,_,_,_,card⟩ := tri
  obtain ⟨a,am⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨x,xm,edge⟩ := full.full a am
  intro v vm
  induction full.connected x xm v vm with
  | refl => exact edge.2.2.1
  | @tail _ _ _ e _ _ => exact e.2.2.1

private noncomputable def margin (t : T) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => D.home v = t

private theorem mem_margin {t} {v : Fin n} : v ∈ D.margin t ↔ D.home v = t := by
  classical
  simp [margin]

private theorem bridge_in_margin (two : D.TriangleBridges) {t S} (tri : D.ChildTriangle t S) :
    ∃ B, FullBridge (D.torso t).Adj S B ∧ B ⊆ D.margin t := by
  obtain ⟨A,B,a,b,disjoint⟩ := two t S tri
  have into {C} (h : FullBridge (D.torso t).Adj S C) (avoid : ∀ z ∈ C, z ∉ D.adhesion t) :
      C ⊆ D.margin t := fun z zm =>
    D.mem_margin.mpr ((D.fullBridge_bag tri h z zm).resolve_right (avoid z zm))
  rcases Triangle.choose_avoiding (D.parent_clique t) a b disjoint with out | out
  · exact ⟨A,a,into a out⟩
  · exact ⟨B,b,into b out⟩

private theorem replace_at_margin (two : D.TriangleBridges) {t} {x y : Fin n}
    (home : D.home x = t) (edge : (D.torso t).Adj x y) :
    Replaced (D.proxy t).Adj (D.margin t) x y := by
  classical
  by_cases rep : (D.proxy t).Adj x y
  · exact Or.inl rep
  · obtain ⟨S,tri,a,b⟩ := D.missing_at_margin home edge rep
    obtain ⟨B,full,sub⟩ := D.bridge_in_margin two tri
    have ⟨conn,touch,_⟩ := Triangle.triangle_absorber (D.torso t).Adj (D.proxy t).Adj
      (D.margin t) (D.ChildTriangle t)
      (fun _ _ e => (D.torso t).symm e) (fun _ _ e => (D.proxy t).symm e)
      (fun _ c => D.child_clique c) (two t)
      (fun _ m _ e h => D.missing_at_margin (D.mem_margin.mp m) e h) S B tri full sub
    exact Triangle.detour_between_boundary conn touch (fun _ _ e => (D.proxy t).symm e) a b sub

private theorem reachable_of_replaced_walk {t} {x y : Fin n}
    (w : WalkIn (D.proxy t).Adj (D.margin t) x y) :
    ∀ (hx : D.home x = t) (hy : D.home y = t),
      ((D.proxy t).induce {v | D.home v = t}).Reachable ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction w with
  | refl => intro _ _; exact ⟨.nil⟩
  | @tail u v prior e vm ih =>
    intro hx hy
    obtain ⟨p⟩ := ih hx (D.mem_margin.mp prior.end_mem)
    exact ⟨p.concat e⟩

theorem proxy_margin_connected (C : SaneCones D) (two : D.TriangleBridges) (t : T) :
    ((D.proxy t).induce {v | D.home v = t}).Connected := by
  refine { preconnected := ?_, nonempty := ?_ }
  · intro x y
    obtain ⟨w⟩ := C.torso_margin_connected t x y
    have convert {u v : {v // D.home v = t}}
        (p : ((D.torso t).induce {v | D.home v = t}).Walk u v) :
        WalkIn (D.proxy t).Adj (D.margin t) u.val v.val := by
      induction p with
      | @nil z => exact .refl (D.mem_margin.mpr z.property)
      | @cons a b c e tail ih =>
        exact (Triangle.replaced_walk (D.mem_margin.mpr a.property)
          (D.mem_margin.mpr b.property) (D.replace_at_margin two a.property e)).append ih
    exact D.reachable_of_replaced_walk (convert w) x.property y.property
  · obtain ⟨v,home⟩ := D.leaders t
    exact ⟨⟨v,home⟩⟩

theorem proxy_boundary_contact (C : SaneCones D) (two : D.TriangleBridges)
    (t : T) (a : Fin n) (ha : a ∈ D.adhesion t) :
    ∃ v, D.home v = t ∧ (D.proxy t).Adj v a := by
  obtain ⟨v,home,edge⟩ := C.torso_boundary_contact t a ha
  rcases D.replace_at_margin two home edge with direct | ⟨x,xm,y,ym,left,walk,right⟩
  · exact ⟨v,home,direct⟩
  · exact ⟨y,D.mem_margin.mp ym,right⟩

noncomputable def expandNormalized (C : SaneCones D) (two : D.TriangleBridges)
    (no_planar_link : ∀ t, D.depth t ≠ 0 → (D.adhesion t).card = 2 →
      D.kind (D.parent t) = .planar → D.kind t ≠ .planar)
    (wagner : ∀ t, D.kind t = .wagner → D.Exceptional t) :
    ExpandedDecomposition (T := T) G :=
  (D.toLinkLayout no_planar_link wagner (D.proxy_margin_connected C two)
    (D.proxy_boundary_contact C two)).toExpanded

@[simp] theorem expandNormalized_bag (C : SaneCones D) (two : D.TriangleBridges)
    (no_planar_link : ∀ t, D.depth t ≠ 0 → (D.adhesion t).card = 2 →
      D.kind (D.parent t) = .planar → D.kind t ≠ .planar)
    (wagner : ∀ t, D.kind t = .wagner → D.Exceptional t) (t : T) (v : Fin n) :
    (D.expandNormalized C two no_planar_link wagner).toDecompositionData.bag t v = D.bag t v := rfl

@[simp] theorem expandNormalized_torso (C : SaneCones D) (two : D.TriangleBridges)
    (no_planar_link : ∀ t, D.depth t ≠ 0 → (D.adhesion t).card = 2 →
      D.kind (D.parent t) = .planar → D.kind t ≠ .planar)
    (wagner : ∀ t, D.kind t = .wagner → D.Exceptional t) (t : T) (v w : Fin n) :
    (D.expandNormalized C two no_planar_link wagner).toDecompositionData.adjacent G t v w =
      (D.torso t).Adj v w := rfl

#print axioms expandNormalized
end ForestBags
end K5Audit.Local
