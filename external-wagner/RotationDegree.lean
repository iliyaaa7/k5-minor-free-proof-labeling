import PlaneDegree
import WagnerObstructionSource
import LeanPool.K5MinorFreeChoosability.Planar.Nonplanar

namespace K5Audit.Local.ExternalWagner
open Equiv Equiv.Perm SimpleGraph
open LeanPool.K5MinorFreeChoosability

private theorem planar_induce {V : Type} [Finite V] {G : SimpleGraph V}
    (h : IsPlanar G) (S : Set V) : IsPlanar (G.induce S) := by
  classical
  apply h.of_isMinor
  refine ⟨⟨fun v => {v.val},fun _ => Finset.singleton_nonempty _,?_,?_,?_⟩⟩
  · intro v
    refine { preconnected := ?_, nonempty := ⟨⟨v.val,by simp⟩⟩ }
    intro x y
    have eq : x = y := Subtype.ext
      ((Finset.mem_singleton.mp x.property).trans (Finset.mem_singleton.mp y.property).symm)
    exact eq ▸ Reachable.rfl
  · intro u v ne
    exact Finset.disjoint_singleton.mpr (fun h => ne (Subtype.ext h))
  · intro u v adj
    exact ⟨u.val,by simp,v.val,by simp,adj⟩

/-- A nonempty finite graph with a genus-zero rotation system has minimum degree at most five. -/
theorem rotation_low_degree {V : Type} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (h : IsPlanar G) : ∃ v, Nat.card {u // G.Adj v u} ≤ 5 := by
  classical
  letI := Fintype.ofFinite V
  obtain ⟨P⟩ := h
  by_contra! all
  have hd (v : V) : 6 ≤ Nat.card {u // G.Adj v u} := all v
  have hσ : 6 * cycleCount P.rot ≤ Nat.card G.Dart :=
    mul_numClasses_le _ 6 fun d => (hd d.fst).trans
      (card_neighbor_le_card_sameCycle P.isRotationSystem d)
  have hφ : 3 * cycleCount (P.rot * dartSymm G) ≤ Nat.card G.Dart :=
    mul_numClasses_le _ 3 fun d => three_le_card_face P.isRotationSystem
      (fun v => (by omega : 2 ≤ 6) |>.trans (hd v)) d
  let v : V := Classical.arbitrary V
  have positive : 0 < Nat.card {u // G.Adj v u} := by have := hd v; omega
  letI : Nonempty G.Dart := by
    letI : Nonempty {u // G.Adj v u} := Nat.card_pos_iff.mp positive |>.1
    let u := Classical.arbitrary {u // G.Adj v u}
    exact ⟨⟨(v,u.val),u.property⟩⟩
  have hK := one_le_numComponents P.rot (dartSymm G)
  have hα := card_dart_eq_two_mul G
  have h0 := P.eulerDefect_eq_zero
  unfold eulerDefect at h0
  omega

/-- Every induced subgraph of a plane graph satisfies the bound used by packet donation. -/
theorem rotation_hereditary_degree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (h : IsPlanar G)
    (X : Finset V) (nonempty : X.Nonempty) :
    ∃ v ∈ X, (X.filter (fun u => G.Adj v u)).card ≤ 5 := by
  classical
  obtain ⟨w,hw⟩ := nonempty
  letI : Nonempty (↑X : Set V) := ⟨⟨w,hw⟩⟩
  obtain ⟨v,bound⟩ := rotation_low_degree (planar_induce h (↑X : Set V))
  let e : {u : (↑X : Set V) // (G.induce (↑X : Set V)).Adj v u} ≃
      {u : V // u ∈ X.filter (fun u => G.Adj v.val u)} :=
    { toFun := fun u => ⟨u.val.val, Finset.mem_filter.mpr ⟨u.val.property,u.property⟩⟩
      invFun := fun u =>
        ⟨⟨u.val,(Finset.mem_filter.mp u.property).1⟩,(Finset.mem_filter.mp u.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨v.val,v.property,?_⟩
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe] at bound
  exact bound

private noncomputable def singleton_drawn_tour {V : Type} [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) : DrawnTour G := by
  classical
  let root := Classical.arbitrary V
  exact {
    tree := {
      root := root
      first := fun _ => 1
      last := fun _ => 1
      parent := fun _ => root
      children := fun _ => []
      slots := fun _ => [1]
      size := 1
      root_first := rfl
      root_last := rfl
      children_exact := fun _ v => by simp [Subsingleton.elim v root]
      accepted := fun _ => rfl }
    tree_edge := by simp
    placements := fun _ _ => ((1,1),none)
    owns := by
      intro v u edge
      exact (G.ne_of_adj edge (Subsingleton.elim v u)).elim
    spine := fun i pos before => (show False by change i < 1 at before; omega).elim
    noCross := by
      rintro i j k l ⟨_,_,_,⟨v,u,adj,_,_⟩,_⟩
      exact G.ne_of_adj adj (Subsingleton.elim v u) }

/-- It suffices to draw the connected plane graphs having an edge. -/
def ConnectedPlaneDrawings : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsPlanar G → (∃ u v, G.Adj u v) → Nonempty (DrawnTour G)

private theorem draw_connected (draw : ConnectedPlaneDrawings) {V : Type}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (conn : G.Connected) (plane : IsPlanar G) : Nonempty (DrawnTour G) := by
  classical
  by_cases edge : ∃ u v, G.Adj u v
  · exact draw G conn plane edge
  · letI : Nonempty V := conn.nonempty
    letI : Subsingleton V := ⟨fun u v => by
      obtain ⟨walk⟩ := conn u v
      cases walk with
      | nil => rfl
      | @cons _ w _ adj _ => exact (edge ⟨u,w,adj⟩).elim⟩
    exact ⟨singleton_drawn_tour G⟩

theorem contour_of_connected_plane_drawings (draw : ConnectedPlaneDrawings) {n : Nat}
    (G : SimpleGraph (Fin n)) (S : Fin n → Prop) (h : SupportedObstructionPlanarity G S) :
    ContourPlanarity G S := by
  classical
  let J := G.induce {v | S v}
  let which (v : {v // S v}) := J.connectedComponentMk v
  let repr (c : J.ConnectedComponent) : {v // S v} := c.out
  let key (v : Fin n) := if p : S v then (repr (which ⟨v,p⟩)).val else v
  have key_apply (u : {v // S v}) : key u.val = (repr (which u)).val := by
    simp only [key,dite_eq_left u.property]
  have edgeKey {u v : Fin n} (e : G.Adj u v) : key u = key v := by
    obtain ⟨hu,hv⟩ := h.2 e
    have same := ConnectedComponent.connectedComponentMk_eq_of_adj
      (show J.Adj ⟨u,hu⟩ ⟨v,hv⟩ from e)
    simp only [key,dif_pos hu,dif_pos hv]
    exact congrArg (fun c => (repr c).val) same
  refine ⟨key,@edgeKey,?_⟩
  intro c
  dsimp only
  intro populated
  let X : Set (Fin n) := {v | S v ∧ key v = c}
  have plane := planar_induce (rotation_of_obstructions h.1) X
  refine ⟨draw_connected draw _ ?_ plane,rotation_hereditary_degree plane⟩
  have sameKey (u v : {v // S v}) (hu : key u.val = c) (hv : key v.val = c) :
      which u = which v := by
    have e : repr (which u) = repr (which v) := Subtype.ext (by
      simpa only [key,dif_pos u.property,dif_pos v.property] using hu.trans hv.symm)
    exact (Quot.out_eq _).symm.trans ((congrArg which e).trans (Quot.out_eq _))
  refine { preconnected := ?_, nonempty := populated }
  intro u v
  let a : {z // S z} := ⟨u.val,u.property.1⟩
  let b : {z // S z} := ⟨v.val,v.property.1⟩
  let component := which a
  have ae : a ∈ component.supp := rfl
  have be : b ∈ component.supp :=
    (sameKey a b u.property.2 v.property.2).symm
  obtain ⟨w⟩ := component.connected_toSimpleGraph ⟨a,ae⟩ ⟨b,be⟩
  let incl : component.toSimpleGraph →g (G.induce X) :=
    ⟨fun z => ⟨z.val.val,z.val.property,by
      have same : which z.val = which a := z.property
      have eq : key z.val.val = key a.val := by
        rw [key_apply z.val,key_apply a]
        exact congrArg (fun t => (repr t).val) same
      exact eq.trans u.property.2⟩,fun e => e⟩
  exact ⟨w.map incl⟩

#print axioms rotation_low_degree
#print axioms rotation_hereditary_degree
#print axioms contour_of_connected_plane_drawings
end K5Audit.Local.ExternalWagner
