import ContourLinearization
import FacialTriangleGlue
import PlaneLoopCut
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import LeanPool.K5MinorFreeChoosability.Planar.Examples

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm SimpleGraph LeanPool.K5MinorFreeChoosability

/-- At each contraction stage, the rotation cycles are the components of a
forest. The darts fixed by the current pairing are its two-way edge darts. -/
private structure ContractionForest {V : Type} (G : SimpleGraph V)
    (σ α : Perm G.Dart) where
  graph : SimpleGraph V
  subgraph : graph ≤ G
  acyclic : graph.IsAcyclic
  components : ∀ a b : G.Dart, SameCycle σ a b ↔ graph.Reachable a.fst b.fst
  contracted : ∀ d : G.Dart, (graph.Adj d.fst d.snd → α d = d) ∧
    (¬ graph.Adj d.fst d.snd → α d = d.symm)

private theorem cycle_of_forest_walk {V : Type} {G H : SimpleGraph V}
    (σ : Perm G.Dart) (same : ∀ d e : G.Dart, d.fst = e.fst → SameCycle σ d e)
    (le : H ≤ G)
    (pass : ∀ (d : G.Dart), H.Adj d.fst d.snd → SameCycle σ d d.symm)
    (d e : G.Dart) (reach : H.Reachable d.fst e.fst) : SameCycle σ d e := by
  obtain ⟨walk⟩ := reach
  have all {u v : V} (walk : H.Walk u v) : ∀ d e : G.Dart,
      d.fst = u → e.fst = v → SameCycle σ d e := by
    induction walk with
    | nil => exact fun d e hd he => same d e (hd.trans he.symm)
    | @cons u w v h p ih =>
      intro d e hd he
      let g : G.Dart := ⟨(u,w),le h⟩
      exact (same d g hd).trans ((pass g h).trans (ih g.symm e rfl he))
  exact all walk d e rfl rfl

private theorem ContractionForest.advance {V : Type} [Finite V] {G : SimpleGraph V} [DecidableEq G.Dart]
    {σ α : Perm G.Dart} (F : ContractionForest G σ α) {x y : G.Dart}
    (pair : α x = y) (back : α y = x) (apart : ¬ SameCycle σ x y) :
    Nonempty (ContractionForest G (σ * swap x y) (α * swap x y)) := by
  classical
  letI := Fintype.ofFinite V
  let T := F.graph
  have xNot : ¬ T.Adj x.fst x.snd := by
    intro h
    have e : x = y := ((F.contracted x).1 h).symm.trans pair
    exact apart (e ▸ SameCycle.refl σ x)
  have rev : y = x.symm := pair.symm.trans ((F.contracted x).2 xNot)
  have notReach : ¬ T.Reachable x.fst x.snd :=
    fun path => apart ((F.components x y).mpr (rev.symm ▸ path))
  let T' := T ⊔ SimpleGraph.edge x.fst x.snd
  let σ' := σ * swap x y
  let α' := α * swap x y
  have keep : T ≤ T' := le_sup_left
  have le : T' ≤ G := sup_le F.subgraph ((SimpleGraph.edge_le_iff (G := G)).mpr (Or.inr x.adj))
  have newAdj : T'.Adj x.fst x.snd := Or.inr (by simp [SimpleGraph.edge_adj,x.adj.ne])
  have step (d : G.Dart) : T'.Reachable d.fst (σ' d).fst := by
    have prev (z : G.Dart) : T'.Reachable z.fst (σ z).fst :=
      (((F.components z (σ z)).mp ⟨1,by simp⟩)).mono keep
    rw [show σ' d = σ (swap x y d) by rfl]
    by_cases atX : d = x
    · subst d
      rw [swap_apply_left]
      exact (show T'.Reachable x.fst y.fst by rw [rev]; exact newAdj.reachable).trans (prev y)
    by_cases atY : d = y
    · subst d
      rw [swap_apply_right]
      exact (show T'.Reachable y.fst x.fst by rw [rev]; exact newAdj.symm.reachable).trans (prev x)
    · rw [swap_apply_of_ne_of_ne atX atY]
      exact prev d
  have oldSame {d e : G.Dart} (h : T.Reachable d.fst e.fst) : SameCycle σ' d e :=
    sameCycle_of_merge apart ((F.components d e).mpr h)
  have sides : SameCycle σ' x x.symm := rev ▸ sameCycle_mulSwap_of_not apart
  have carried (d : G.Dart) (h : T'.Adj d.fst d.snd) : SameCycle σ' d d.symm := by
    rcases (SimpleGraph.sup_adj _ _ _ _).mp h with old | new
    · exact oldSame old.reachable
    · have h' : (d.fst = x.fst ∧ d.snd = x.snd) ∨ (d.fst = x.snd ∧ d.snd = x.fst) := by
        simpa [SimpleGraph.edge_adj,x.adj.ne] using new
      have eq : d = x ∨ d = x.symm := h'.imp
        (fun h => (Dart.ext_iff _ _).mpr (Prod.ext h.1 h.2))
        (fun h => (Dart.ext_iff _ _).mpr (Prod.ext h.1 h.2))
      rcases eq with rfl | rfl
      · exact sides
      · simpa using sides.symm
  have nextRep (d : G.Dart) :
      (T'.Adj d.fst d.snd → α' d = d) ∧ (¬ T'.Adj d.fst d.snd → α' d = d.symm) := by
    by_cases hx : d = x
    · subst d
      exact ⟨fun _ => by simp [α',back],fun h => (h newAdj).elim⟩
    by_cases hy : d = y
    · subst d
      exact ⟨fun _ => by simp [α',pair],fun h => (h (rev.symm ▸ newAdj.symm)).elim⟩
    have oldAdj : T'.Adj d.fst d.snd ↔ T.Adj d.fst d.snd := by
      change T.Adj d.fst d.snd ∨ (SimpleGraph.edge x.fst x.snd).Adj d.fst d.snd ↔ _
      refine or_iff_left_of_imp (fun h => ?_)
      have h' : (d.fst = x.fst ∧ d.snd = x.snd) ∨ (d.fst = x.snd ∧ d.snd = x.fst) := by
        simpa [SimpleGraph.edge_adj,x.adj.ne] using h
      rcases h' with ⟨a,b⟩ | ⟨a,b⟩
      · exact (hx ((Dart.ext_iff _ _).mpr (Prod.ext a b))).elim
      · exact (hy (((Dart.ext_iff _ _).mpr (Prod.ext a b)).trans rev.symm)).elim
    rw [show α' d = α d by simp [α',swap_apply_of_ne_of_ne hx hy],oldAdj]
    exact F.contracted d
  refine ⟨⟨T',le,F.acyclic.sup_edge_of_not_reachable notReach,?_,nextRep⟩⟩
  intro a b
  exact ⟨sameCycle_of_step (Setoid.comap (fun d : G.Dart => d.fst) T'.reachableSetoid) step,
    cycle_of_forest_walk σ' (fun d e h => oldSame ⟨h ▸ Walk.nil⟩) le carried a b⟩

private theorem contraction_forest {V : Type} [Finite V] {G : SimpleGraph V} [DecidableEq G.Dart]
    {σ α σ' α' : Perm G.Dart} (step : RotationContractions σ α σ' α')
    (F : ContractionForest G σ α) : Nonempty (ContractionForest G σ' α') := by
  induction step with
  | refl => exact ⟨F⟩
  | contract _ _ pair back apart _ ih =>
    obtain ⟨next⟩ := F.advance pair back apart
    exact ih next

/-- A completed contraction identifies a spanning tree using exactly the
darts fixed by the final pairing, with every other dart retaining its reverse. -/
theorem contracted_darts_spanning_tree {V : Type} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (M : PlaneMap G) (conn : G.Connected) (edge : ∃ u v, G.Adj u v)
    {σ α : Perm G.Dart} (step : RotationContractions M.rot (dartSymm G) σ α)
    (one : cycleCount σ = 1) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
      ∀ d : G.Dart, (T.Adj d.fst d.snd → α d = d) ∧
        (¬ T.Adj d.fst d.snd → α d = d.symm) := by
  classical
  letI := Fintype.ofFinite V
  let base : ContractionForest G M.rot (dartSymm G) := {
    graph := ⊥
    subgraph := bot_le
    acyclic := isAcyclic_bot
    components := by
      intro a b
      rw [reachable_bot]
      exact ⟨invariant_on_cycle _ (fun d : G.Dart => d.fst) M.isRotationSystem.fst_apply,
        M.isRotationSystem.sameCycle a b⟩
    contracted := by
      intro d
      exact ⟨fun h => h.elim,fun _ => rfl⟩ }
  obtain ⟨F⟩ := contraction_forest step base
  have hasDart (v : V) : ∃ d : G.Dart, d.fst = v := by
    obtain ⟨x,y,h⟩ := edge
    by_cases eq : v = x
    · exact ⟨⟨(x,y),h⟩,eq.symm⟩
    · obtain ⟨p⟩ := conn v x
      cases p with
      | nil => exact (eq rfl).elim
      | @cons _ w _ vw _ => exact ⟨⟨(v,w),vw⟩,rfl⟩
  have size : Nat.card (Quotient (SameCycle.setoid σ)) ≤ 1 := by exact one.le
  letI : Subsingleton (Quotient (SameCycle.setoid σ)) := Finite.card_le_one_iff_subsingleton.mp size
  have connected : F.graph.Connected := {
    nonempty := conn.nonempty
    preconnected := by
      intro u v
      obtain ⟨a,rfl⟩ := hasDart u
      obtain ⟨b,rfl⟩ := hasDart v
      exact (F.components a b).mp (Quotient.exact (Subsingleton.elim
        (Quotient.mk (SameCycle.setoid σ) a) (Quotient.mk _ b))) }
  exact ⟨F.graph,F.subgraph,⟨connected,F.acyclic⟩,F.contracted⟩

#print axioms contracted_darts_spanning_tree
end K5Audit.Local.ExternalWagner
