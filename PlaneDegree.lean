import PlanarFromDrawing
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace K5Audit.Local
open SimpleGraph
open scoped BigOperators

/-- The strict Euler edge bound for induced subgraphs yields precisely the
vertex degree bound required by the certificate packet distribution. -/
theorem min_degree_of_sparse {V : Type} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (X : Finset V)
    (_nonempty : X.Nonempty)
    (edgeBound : (H.induce (↑X : Set V)).edgeFinset.card < 3 * X.card) :
    ∃ v ∈ X, (X.filter (fun u => H.Adj v u)).card ≤ 5 := by

  let J := H.induce (↑X : Set V)
  have size : Fintype.card (↑X : Set V) = X.card := Fintype.card_coe X
  have degree_eq (v : X) :
      J.degree v = (X.filter (fun u => H.Adj v.val u)).card := by
    have eq : (J.neighborFinset v).map (Function.Embedding.subtype (fun u : V => u ∈ X)) =
        X.filter (fun u => H.Adj v.val u) := by
      ext u
      constructor
      · intro p
        obtain ⟨w,wm,rfl⟩ := Finset.mem_map.mp p
        exact Finset.mem_filter.mpr ⟨w.property,(J.mem_neighborFinset v w).mp wm⟩
      · intro p
        obtain ⟨um,adj⟩ := Finset.mem_filter.mp p
        exact Finset.mem_map.mpr ⟨⟨u,um⟩,(J.mem_neighborFinset v ⟨u,um⟩).mpr adj,rfl⟩
    rw [← eq,Finset.card_map,card_neighborFinset_eq_degree]
  by_contra! no
  have each (v : X) : 6 ≤ J.degree v := by
    rw [degree_eq]
    exact no v.val v.property
  have low : ∑ v : (↑X : Set V), 6 ≤ ∑ v : (↑X : Set V), J.degree v :=
    Finset.sum_le_sum (fun v _ => each v)
  rw [J.sum_degrees_eq_twice_card_edges] at low
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,size] at low
  change J.edgeFinset.card < 3 * X.card at edgeBound
  omega

/-- Separate the unfolded drawing construction from the Euler inequality.
The resulting witness is the exact unlabelled input of the existing verifier. -/
theorem contour_of_drawing_and_sparsity {n : Nat} (G : SimpleGraph (Fin n))
    (support : Fin n → Prop) (component : Fin n → Fin n)
    (edgeKey : ∀ ⦃u v⦄, G.Adj u v → component u = component v)
    (drawing : ∀ c, let S : Set (Fin n) := {v | support v ∧ component v = c}
      Nonempty S → Nonempty (DrawnTour (G.induce S)))
    (sparse : ∀ c, let S : Set (Fin n) := {v | support v ∧ component v = c}
      ∀ X : Finset S, X.Nonempty → by
        classical
        exact ((G.induce S).induce (↑X : Set S)).edgeFinset.card < 3 * X.card) :
    ContourPlanarity G support := by
  classical
  refine ⟨component,edgeKey,fun c nonempty => ⟨drawing c nonempty,?_⟩⟩
  intro X positive
  exact min_degree_of_sparse _ X positive (sparse c X positive)

#print axioms min_degree_of_sparse
#print axioms contour_of_drawing_and_sparsity
end K5Audit.Local
