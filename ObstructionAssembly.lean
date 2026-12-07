import TriangleCoreGlue
import SmallPlaneGlue

namespace K5Audit.Local

open Target

theorem supported_obstruction_restrict : PlanarityRestriction SupportedObstructionPlanarity :=
  fun _ _ _ _ incl _ edges h => ⟨excludes_mono incl h.1,edges⟩

theorem supported_obstruction_support : HasSupport SupportedObstructionPlanarity :=
  fun p => p.2

theorem supported_obstruction_small : SmallCliqueGlue SupportedObstructionPlanarity := by
  intro n A B L R S a b seam ac bc small
  refine ⟨excludes_union_small A B L R S a.1 b.1 (fun _ _ e => a.2 e) (fun _ _ e => b.2 e)
    seam ac bc small,?_⟩
  intro u v e
  exact e.elim (fun ea => ⟨Or.inl (a.2 ea).1,Or.inl (a.2 ea).2⟩)
    (fun eb => ⟨Or.inr (b.2 eb).1,Or.inr (b.2 eb).2⟩)

theorem obstruction_glue_laws (core : ConnectedTriangleGlue SupportedObstructionPlanarity) :
    PlanarGlueLaws SupportedObstructionPlanarity where
  subgraphs := fun A B U le h => supported_obstruction_restrict A B U U le (fun _ x => x)
    (fun {_ _} e => h.2 (le e)) h
  small := supported_obstruction_small
  triangle := fun A B L R S => triangle_glue_of_connected supported_obstruction_restrict
    supported_obstruction_support supported_obstruction_small core A B L R S

theorem logarithmicK5PLS_of_obstruction_model
    (source : WagnerSourceExistence SupportedObstructionPlanarity)
    (books : WagnerRepair.EightVertexBookPlanarity SupportedObstructionPlanarity)
    (core : ConnectedTriangleGlue SupportedObstructionPlanarity)
    (unfolding : ∀ {n : Nat} (H : SimpleGraph (Fin n)) (S : Fin n → Prop),
      SupportedObstructionPlanarity H S → ContourPlanarity H S) : logarithmicK5PLS :=
  WagnerRepair.logarithmicK5PLS_of_wagner_and_plane_model _ supported_obstruction_restrict
    source books (obstruction_glue_laws core) unfolding

#print axioms logarithmicK5PLS_of_obstruction_model
end K5Audit.Local
