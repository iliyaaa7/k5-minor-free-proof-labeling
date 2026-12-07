import BookObstruction
import RotationDegree
import TriangleClosure
import EulerTreeIntervals

namespace K5Audit.Local

/-- Assemble the verifier from the two geometric interfaces. -/
theorem logarithmicK5PLS_of_connected_geometry
    (core : ConnectedTriangleGlue SupportedObstructionPlanarity)
    (draw : ExternalWagner.ConnectedPlaneDrawings) :
    Target.logarithmicK5PLS :=
  logarithmicK5PLS_of_wagner_source_and_connected_geometry ExternalWagner.obstruction_wagner_source
    core (ExternalWagner.contour_of_connected_plane_drawings draw)

/-- Assemble the verifier using an ordered tree contour. -/
theorem logarithmicK5PLS_of_tree_contour
    (extract : ExternalWagner.TreeContourExtraction) : Target.logarithmicK5PLS :=
  logarithmicK5PLS_of_connected_geometry ExternalWagner.connected_triangle_glue
    (ExternalWagner.connected_plane_drawings_of_tree_contour extract)

/-- A purely combinatorial statement about closed walks of trees now
suffices for the one-round logarithmic verifier. -/
theorem logarithmicK5PLS_of_euler_tree_intervals
    (intervals : ExternalWagner.EulerTreeIntervals) : Target.logarithmicK5PLS :=
  logarithmicK5PLS_of_tree_contour
    (ExternalWagner.tree_contour_extraction_of_euler_intervals intervals)

/-- Finite `K₅`-minor-free graphs admit a deterministic, one-round
proof-labeling scheme with logarithmic-size certificates. -/
theorem logarithmicK5PLS : Target.logarithmicK5PLS :=
  logarithmicK5PLS_of_euler_tree_intervals ExternalWagner.euler_tree_intervals

#print axioms logarithmicK5PLS
#print axioms logarithmicK5PLS_of_euler_tree_intervals
#print axioms logarithmicK5PLS_of_connected_geometry
#print axioms logarithmicK5PLS_of_tree_contour
end K5Audit.Local
