import CliqueSumBags
import CliqueSum
import K5Core
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace K5Audit.Local
open Target SimpleGraph

/-- The planarity predicate applies to the vertices in the bag. Vertices
outside it are isolated in the ambient finite graph. -/
abbrev BagPlanarity :=
  ∀ {n : Nat}, SimpleGraph (Fin n) → (Fin n → Prop) → Prop

/-- A piece of a clique-sum supergraph. The exceptional template may
have fewer edges, while its original leaf still has eight vertices. -/
def WagnerSourcePiece (P : BagPlanarity) {n : Nat} (H : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : Prop :=
  P (Side H (fun v => v ∈ S)) (fun v => v ∈ S) ∨
  ∃ e : Fin 8 ↪ Fin n, (∀ v, v ∈ S ↔ v ∈ Set.range e) ∧
    ∀ i j, H.Adj (e i) (e j) → K5Audit.wagnerAdj i j = true

def WagnerSourceExistence (P : BagPlanarity) : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)), ¬ HasK5Minor G →
    ∃ H : SimpleGraph (Fin n), G ≤ H ∧
      CliqueSumCertificate H (WagnerSourcePiece P H) Finset.univ

abbrev K33 := completeBipartiteGraph (Fin 3) (Fin 3)

/-- The two minor obstructions, stated in the same model as the verifier. -/
def ExcludesPlanarObstructions {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ¬ HasK5Minor G ∧ ¬ ContainsMinor G K33

/-- An ambient graph avoiding the two planar obstructions, with all
its edges supported on the designated bag. -/
def SupportedObstructionPlanarity : BagPlanarity :=
  fun {_} H S => ExcludesPlanarObstructions H ∧ (∀ ⦃u v⦄, H.Adj u v → S u ∧ S v)

end K5Audit.Local
