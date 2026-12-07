import PlanarityModel
import CliqueSumBags
import SplitClassification
import WagnerRepair

namespace K5Audit.Local
open Target SimpleGraph

def SubWagner {n : Nat} (H : SimpleGraph (Fin n)) (support : Fin n → Prop) : Prop :=
  ∃ e : Fin 8 ↪ Fin n, (∀ v, support v → v ∈ Set.range e) ∧
    ∀ i j, H.Adj (e i) (e j) → K5Audit.wagnerAdj i j = true

/-- Planarity transfer when both the edge set and the supported vertices
are reduced. The ambient vertex type is kept fixed. -/
def PlanarityRestriction (P : BagPlanarity) : Prop :=
  ∀ {n : Nat} (A B : SimpleGraph (Fin n)) (U V : Fin n → Prop),
    A ≤ B → (∀ v, U v → V v) → (∀ ⦃u v⦄, A.Adj u v → U u ∧ U v) → P B V → P A U

theorem split_classified_of_wagner_certificate (P : BagPlanarity)
    (restrict : PlanarityRestriction P) {n : Nat} {G H : SimpleGraph (Fin n)}
    (le : G ≤ H) (certificate : CliqueSumCertificate H (WagnerSourcePiece P H) Finset.univ) :
    ∃ (T : Type) (D : RootedTreeBags (T := T) G), ∀ s : D.raw.Node,
      P ((D.raw.split (fun _ => .planar)).torso s) ((D.raw.split (fun _ => .planar)).bag s) ∨
      SubWagner ((D.raw.split (fun _ => .planar)).torso s) ((D.raw.split (fun _ => .planar)).bag s) := by
  obtain ⟨T,D,tag⟩ := rooted_of_clique_sum_certificate le certificate
  refine ⟨T,D,?_⟩
  intro s
  obtain ⟨piece,below⟩ := tag s.1
  have oldBag {v} (new : (D.raw.split (fun _ => .planar)).bag s v) : v ∈ D.bag s.1 :=
    (D.raw_bag_eq s.1 v).mp (D.raw.split_bag_sub _ s new)
  have oldTorso := (D.split_torso_le (fun _ => .planar) s).trans below
  rcases piece with flat | ⟨e,support,edges⟩
  · refine Or.inl (restrict _ _ _ _ ?_ (fun _ => oldBag) (fun {_ _} e => ⟨e.2.1,e.2.2.1⟩) flat)
    intro u v adj
    exact ⟨oldTorso adj,oldBag adj.2.1,oldBag adj.2.2.1⟩
  · exact Or.inr ⟨e,fun v hv => (support v).mp (oldBag hv),
      fun i j adj => edges i j (oldTorso adj)⟩

theorem split_classified_of_wagner_source (P : BagPlanarity)
    (restrict : PlanarityRestriction P) (source : WagnerSourceExistence P)
    (n : Nat) (G : SimpleGraph (Fin n)) (free : ¬ HasK5Minor G) :
    ∃ (T : Type) (D : RootedTreeBags (T := T) G), ∀ s : D.raw.Node,
      P ((D.raw.split (fun _ => .planar)).torso s) ((D.raw.split (fun _ => .planar)).bag s) ∨
      SubWagner ((D.raw.split (fun _ => .planar)).torso s) ((D.raw.split (fun _ => .planar)).bag s) := by
  obtain ⟨H,le,certificate⟩ := source n G free
  exact split_classified_of_wagner_certificate P restrict le certificate

#print axioms split_classified_of_wagner_certificate
#print axioms split_classified_of_wagner_source
end K5Audit.Local
