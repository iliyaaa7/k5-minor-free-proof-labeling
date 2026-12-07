import RootedBags
import PlanarMerging

namespace K5Audit.Local
open Target SimpleGraph

namespace RawBags
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : RawBags (T := T) G)

/-- If a split torso retains every edge of the original Wagner template,
the edge support already forces it to retain all eight template vertices. -/
theorem split_exceptional_of_all_edges (kind : T → Kind) (s : D.Node)
    (emb : Fin 8 ↪ Fin n)
    (oldBag : ∀ v, D.bag s.1 v ↔ v ∈ Set.range emb)
    (oldTorso : ∀ a b, (D.torso s.1).Adj (emb a) (emb b) → K5Audit.wagnerAdj a b = true)
    (allEdges : ∀ a b, K5Audit.wagnerAdj a b = true →
      ((D.split kind).torso s).Adj (emb a) (emb b)) :
    (D.split kind).Exceptional s := by
  refine ⟨emb,?_,fun a b => ⟨fun edge => oldTorso a b (D.split_torso_le kind s edge),allEdges a b⟩⟩
  intro v
  constructor
  · exact fun bag => (oldBag v).mp (D.split_bag_sub kind s bag)
  · rintro ⟨i,rfl⟩
    have next : ∀ a : Fin 8, K5Audit.wagnerAdj a (a+1) = true := by decide
    exact (allEdges i (i+1) (next i)).2.1

/-- Classification after splitting is independent of the provisional tags.
The existence of each planar or Wagner torso is enough to choose the tags. -/
noncomputable def classifySplit {P : BagPlanarity}
    (classify : ∀ s : D.Node,
      P ((D.split (fun _ => .planar)).torso s) ((D.split (fun _ => .planar)).bag s) ∨
        (D.split (fun _ => .planar)).Exceptional s) :
    SanePieces (T := D.Node) G P := by
  classical
  let planar (s : D.Node) :=
    P ((D.split (fun _ => .planar)).torso s) ((D.split (fun _ => .planar)).bag s)
  let tag (s : D.Node) : Kind := if planar s then .planar else .wagner
  let bags := D.regions.forest tag
  refine ⟨bags,D.regions.sane_connected tag,D.regions.sane_contact tag,?_,?_⟩
  · intro s w
    have h : ¬ planar s := by
      intro p
      change tag s = .wagner at w
      simp [tag,p] at w
    exact (classify s).resolve_left h
  · intro s p
    change tag s = .planar at p
    change planar s
    by_cases h : planar s
    · exact h
    · simp [tag,h] at p

end RawBags

/-- A rooted torso decomposition and a classification of its split torsos
supply the structural input of the conditional assembly theorem. -/
def ClassifiedRootedExistence (P : BagPlanarity) : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)), ¬ HasK5Minor G →
    ∃ (T : Type) (D : RootedTreeBags (T := T) G), ∀ s : D.raw.Node,
      P ((D.raw.split (fun _ => .planar)).torso s) ((D.raw.split (fun _ => .planar)).bag s) ∨
        (D.raw.split (fun _ => .planar)).Exceptional s

theorem sane_of_classified_rooted (P : BagPlanarity) (h : ClassifiedRootedExistence P) :
    SaneWagnerExistence P := by
  intro n G free
  obtain ⟨T,D,ok⟩ := h n G free
  exact ⟨D.raw.Node,⟨D.raw.classifySplit ok⟩⟩

#print axioms RawBags.split_exceptional_of_all_edges
#print axioms sane_of_classified_rooted
end K5Audit.Local
