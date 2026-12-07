import PlanarityModel
import WagnerExistence
import LeanPool.K5MinorFreeChoosability.Wagner.WagnerA

namespace K5Audit.Local.ExternalWagner

open Target SimpleGraph
open LeanPool.K5MinorFreeChoosability
variable {n : Nat}

private theorem walk_of_inWalk {G : SimpleGraph (Fin n)} {B : Finset (Fin n)} {u v : Fin n}
    (w : InWalk G B u v) (hu : u ∈ B) (hv : v ∈ B) :
    (G.induce (↑B : Set (Fin n))).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  induction w with
  | refl mem => exact Reachable.rfl
  | @tail a b p e hb ih =>
    have ha : a ∈ B := by cases p <;> assumption
    obtain ⟨path⟩ := ih ha
    exact ⟨path.concat e⟩

private theorem minor_of_contains {W : Type} {G : SimpleGraph (Fin n)} {J : SimpleGraph W}
    (h : ContainsMinor G J) : IsMinor J G := by
  obtain ⟨B,nonempty,disjoint,connected,adjacent⟩ := h
  refine ⟨⟨B,nonempty,?_,disjoint,adjacent⟩⟩
  intro w
  obtain ⟨a,ha⟩ := nonempty w
  exact { preconnected := fun u v => walk_of_inWalk
            (connected w u.val u.property v.val v.property) u.property v.property
          nonempty := ⟨⟨a,ha⟩⟩ }

theorem rotation_to_obstructions {G : SimpleGraph (Fin n)} (p : IsPlanar G) :
    ExcludesPlanarObstructions G := by
  obtain ⟨free5,free33⟩ := (isPlanar_iff_k5MinorFree_and_k33MinorFree G).mp p
  exact ⟨fun h => (cliqueMinorFree_iff_not_isMinor.mp free5)
      (minor_of_contains (contains_top_iff.mpr h)),
    fun h => free33 (minor_of_contains h)⟩

private theorem source_piece {H : SimpleGraph (Fin n)} {S : Finset (Fin n)} (h : Leaf H S) :
    WagnerSourcePiece SupportedObstructionPlanarity H S := by
  rcases h with p | ⟨f,inj,inside,onto,edge⟩
  · exact Or.inl ⟨rotation_to_obstructions p,fun {_ _} e => e.2⟩
  · have adjacency : ∀ i j : Fin 8, wagnerGraph.Adj i j → K5Audit.wagnerAdj i j = true := by decide
    exact Or.inr ⟨⟨f,inj⟩,fun v => ⟨onto v,by rintro ⟨i,rfl⟩; exact inside i⟩,
      fun i j e => adjacency i j (edge i j e)⟩

private theorem translate_certificate {H : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (cert : K5Decomp H S) :
    CliqueSumCertificate H (WagnerSourcePiece SupportedObstructionPlanarity H) S := by
  induction cert with
  | planar hp => exact .leaf (source_piece (Or.inl hp))
  | wagner hw => exact .leaf (source_piece (Or.inr hw))
  | glue _ _ card clique separated _ _ a b =>
    exact .join card (fun {_} hu {_} hv ne => clique _ hu _ hv ne) separated a b

/-- The classical existence theorem in the exact obstruction model
and certificate interface used by the main proof. -/
theorem obstruction_wagner_source : WagnerSourceExistence SupportedObstructionPlanarity := by
  intro n G free
  obtain ⟨H,le,cert⟩ := exists_k5Decomp_wagner G (external_free_of_free free)
  exact ⟨H,le,translate_certificate cert⟩

#print axioms obstruction_wagner_source
end K5Audit.Local.ExternalWagner

namespace K5Audit.Local.ExternalWagner
open Target SimpleGraph
open LeanPool.K5MinorFreeChoosability

/-- Convert the verifier's two obstructions back to the rotation-system model. -/
theorem rotation_of_obstructions {n : Nat} {G : SimpleGraph (Fin n)}
    (h : ExcludesPlanarObstructions G) : IsPlanar G := by
  refine (isPlanar_iff_k5MinorFree_and_k33MinorFree G).mpr
    ⟨external_free_of_free h.1,?_⟩
  rintro ⟨M⟩
  refine h.2 ⟨M.branch,M.branch_nonempty,M.branch_disjoint,?_,M.branch_adjacent⟩
  intro i u hu v hv
  obtain ⟨w⟩ := M.branch_connected i ⟨u,hu⟩ ⟨v,hv⟩
  exact inWalk_of_walk w

#print axioms rotation_of_obstructions
end K5Audit.Local.ExternalWagner
