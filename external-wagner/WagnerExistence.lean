import MainTarget
import CliqueSumBags
import LeanPool.K5MinorFreeChoosability.Wagner.WagnerV8Core
import LeanPool.K5MinorFreeChoosability.Planar.MinorModel

namespace K5Audit.Local.ExternalWagner
open SimpleGraph
open K5Audit.Target
open LeanPool.K5MinorFreeChoosability
variable {n : Nat}

theorem inWalk_of_walk {G : SimpleGraph (Fin n)}
    {B : Finset (Fin n)} {u v : (↑B : Set (Fin n))}
    (w : (G.induce (↑B : Set (Fin n))).Walk u v) : InWalk G B u.val v.val := by
  induction w using SimpleGraph.Walk.concatRec with
  | @Hnil z => exact .refl z.property
  | @Hconcat u z v w edge ih => exact .tail ih edge v.property

theorem external_free_of_free {G : SimpleGraph (Fin n)} (free : ¬ HasK5Minor G) :
    K5MinorFree G := by
  apply (cliqueMinorFree_iff_not_isMinor (G := G) (k := 5)).mpr
  rintro ⟨M⟩
  refine free ⟨M.branch,M.branch_nonempty,M.branch_disjoint,?_,?_⟩
  · intro i u hu v hv
    obtain ⟨w⟩ := M.branch_connected i ⟨u,hu⟩ ⟨v,hv⟩
    exact inWalk_of_walk w
  · exact M.branch_adjacent

def Leaf (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  IsPlanar (restrict H ↑S) ∨ IsWagnerPiece H S

private theorem translate {H : SimpleGraph (Fin n)} {S : Finset (Fin n)} (p : K5Decomp H S) :
    CliqueSumCertificate H (Leaf H) S := by
  induction p with
  | planar hp => exact .leaf (Or.inl hp)
  | wagner hw => exact .leaf (Or.inr hw)
  | glue _ _ card clique separated _ _ a b =>
    exact .join card (fun {_} hu {_} hv ne => clique _ hu _ hv ne) separated a b

/-- Wagner existence with the exact branch-set definition and the rooted
bag representation used by the verifier project. -/
theorem rooted_of_no_k5 {G : SimpleGraph (Fin n)} (free : ¬ HasK5Minor G) :
    ∃ (H : SimpleGraph (Fin n)) (T : Type) (D : RootedTreeBags (T := T) G),
      G ≤ H ∧ ∀ t, Leaf H (D.bag t) ∧ D.completedTorso t ≤ H := by
  obtain ⟨H,le,cert⟩ := exists_k5Decomp_wagner G (external_free_of_free free)
  obtain ⟨T,D,pieces⟩ := rooted_of_clique_sum_certificate le (translate cert)
  exact ⟨H,T,D,le,pieces⟩

/-- Small-clique gluing in the Euler-zero rotation-system model. -/
theorem plane_small_gluing {A B : SimpleGraph (Fin n)} (L R : Finset (Fin n))
    (left : IsPlanar A) (right : IsPlanar B)
    (inL : ∀ u v, A.Adj u v → u ∈ L)
    (inR : ∀ u v, B.Adj u v → u ∈ R)
    (leftClique : BagClique A (L ∩ R)) (rightClique : BagClique B (L ∩ R))
    (small : (L ∩ R).card ≤ 2) : IsPlanar (A ⊔ B) := by
  obtain ⟨a⟩ := left
  obtain ⟨b⟩ := right
  by_cases h : (L ∩ R).card ≤ 1
  · exact isPlanar_sup_of_le_one inL inR a b (fun _ pu _ pv =>
      Finset.card_le_one_iff.mp h pu pv)
  · obtain ⟨u,v,ne,eq⟩ := Finset.card_eq_two.mp (by omega : (L ∩ R).card = 2)
    have hu : u ∈ L ∩ R := by simp [eq]
    have hv : v ∈ L ∩ R := by simp [eq]
    exact isPlanar_sup_of_two inL inR a b ne eq (leftClique hu hv ne) (rightClique hu hv ne)

#print axioms rooted_of_no_k5
#print axioms plane_small_gluing
end K5Audit.Local.ExternalWagner
