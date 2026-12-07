import PlanarityModel
import ForestCones
import TourAssembly
import TorsoPacking

namespace K5Audit.Local
open Target

structure NormalizedBags {n : Nat} {T : Type} (G : SimpleGraph (Fin n)) (IsPlanar : BagPlanarity) where
  bags : ForestBags (T := T) G
  sane_connected : ∀ t, (G.induce (bags.cone t)).Connected
  sane_contact : ∀ t a, a ∈ bags.adhesion t → ∃ v ∈ bags.cone t, G.Adj v a
  no_planar_link : ∀ t, bags.depth t ≠ 0 → (bags.adhesion t).card = 2 →
    bags.kind (bags.parent t) = .planar → bags.kind t ≠ .planar
  two_bridges : bags.TriangleBridges
  wagner : ∀ t, bags.kind t = .wagner → bags.Exceptional t
  planar : ∀ t, bags.kind t = .planar → IsPlanar (bags.torso t) (bags.bag t)

namespace NormalizedBags
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} {IsPlanar : BagPlanarity}
variable (D : NormalizedBags (T := T) G IsPlanar)

noncomputable def toExpanded : ExpandedDecomposition (T := T) G :=
  D.bags.expandNormalized (D.bags.saneConesOf D.sane_connected D.sane_contact)
    D.two_bridges D.no_planar_link D.wagner

@[simp] theorem bag_toExpanded (t : T) (v : Fin n) :
    D.toExpanded.toDecompositionData.bag t v = D.bags.bag t v := rfl

@[simp] theorem torso_toExpanded (t : T) (v w : Fin n) :
    D.toExpanded.toDecompositionData.adjacent G t v w = (D.bags.torso t).Adj v w := rfl

end NormalizedBags

def NormalizedWagnerExistence (IsPlanar : BagPlanarity) : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)), ¬ HasK5Minor G →
    ∃ T : Type, Nonempty (NormalizedBags (T := T) G IsPlanar)

def AcceptsTorsoLabels {n : Nat} (H : SimpleGraph (Fin n)) (bag : Fin n → Prop)
    (id : Fin n → Nat) (code : Nat → Bits) (planar : PlanarVerifier) : Prop :=
  ∀ v, bag v → ∀ ms : List (Nat × Bits), ms.Nodup →
    List.Sorted (fun a b => a.1 ≤ b.1) ms →
    (∀ x l, (x,l) ∈ ms ↔ ∃ u, id u = x ∧ H.Adj v u ∧ l = code x) →
      checkTorso planar (id v) (code (id v)) ms = true

def PlanarTorsoCompleteness (IsPlanar : BagPlanarity) (verify : PlanarVerifier) : Prop :=
  ∀ exponent : Nat, ∃ factor : Nat, ∀ (n : Nat) (H : SimpleGraph (Fin n))
    (bag : Fin n → Prop) (id : Fin n → Nat),
    Function.Injective id → (∀ v, id v ≤ (n+1)^exponent) →
    (∀ ⦃v u⦄, H.Adj v u → bag v ∧ bag u) → IsPlanar H bag →
    ∃ code : Nat → Bits, (∀ v, (code (id v)).length ≤ factor * (Nat.log2 (n+1)+1)) ∧
      AcceptsTorsoLabels H bag id code verify

theorem expandedTorsoWitnesses_of_normalized (IsPlanar : BagPlanarity)
    (verify : PlanarVerifier) (normal : NormalizedWagnerExistence IsPlanar)
    (planar : PlanarTorsoCompleteness IsPlanar verify) : ExpandedTorsoWitnesses verify := by
  classical
  intro exponent
  obtain ⟨factor,certify⟩ := planar exponent
  let wFactor := 25 * max 3 (exponent+1)
  let top := max factor wFactor
  refine ⟨top,?_⟩
  intro n G id ids bound noMinor
  obtain ⟨T,⟨D⟩⟩ := normal n G noMinor
  have all (t : T) : ∃ code : Nat → Bits,
      (∀ v, (code (id v)).length ≤ top * (Nat.log2 (n+1)+1)) ∧
      AcceptsTorsoLabels (D.bags.torso t) (D.bags.bag t) id code verify := by
    cases kind : D.bags.kind t with
    | planar =>
      obtain ⟨code,len,accept⟩ := certify n (D.bags.torso t) (D.bags.bag t) id ids bound
        (fun {_ _} edge => ⟨edge.2.1,edge.2.2.1⟩) (D.planar t kind)
      exact ⟨code,fun v => (len v).trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)),accept⟩
    | wagner =>
      obtain ⟨code,len,accept⟩ :=
        wagner_certificate_of_exceptional D.bags t (D.wagner t kind) verify id ids exponent bound
      exact ⟨fun _ => code,fun _ => len.trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)),accept⟩
  choose code fits accepts using all
  refine ⟨T,D.toExpanded,code,fits,?_⟩
  intro t v hv ms nd sorted exactView
  exact accepts t v (by simpa using hv) ms nd sorted
    (fun x l => by simpa only [D.torso_toExpanded] using exactView x l)

theorem logarithmicK5PLS_of_normalized (IsPlanar : BagPlanarity)
    (normal : NormalizedWagnerExistence IsPlanar)
    (planar : PlanarTorsoCompleteness IsPlanar rankedTourVerifier) :
    logarithmicK5PLS :=
  logarithmicK5PLS_of_expanded (expandedTorsoWitnesses_of_normalized IsPlanar _ normal planar)

#print axioms logarithmicK5PLS_of_normalized
end K5Audit.Local
