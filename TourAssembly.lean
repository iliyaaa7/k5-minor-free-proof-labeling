import TwoPageMinor
import TourCompleteness
import DecompositionBridge

namespace K5Audit.Local
open Target

/-- The witness still to be provided by the structural theorem and the
construction of honest torso certificates. -/
def ExpandedTorsoWitnesses (planar : PlanarVerifier) : Prop :=
  ∀ exponent : Nat, ∃ factor : Nat, ∀ n (G : SimpleGraph (Fin n)) (id : Fin n → Nat),
    Function.Injective id → (∀ v, id v ≤ (n+1)^exponent) → ¬ HasK5Minor G →
    ∃ (T : Type) (D : ExpandedDecomposition (T := T) G) (label : T → Nat → Bits),
      (∀ t v, (label t (id v)).length ≤ factor * (Nat.log2 (n+1) + 1)) ∧
      ∀ t v, D.toDecompositionData.bag t v → ∀ ms : List (Nat × Bits),
        ms.Nodup → List.Sorted (fun a b => a.1 ≤ b.1) ms →
        (∀ x l, (x,l) ∈ ms ↔ ∃ u, id u = x ∧ D.toDecompositionData.adjacent G t v u ∧
          l = label t x) → checkTorso planar (id v) (label t (id v)) ms = true

theorem rankedTourVerifier_sound : RankedPlanarSound rankedTourVerifier :=
  rankedTourVerifier_sound_of_twoPage TwoPageParity.twoPageSound

/-- The complete soundness direction of the actual one-round verifier. -/
theorem tourVerifier_accepted_is_minor_free {n : Nat} (G : SimpleGraph (Fin n))
    (dec : DecidableRel G.Adj) (id : Fin n → Nat) (injective : Function.Injective id)
    (codes : Fin n → Bits) (ok : AcceptAll (verifier rankedTourVerifier) G dec id codes) :
    ¬ HasK5Minor G :=
  accepted_is_minor_free_of_ranked rankedTourVerifier rankedTourVerifier_sound G dec id injective
    codes ok

theorem logarithmicK5PLS_of_expanded (construction : ExpandedTorsoWitnesses rankedTourVerifier) :
    logarithmicK5PLS :=
  ExpandedDecomposition.logarithmicK5PLS_of_ranked_and_expanded_per_exponent rankedTourVerifier
    rankedTourVerifier_sound construction

#print axioms rankedTourVerifier_sound
#print axioms tourVerifier_accepted_is_minor_free
#print axioms logarithmicK5PLS_of_expanded
end K5Audit.Local
