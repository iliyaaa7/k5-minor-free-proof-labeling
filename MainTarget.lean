import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic

/- The actual mathematical target of the manuscript, in a finite-graph model.
   This file ONLY defines the target. It contains no claimed proof of it.
   A one-round verifier must additionally be supplied as executable Lean code;
   the function type alone does not certify computability. -/
namespace K5Audit.Target

abbrev Bits := List Bool
abbrev Verifier := Nat → Bits → Multiset Bits → Bool

inductive InWalk {n : Nat} (G : SimpleGraph (Fin n))
    (B : Finset (Fin n)) (x : Fin n) : Fin n → Prop
  | refl : x ∈ B → InWalk G B x x
  | tail {y z : Fin n} : InWalk G B x y → G.Adj y z → z ∈ B → InWalk G B x z

def HasK5Minor {n : Nat} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ B : Fin 5 → Finset (Fin n),
    (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, InWalk G (B i) x y) ∧
    (∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y)

-- The receiver sees only the multiset of neighbor certificates, retaining
-- multiplicity even when malicious neighbors send identical strings.
def localView {n : Nat} (G : SimpleGraph (Fin n))
    (adjDec : DecidableRel G.Adj)
    (cert : Fin n → Bits) (v : Fin n) : Multiset Bits := by
  letI := adjDec
  exact (Finset.univ.filter (fun u => G.Adj v u)).val.map cert

def AcceptAll {n : Nat} (verify : Verifier) (G : SimpleGraph (Fin n))
    (adjDec : DecidableRel G.Adj) (id : Fin n → Nat) (cert : Fin n → Bits) : Prop :=
  ∀ v, verify (id v) (cert v) (localView G adjDec cert v) = true

def logarithmicK5PLS : Prop :=
  ∃ verify : Verifier,
    (∀ (n : Nat) (G : SimpleGraph (Fin n)) (adjDec : DecidableRel G.Adj)
        (id : Fin n → Nat), Function.Injective id → ∀ cert : Fin n → Bits,
        AcceptAll verify G adjDec id cert → ¬ HasK5Minor G) ∧
    (∀ exponent : Nat, ∃ C : Nat, ∀ (n : Nat) (G : SimpleGraph (Fin n))
        (adjDec : DecidableRel G.Adj) (id : Fin n → Nat),
        Function.Injective id → (∀ v, id v ≤ (n+1)^exponent) → ¬ HasK5Minor G →
        ∃ cert : Fin n → Bits, AcceptAll verify G adjDec id cert ∧
          ∀ v, (cert v).length ≤ C * (Nat.log2 (n+1) + 1))

#check logarithmicK5PLS
-- The closed proof is K5Audit.Local.logarithmicK5PLS in external-wagner/UnifiedK5.lean.

end K5Audit.Target
