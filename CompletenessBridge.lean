import PlanarReduction

namespace K5Audit.Local
open Target

private theorem list_preimage {α β : Type} [DecidableEq α] (f : α → β)
    (source : Multiset α) (output : List β) (eq : source.map f = (output : Multiset β)) :
    ∃ input : List α, (input : Multiset α) = source ∧ input.map f = output := by
  induction output generalizing source with
  | nil =>
    have empty : source = 0 := Multiset.map_eq_zero.mp eq
    exact ⟨[],empty.symm,rfl⟩
  | cons b tail ih =>
    obtain ⟨a,ma,fa,rest⟩ := (Multiset.map_eq_cons f source (tail : Multiset β) b).mpr eq
    obtain ⟨xs,es,ms⟩ := ih (source.erase a) rest
    refine ⟨a :: xs, ?_, by simp [fa,ms]⟩
    change a ::ₘ (xs : Multiset α) = source
    rw [es, Multiset.cons_erase ma]

/-- At this point the prover supplies typed records, independently of the bit wire format.
The graph-specific construction must supply these data and prove the local checks. -/
structure StructuredWitness {n : Nat} (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj)
    (id : Fin n → Nat) (planar : PlanarVerifier) (budget : Nat) where
  cert : Fin n → Certificate
  formats : ∀ v, (cert v).held.length ≤ 6 ∧ ∀ h ∈ (cert v).held,
    h.record.adhesion.length ≤ 3 ∧ h.boundaryDistance.length = h.record.adhesion.length
  fits : ∀ v, CertificateFits budget (cert v)
  view : Fin n → Parsed
  prepares : ∀ v, prepare (cert v) = some (view v)
  checks : ∀ v (neighbors : List (Fin n)),
    (neighbors : Multiset (Fin n)) = (@Finset.filter _ (G.Adj v) (dec v) Finset.univ).val →
    check (checkTorso planar) (id v) (view v) (neighbors.map view) = true

private theorem mapM_prepared {n : Nat} (c : Fin n → Certificate) (p : Fin n → Parsed)
    (prepared : ∀ u, prepare (c u) = some (p u)) (vertices : List (Fin n)) :
    (vertices.map c).mapM prepare = some (vertices.map p) := by
  induction vertices with
  | nil => rfl
  | cons head tail ih =>
    simp [List.mapM_cons, prepared head, ih]

theorem StructuredWitness.to_bits {n : Nat} {G : SimpleGraph (Fin n)}
    {dec : DecidableRel G.Adj} {id : Fin n → Nat} {planar : PlanarVerifier} {budget : Nat}
    (W : StructuredWitness G dec id planar budget) (minBudget : 3 ≤ budget) :
    ∃ cert : Fin n → Bits, AcceptAll (verifier planar) G dec id cert ∧
      ∀ v, (cert v).length ≤ 400*budget := by
  let cert v := encode (W.cert v)
  refine ⟨cert, ?_, fun v => encode_length_le minBudget (W.fits v)⟩
  intro v
  let source := (@Finset.filter _ (G.Adj v) (dec v) Finset.univ).val
  let messages := (localView G dec cert v).sort (· ≤ ·)
  have sorted : source.map cert = (messages : Multiset Bits) :=
    (Multiset.sort_eq _ _).symm
  obtain ⟨ns,actual,viewBits⟩ := list_preimage cert source messages sorted
  have ownDecode (v : Fin n) : decode (encode (W.cert v)) = some (W.cert v) :=
    decode_encode _ (W.formats v).1 (W.formats v).2
  have neighborDecode : ∀ c ∈ ns.map W.cert, decode (encode c) = some c := by
    intro c member
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp member
    exact ownDecode u
  change verifyList (checkTorso planar) (id v) (encode (W.cert v)) messages = true
  rw [← viewBits, show ns.map cert = (ns.map W.cert).map encode from
    by simp [List.map_map, cert, Function.comp_def], verifyList_on_encoded _ _ _ _ (ownDecode v) neighborDecode]
  rw [W.prepares v, mapM_prepared W.cert W.view W.prepares ns]
  exact W.checks v ns actual

/-- The arithmetic budget needed for certificates in the polynomial identifier model. -/
def graphBudget (exponent labelFactor n : Nat) : Nat :=
  max 3 (max (exponent+1) labelFactor) * (Nat.log2 (n+1)+1)

theorem graphBudget_min (exponent labelFactor n : Nat) : 3 ≤ graphBudget exponent labelFactor n := by
  unfold graphBudget
  exact (Nat.le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem graphBudget_bounds (exponent labelFactor n : Nat) :
    (n+1)^exponent < 2 ^ graphBudget exponent labelFactor n ∧
    labelFactor * (Nat.log2 (n+1) + 1) ≤ graphBudget exponent labelFactor n := by
  let log := Nat.log2 (n+1) + 1
  let factor := max 3 (max (exponent+1) labelFactor)
  change (n+1)^exponent < 2 ^ (factor * log) ∧ labelFactor * log ≤ factor * log
  have pos : 0 < log := by dsimp [log]; omega
  have limit : n+1 < 2 ^ log := (Nat.log2_lt (by omega)).mp (by dsimp [log]; omega)
  have he : exponent+1 ≤ factor := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hl : labelFactor ≤ factor := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  have greater : exponent * log < factor * log := Nat.mul_lt_mul_of_pos_right (by omega) pos
  refine ⟨?_,Nat.mul_le_mul_right _ hl⟩
  calc
    (n+1)^exponent ≤ (2^log)^exponent := Nat.pow_le_pow_left (Nat.le_of_lt limit) _
    _ = 2^(exponent*log) := (Nat.pow_mul' _ _ _).symm
    _ < 2^(factor*log) := Nat.pow_lt_pow_of_lt (by decide) greater

/-- Assembly theorem. Only the base planar checker and construction of the
typed routed certificates remain as hypotheses. -/
theorem logarithmicK5PLS_of_ranked_and_structured (planar : PlanarVerifier)
    (sound : RankedPlanarSound planar)
    (construct : ∀ exponent : Nat, ∃ factor : Nat, 3 ≤ factor ∧
      ∀ (n : Nat) (G : SimpleGraph (Fin n)) (dec : DecidableRel G.Adj) (id : Fin n → Nat),
      Function.Injective id → (∀ v, id v ≤ (n+1)^exponent) → ¬ HasK5Minor G →
      Nonempty (StructuredWitness G dec id planar (factor * (Nat.log2 (n+1) + 1)))) :
    logarithmicK5PLS := by
  refine ⟨verifier planar, ?_, ?_⟩
  · intro n G dec id inj cert accepted
    exact accepted_is_minor_free_of_ranked planar sound G dec id inj cert accepted
  · intro exponent
    obtain ⟨factor,minFactor,make⟩ := construct exponent
    refine ⟨400*factor, ?_⟩
    intro n G dec id inj ids free
    obtain ⟨witness⟩ := make n G dec id inj ids free
    have budget : 3 ≤ factor * (Nat.log2 (n+1) + 1) :=
      minFactor.trans (Nat.le_mul_of_pos_right _ (by omega))
    simpa [Nat.mul_assoc] using witness.to_bits budget

#print axioms StructuredWitness.to_bits
#print axioms logarithmicK5PLS_of_ranked_and_structured
end K5Audit.Local
