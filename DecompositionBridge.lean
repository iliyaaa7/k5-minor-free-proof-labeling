import RoutedCompleteness
import WalkExpansion
import Mathlib.Data.Finset.Sort

namespace K5Audit.Local
open Target

/-- A forest of bags with margin assignment and adhesions. Torres are defined
from the actual graph edges and the completed adhesion cliques. -/
structure DecompositionData (V T : Type) where
  schedule : RequestTree T
  home : V → T
  root : V → T
  adhesion : T → Finset V

namespace DecompositionData
variable {V T : Type} (D : DecompositionData V T)

def bag (t : T) (v : V) : Prop := D.home v = t ∨ v ∈ D.adhesion t

def adjacent (G : SimpleGraph V) (t : T) (v u : V) : Prop :=
  v ≠ u ∧ D.bag t v ∧ D.bag t u ∧
  (G.Adj v u ∨ (v ∈ D.adhesion t ∧ u ∈ D.adhesion t) ∨
    ∃ c, D.schedule.depth c ≠ 0 ∧ D.schedule.parent c = t ∧
      v ∈ D.adhesion c ∧ u ∈ D.adhesion c)

end DecompositionData

/-- The path and structural inputs at the output of the normalization and routing
phases. Vertices inserted by path expansion must stay in the scheduled region. -/
structure ExpandedDecomposition {n : Nat} {T : Type} (G : SimpleGraph (Fin n))
    extends DecompositionData (Fin n) T where
  regions : T → Set (Fin n)
  leaders : ∀ t, ∃ v, home v = t
  rootDepth : ∀ v, schedule.depth (root v) = 0
  rootAgree : ∀ ⦃v u⦄, G.Adj v u → root v = root u
  regionUse : ∀ t v, v ∈ regions t → t = root v ∨ t = home v ∨ t ∈ schedule.requests (home v)
  rootUnique : ∀ t v, v ∈ regions t → schedule.depth t = 0 → t = root v
  adhesionEmpty : ∀ t, adhesion t = ∅ ↔ schedule.depth t = 0
  adhesionSize : ∀ t, (adhesion t).card ≤ 3
  adhesionOutside : ∀ t v, v ∈ adhesion t → v ∉ regions t
  adhesionNotHome : ∀ t v, v ∈ adhesion t → home v ≠ t
  parentBag : ∀ t v, v ∈ adhesion t → toDecompositionData.bag (schedule.parent t) v
  coverage : ∀ ⦃v u⦄, G.Adj v u →
    home v = home u ∨ u ∈ adhesion (home v) ∨ v ∈ adhesion (home u)
  anchorIn : ∀ t v, home v = t → v ∈ regions t
  marginPaths : ∀ t x y, (home x = t ∨ root x = t) → (home y = t ∨ root y = t) →
    ∃ p : G.Walk x y, ∀ w ∈ p.support, w ∈ regions t
  boundaryPaths : ∀ t x a, home x = t → a ∈ adhesion t →
    ∃ p : G.Walk x a, ∀ w ∈ p.support, w ≠ a → w ∈ regions t

namespace ExpandedDecomposition
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : ExpandedDecomposition (T := T) G)

noncomputable def leader (t : T) : Fin n := Classical.choose (D.leaders t)

theorem leader_home (t : T) : D.home (D.leader t) = t := Classical.choose_spec (D.leaders t)

theorem leader_inj : Function.Injective D.leader := by
  intro t s eq
  exact (D.leader_home t).symm.trans ((congrArg D.home eq).trans (D.leader_home s))

private theorem paths_carrier (t : T) :
    ∃ C : Set (Fin n), D.leader t ∈ C ∧
      {v | D.home v = t ∨ D.root v = t} ⊆ C ∧ C ⊆ D.regions t ∧
      (G.induce C).Connected ∧ ∀ a ∈ D.adhesion t, ∃ v ∈ C, G.Adj a v :=
  carrier_of_expanded_paths G (D.regions t) {v | D.home v = t ∨ D.root v = t}
    (↑(D.adhesion t)) (D.leader t) (D.anchorIn t _ (D.leader_home t))
    (fun v hv => D.marginPaths t _ v (Or.inl (D.leader_home t)) hv)
    (D.adhesionOutside t) (fun a ha => D.boundaryPaths t _ a (D.leader_home t) ha)

noncomputable def carrier (t : T) : Set (Fin n) := Classical.choose (D.paths_carrier t)

theorem carrier_spec (t : T) :
    D.leader t ∈ D.carrier t ∧
      {v | D.home v = t ∨ D.root v = t} ⊆ D.carrier t ∧ D.carrier t ⊆ D.regions t ∧
      (G.induce (D.carrier t)).Connected ∧ ∀ a ∈ D.adhesion t, ∃ v ∈ D.carrier t, G.Adj a v :=
  Classical.choose_spec (D.paths_carrier t)

theorem depth_le_cardinal (t : T) : D.schedule.depth t < n := by
  classical
  have levelWitness (k : Nat) (t : T) (bound : k ≤ D.schedule.depth t) :
      ∃ s, D.schedule.depth s = k := by
    have reduce : ∀ m t, D.schedule.depth t ≤ m → k ≤ D.schedule.depth t →
        ∃ s, D.schedule.depth s = k := by
      intro m
      induction m with
      | zero =>
        intro t h₁ h₂
        exact ⟨t,by omega⟩
      | succ m ih =>
        intro t h₁ h₂
        by_cases eq : D.schedule.depth t = k
        · exact ⟨t,eq⟩
        · have next := D.schedule.depths t (by omega)
          exact ih (D.schedule.parent t) (by omega) (by omega)
    exact reduce _ t le_rfl bound
  let f (i : Fin (D.schedule.depth t + 1)) :=
    Classical.choose (levelWitness i.val t (by have := i.isLt; omega))
  have level (i : Fin (D.schedule.depth t + 1)) : D.schedule.depth (f i) = i.val :=
    Classical.choose_spec (levelWitness i.val t (by have := i.isLt; omega))
  have inj : Function.Injective (fun i => D.leader (f i)) := by
    intro i j eq
    have same := congrArg D.schedule.depth (D.leader_inj eq)
    exact Fin.ext ((level i).symm.trans (same.trans (level j)))
  have count := Fintype.card_le_of_injective _ inj
  simpa using count

private noncomputable def nodesFinite : Fintype T := by
  classical
  exact
  Fintype.ofSurjective D.home D.leaders

noncomputable def holders (v : Fin n) : List T := by
  classical
  letI := D.nodesFinite
  exact (Finset.univ.filter (fun t => v ∈ D.carrier t)).toList

theorem mem_holders (v : Fin n) (t : T) : t ∈ D.holders v ↔ v ∈ D.carrier t := by
  classical
  simp [holders]

theorem holders_nodup (v : Fin n) : (D.holders v).Nodup := by
  classical
  exact Finset.nodup_toList _

noncomputable def record (id : Fin n → Nat) (label : T → Nat → Bits) (t : T) : Record :=
  ⟨id (D.leader t),D.schedule.depth t,
    if D.schedule.depth t = 0 then none else some (id (D.leader (D.schedule.parent t))),
    ((D.adhesion t).image id).sort (· ≤ ·) |>.map
      (fun a => ⟨a,label t a,label (D.schedule.parent t) a⟩)⟩

private theorem boundary_entry (id : Fin n → Nat) (label : T → Nat → Bits) (t : T) (a : Boundary) :
    a ∈ (D.record id label t).adhesion ↔
      ∃ v ∈ D.adhesion t, a = ⟨id v,label t (id v),label (D.schedule.parent t) (id v)⟩ := by
  classical
  constructor
  · intro hm
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hm
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hi)
    exact ⟨v,hv,eq.symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact List.mem_map.mpr ⟨id v,(Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨v,hv,rfl⟩),rfl⟩

private theorem record_valid (id : Fin n → Nat) (ids : Function.Injective id)
    (label : T → Nat → Bits) (t : T) : recordShape (D.record id label t) = true := by
  classical
  have length : (D.record id label t).adhesion.length = (D.adhesion t).card := by
    simp [record,Finset.card_image_of_injective _ ids]
  apply recordShape_of_fields
  · rw [length]
    exact D.adhesionSize t
  · simpa [record,List.map_map,Function.comp_def] using (Finset.sort_sorted_lt ((D.adhesion t).image id))
  · intro h
    obtain ⟨a,ha,aid⟩ := List.mem_map.mp h
    obtain ⟨v,hv,rfl⟩ := (D.boundary_entry id label t a).mp ha
    have eq : v = D.leader t := ids aid
    subst v
    exact D.adhesionNotHome t _ hv (D.leader_home t)
  · intro zero
    have depth : D.schedule.depth t = 0 := zero
    have empty := (D.adhesionEmpty t).mpr depth
    simp [record,depth,empty]
  · intro positive
    have depth : D.schedule.depth t ≠ 0 := positive
    refine ⟨by simp [record,depth],?_⟩
    intro eq
    have empty : (D.adhesion t).card = 0 := by rw [← length,eq]; rfl
    exact depth ((D.adhesionEmpty t).mp (Finset.card_eq_zero.mp empty))

private noncomputable def tables (id : Fin n → Nat) (label : T → Nat → Bits) :
    RoutedTables (Fin n) T :=
  ⟨D.home,D.root,D.leader,D.schedule.parent,D.record id label,D.holders,label⟩

theorem boundary_eq (id : Fin n → Nat) (ids : Function.Injective id) (label : T → Nat → Bits)
    (t : T) (v : Fin n) : (D.tables id label).boundary id t v ↔ v ∈ D.adhesion t := by
  constructor
  · rintro ⟨a,ha,aid⟩
    obtain ⟨u,hu,rfl⟩ := (D.boundary_entry id label t a).mp ha
    exact ids aid ▸ hu
  · intro h
    exact ⟨_,(D.boundary_entry id label t _).mpr ⟨v,h,rfl⟩,rfl⟩

theorem torso_eq (id : Fin n → Nat) (ids : Function.Injective id) (label : T → Nat → Bits)
    (t : T) (v u : Fin n) :
    (D.tables id label).torsoEdge G.Adj id t v u ↔ D.toDecompositionData.adjacent G t v u := by
  have child (c : T) : (D.tables id label).child t c ↔
      D.schedule.depth c ≠ 0 ∧ D.schedule.parent c = t := by
    classical
    unfold RoutedTables.child tables record
    simp only
    by_cases zero : D.schedule.depth c = 0
    · simp [zero]
    · simp only [zero,if_false,Option.some.injEq,false_implies,true_and]
      exact ⟨fun h => ⟨zero,D.leader_inj (ids h)⟩,fun h => congrArg (fun s => id (D.leader s)) h.2⟩
  simp only [RoutedTables.torsoEdge,RoutedTables.bag,DecompositionData.adjacent,
    DecompositionData.bag,D.boundary_eq id ids label,child,and_assoc]
  rfl


/-- Compile a decomposition with expanded routes into the prover's wire records. -/
noncomputable def toRouted (id : Fin n → Nat) (ids : Function.Injective id)
    (torso : TorsoVerifier) (budget : Nat) (label : T → Nat → Bits)
    (vertexFit : ∀ v, id v < 2 ^ budget) (sizeFit : n ≤ 2 ^ budget)
    (labelFit : ∀ t v, (label t (id v)).length ≤ budget)
    (accepts : ∀ t v, D.toDecompositionData.bag t v → ∀ ms : List (Nat × Bits),
      ms.Nodup → List.Sorted (fun a b => a.1 ≤ b.1) ms →
      (∀ x l, (x,l) ∈ ms ↔ ∃ u, id u = x ∧ D.toDecompositionData.adjacent G t v u ∧
        l = label t x) → torso (id v) (label t (id v)) ms = true) :
    RoutedPresentation (T := T) G id torso budget := by
  classical
  refine {
    toRoutedTables := D.tables id label
    ids := ids
    distinct := ids.comp D.leader_inj
    leaderId := fun _ => rfl
    leaderHome := D.leader_home
    homeHeld := fun v => (D.mem_holders v _).mpr ((D.carrier_spec _).2.1 (Or.inl rfl))
    rootHeld := fun v => (D.mem_holders v _).mpr ((D.carrier_spec _).2.1 (Or.inr rfl))
    noRepeated := D.holders_nodup
    schedule := D.schedule
    carrierUses := fun v t h => D.regionUse t v
      ((D.carrier_spec t).2.2.1 ((D.mem_holders v t).mp h))
    rootDepth := D.rootDepth
    rootAgree := D.rootAgree
    zeroIsRoot := fun v t hm zero => D.rootUnique t v
      ((D.carrier_spec t).2.2.1 ((D.mem_holders v t).mp hm)) zero
    validRecord := D.record_valid id ids label
    carrierConnected := ?_
    boundaryNeighbor := ?_
    boundaryNotHome := fun t v h => D.adhesionNotHome t v ((D.boundary_eq id ids label t v).mp h)
    parentPointer := ?_
    parentBag := ?_
    ownLabel := ?_
    parentLabel := ?_
    edgesCovered := ?_
    idFits := vertexFit
    metadataFits := ?_
    labelFits := labelFit
    torsoAccepts := ?_ }
  · intro t
    change (G.induce {v | t ∈ D.holders v}).Connected
    have eq : {v | t ∈ D.holders v} = D.carrier t := Set.ext (fun v => D.mem_holders v t)
    rw [eq]
    exact (D.carrier_spec t).2.2.2.1
  · intro t a ha
    obtain ⟨v,hv,rfl⟩ := (D.boundary_entry id label t a).mp ha
    obtain ⟨w,hw,edge⟩ := (D.carrier_spec t).2.2.2.2 v hv
    exact ⟨w,(D.mem_holders w t).mpr hw,v,G.symm edge,rfl⟩
  · intro t a ha
    obtain ⟨v,hv,_⟩ := (D.boundary_entry id label t a).mp ha
    have positive : D.schedule.depth t ≠ 0 := by
      intro zero
      have empty := (D.adhesionEmpty t).mpr zero
      simp [empty] at hv
    exact ⟨by simp [tables,record,positive],D.schedule.depths t positive⟩
  · intro t v h
    obtain home | bd := D.parentBag t v ((D.boundary_eq id ids label t v).mp h)
    · exact Or.inl home
    · exact Or.inr ((D.boundary_eq id ids label _ _).mpr bd)
  · intro t a h
    obtain ⟨_,_,rfl⟩ := (D.boundary_entry id label t a).mp h
    rfl
  · intro t a h
    obtain ⟨_,_,rfl⟩ := (D.boundary_entry id label t a).mp h
    rfl
  · intro v u edge
    rcases D.coverage edge with same | left | right
    · exact Or.inl same
    · exact Or.inr (Or.inl ((D.boundary_eq id ids label _ _).mpr left))
    · exact Or.inr (Or.inr ((D.boundary_eq id ids label _ _).mpr right))
  · intro t
    refine ⟨(D.depth_le_cardinal t).trans_le sizeFit,?_⟩
    intro p hp
    change (D.record id label t).parent = some p at hp
    by_cases zero : D.schedule.depth t = 0
    · simp [record,zero] at hp
    · have h : id (D.leader (D.schedule.parent t)) = p := by simpa [record,zero] using hp
      exact h ▸ vertexFit _
  · intro t v member ms nodup sorted exactView
    have bag : D.toDecompositionData.bag t v := member.imp (fun h => h)
      ((D.boundary_eq id ids label t v).mp)
    apply accepts t v bag ms nodup sorted
    intro x l
    simpa only [D.torso_eq id ids label] using exactView x l

theorem logarithmicK5PLS_of_ranked_and_expanded_per_exponent (planar : PlanarVerifier)
    (sound : RankedPlanarSound planar)
    (construct : ∀ exponent : Nat, ∃ factor : Nat, ∀ n (G : SimpleGraph (Fin n)) (id : Fin n → Nat),
      Function.Injective id → (∀ v, id v ≤ (n+1)^exponent) → ¬ HasK5Minor G →
      ∃ (T : Type) (D : ExpandedDecomposition (T := T) G) (label : T → Nat → Bits),
        (∀ t v, (label t (id v)).length ≤ factor * (Nat.log2 (n+1) + 1)) ∧
        ∀ t v, D.toDecompositionData.bag t v → ∀ ms : List (Nat × Bits),
          ms.Nodup → List.Sorted (fun a b => a.1 ≤ b.1) ms →
          (∀ x l, (x,l) ∈ ms ↔ ∃ u, id u = x ∧ D.toDecompositionData.adjacent G t v u ∧
            l = label t x) → checkTorso planar (id v) (label t (id v)) ms = true) :
    logarithmicK5PLS := by
  apply RoutedPresentation.logarithmicK5PLS_of_ranked_and_routed_per_exponent planar sound
  intro exponent
  obtain ⟨factor,make⟩ := construct exponent
  refine ⟨factor,?_⟩
  intro n G id injective ids free
  obtain ⟨T,D,label,length,accepts⟩ := make n G id injective ids free
  have grow : (n+1)^exponent ≤ (n+1)^max 1 exponent :=
    Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have size : n + 1 ≤ (n + 1)^max 1 exponent := Nat.le_pow (by omega)
  have budget := graphBudget_bounds (max 1 exponent) factor n
  exact ⟨T,⟨D.toRouted id injective (checkTorso planar) _ label
    (fun v => ((ids v).trans grow).trans_lt budget.1) (by omega)
    (fun t v => (length t v).trans budget.2) accepts⟩⟩

theorem logarithmicK5PLS_of_ranked_and_expanded (planar : PlanarVerifier)
    (sound : RankedPlanarSound planar)
    (construct : ∃ factor : Nat, ∀ exponent n (G : SimpleGraph (Fin n)) (id : Fin n → Nat),
      Function.Injective id → (∀ v, id v ≤ (n+1)^exponent) → ¬ HasK5Minor G →
      ∃ (T : Type) (D : ExpandedDecomposition (T := T) G) (label : T → Nat → Bits),
        (∀ t v, (label t (id v)).length ≤ factor * (Nat.log2 (n+1) + 1)) ∧
        ∀ t v, D.toDecompositionData.bag t v → ∀ ms : List (Nat × Bits),
          ms.Nodup → List.Sorted (fun a b => a.1 ≤ b.1) ms →
          (∀ x l, (x,l) ∈ ms ↔ ∃ u, id u = x ∧ D.toDecompositionData.adjacent G t v u ∧
            l = label t x) → checkTorso planar (id v) (label t (id v)) ms = true) :
    logarithmicK5PLS :=
  logarithmicK5PLS_of_ranked_and_expanded_per_exponent planar sound
    (fun exponent => by
      obtain ⟨factor,make⟩ := construct
      exact ⟨factor,make exponent⟩)

#print axioms logarithmicK5PLS_of_ranked_and_expanded
#print axioms toRouted

end ExpandedDecomposition
end K5Audit.Local
