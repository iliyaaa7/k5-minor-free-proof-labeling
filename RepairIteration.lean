import RepairStable
import WagnerInput

namespace K5Audit.Local.WagnerRepair

/-- The remaining finite planarity obligations arising from Wagner subgraphs. -/
structure FiniteWagnerPlanarity (P : BagPlanarity) : Prop where
  cutCycle : ∀ {n : Nat} (H : SimpleGraph (Fin n)) (S : Fin n → Prop)
    (e : Fin 8 ↪ Fin n) (a b : Fin 8),
    (∀ v, S v → v ∈ Set.range e) → cycleEdge a b = true →
    (∀ u v, H.Adj (e u) (e v) → deleteEdge a b u v = true) →
    (∀ ⦃u v⦄, H.Adj u v → S u ∧ S v) → P H S
  twoChords : ∀ {n : Nat} (H : SimpleGraph (Fin n)) (S : Fin n → Prop)
    (e : Fin 8 ↪ Fin n) (a b : Fin 4),
    (∀ v, S v → v ∈ Set.range e) →
    (∀ u v, H.Adj (e u) (e v) →
      WagnerRepair.twoChords (chordStart a) (chordEnd a) (chordStart b) (chordEnd b) u v = true) →
    (∀ ⦃u v⦄, H.Adj u v → S u ∧ S v) → P H S
  newPiece : ∀ {n : Nat} (H : SimpleGraph (Fin n)) (S : Fin n → Prop) (e : Fin 8 ↪ Fin n) (i : Fin 3),
    (∀ v, S v → ∃ u ∈ piece i, e u = v) →
    (∀ u v, H.Adj (e u) (e v) → completedPiece i u v = true) →
    (∀ ⦃u v⦄, H.Adj u v → S u ∧ S v) → P H S

def ChordAt {n : Nat} (H : SimpleGraph (Fin n)) (S : Fin n → Prop) : Prop :=
  ∃ (e : Fin 8 ↪ Fin n) (a b : Fin 8),
    chordEdge a b = true ∧ (∀ v, S v ↔ v ∈ Set.range e) ∧
    ∀ i j, H.Adj (e i) (e j) ↔ deleteEdge a b i j = true

def Good {n : Nat} (P : BagPlanarity) (H : SimpleGraph (Fin n)) (S : Fin n → Prop) : Prop :=
  P H S ∨ ∃ e : Fin 8 ↪ Fin n, (∀ v, S v ↔ v ∈ Set.range e) ∧
    ∀ i j, H.Adj (e i) (e j) ↔ K5Audit.wagnerAdj i j = true

structure RepairState {n : Nat} {T : Type} (G : SimpleGraph (Fin n)) (P : BagPlanarity) where
  bags : ForestBags (T := T) G
  connected : ∀ t, (G.induce (bags.cone t)).Connected
  contact : ∀ t a, a ∈ bags.adhesion t → ∃ v ∈ bags.cone t, G.Adj v a
  classes : ∀ t, Good P (bags.torso t) (bags.bag t) ∨ ChordAt (bags.torso t) (bags.bag t)

namespace RepairState
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} {P : BagPlanarity}
    (D : RepairState (T := T) G P)

abbrev Bad := {t : T // ¬ Good P (D.bags.torso t) (D.bags.bag t)}

noncomputable def badFintype : Fintype D.Bad := by
  classical
  letI := Fintype.ofSurjective D.bags.home D.bags.leaders
  infer_instance

noncomputable def badCount : Nat := @Fintype.card _ D.badFintype

noncomputable def finalPieces (done : ∀ t, Good P (D.bags.torso t) (D.bags.bag t)) :
    SanePieces (T := T) G P := by
  classical
  let tag (t : T) := if P (D.bags.torso t) (D.bags.bag t) then Kind.planar else Kind.wagner
  let B := { D.bags with kind := tag }
  have desc {t u : T} : B.Descends t u ↔ D.bags.Descends t u := by
    constructor
    · intro h
      induction h with
      | self => exact .self _
      | down _ dep ih => exact .down ih dep
    · intro h
      induction h with
      | self => exact .self _
      | down _ dep ih => exact .down ih dep
  have cone (t : T) : B.cone t = D.bags.cone t := Set.ext (fun _ => desc)
  refine ⟨B,fun t => by rw [cone]; exact D.connected t,?_,?_,?_⟩
  · intro t a ha
    rw [cone]
    exact D.contact t a ha
  · intro t h
    change tag t = .wagner at h
    by_cases p : P (D.bags.torso t) (D.bags.bag t)
    · simp [tag,p] at h
    · exact (done t).resolve_left p
  · intro t h
    change tag t = .planar at h
    by_cases p : P (D.bags.torso t) (D.bags.bag t)
    · exact p
    · simp [tag,p] at h

private noncomputable def repair {pivot : T}
    (atChord : ChordAt (D.bags.torso pivot) (D.bags.bag pivot)) :
    ChordTorso D.bags.toRooted pivot := by
  classical
  exact Classical.choice (by
    obtain ⟨e,a,b,chord,vertices,edges⟩ := atChord
    exact ⟨repairForest D.bags pivot e a b chord vertices edges⟩)

theorem decrease (finite : FiniteWagnerPlanarity P) (b : D.Bad) :
    ∃ (U : Type) (E : RepairState (T := U) G P), E.badCount < D.badCount := by
  classical
  let pivot := b.val
  let C := D.repair ((D.classes pivot).resolve_left b.property)
  let R := C.refined.raw
  let tag : T ⊕ C.Leaf → Kind := fun _ => .planar
  let F := R.split tag
  have newFlat (s : R.Node) (new : BagReplacement.origin (pivot := pivot) s.1 = pivot) :
      P (F.torso s) (F.bag s) := by
    refine finite.newPiece _ _ C.emb (C.newIndex s.1) ?_ ?_ (fun {_ _} e => ⟨e.2.1,e.2.2.1⟩)
    · intro v mv
      have h := R.split_bag_sub tag s mv
      have mem := (C.refined.raw_bag_eq s.1 v).mp h
      rw [C.refined_bag new] at mem
      exact Finset.mem_map.mp mem
    · intro u v e
      apply C.refined_torso_le new u v
      rw [← C.refined.raw_torso_eq]
      exact R.split_torso_le tag s e
  have old (s : R.Node) (t : T) (atOld : s.1 = .inl t) (neq : t ≠ pivot) :
      F.torso s = D.bags.torso t ∧ F.bag s = D.bags.bag t := by
    have h := old_stable C D.connected D.contact t
    have eq := R.whole_unique h atOld
    rw [eq]
    refine ⟨unaffected_after_split C tag D.connected D.contact t neq,?_⟩
    funext v
    apply propext
    rw [R.whole_bag tag h, C.refined.raw_bag_eq]
    change v ∈ C.replacement.bag (.inl t) ↔ _
    simpa [BagReplacement.bag,neq] using D.bags.toRaw.mem_bagFinset t v
  have classify (s : R.Node) :
      Good P (F.torso s) (F.bag s) ∨ ChordAt (F.torso s) (F.bag s) := by
    by_cases fresh : BagReplacement.origin (pivot := pivot) s.1 = pivot
    · exact Or.inl (Or.inl (newFlat s fresh))
    · cases h : s.1 with
      | inr l => exact (fresh (by rw [h]; rfl)).elim
      | inl t =>
        have ne : t ≠ pivot := fun e => fresh (by rw [h]; exact e)
        obtain ⟨torso,bag⟩ := old s t h ne
        rw [torso,bag]
        exact D.classes t
  let E : RepairState (T := R.Node) G P :=
    ⟨F,R.split_sane_connected tag,R.split_sane_contact tag,classify⟩
  refine ⟨R.Node,E,?_⟩
  have images (s : E.Bad) : ∃ t : D.Bad, t.val ≠ pivot ∧ s.val.1 = .inl t.val := by
    have fresh : BagReplacement.origin (pivot := pivot) s.val.1 ≠ pivot :=
      fun h => s.property (Or.inl (newFlat s.val h))
    cases h : s.val.1 with
    | inr l => exact (fresh (by rw [h]; rfl)).elim
    | inl t =>
      have ne : t ≠ pivot := fun e => fresh (by rw [h]; exact e)
      obtain ⟨torso,bag⟩ := old s.val t h ne
      have nb : ¬ Good P (D.bags.torso t) (D.bags.bag t) :=
        fun good => s.property (by change Good P (F.torso s.val) (F.bag s.val); rwa [torso,bag])
      exact ⟨⟨t,nb⟩,ne,rfl⟩
  let f (s : E.Bad) : D.Bad := Classical.choose (images s)
  have image (s : E.Bad) := Classical.choose_spec (images s)
  have inj : Function.Injective f := by
    intro s t eq
    apply Subtype.ext
    have h := old_stable C D.connected D.contact (f s).val
    exact (R.whole_unique h (image s).2).trans
      (R.whole_unique h ((image t).2.trans (congrArg (fun q : D.Bad => Sum.inl q.val) eq.symm))).symm
  letI := E.badFintype
  letI := D.badFintype
  exact Fintype.card_lt_of_injective_of_not_mem (b := b) f inj (by
    rintro ⟨s,eq⟩
    exact (image s).1 (congrArg Subtype.val eq))

include D in
theorem normalize (finite : FiniteWagnerPlanarity P) :
    ∃ U : Type, Nonempty (SanePieces (T := U) G P) := by
  classical
  let feasible (k : Nat) :=
    ∃ (U : Type) (E : RepairState (T := U) G P), E.badCount = k
  have exists_feasible : ∃ k, feasible k := ⟨D.badCount,T,D,rfl⟩
  obtain ⟨U,E,count⟩ := Nat.find_spec exists_feasible
  have all : ∀ t, Good P (E.bags.torso t) (E.bags.bag t) := by
    intro t
    by_contra bad
    obtain ⟨V,F,drop⟩ := E.decrease finite ⟨t,bad⟩
    have minimal := Nat.find_min' exists_feasible
      (show feasible F.badCount from ⟨V,F,rfl⟩)
    omega
  exact ⟨U,⟨E.finalPieces all⟩⟩

end RepairState

theorem classify_subwagner {P : BagPlanarity} (finite : FiniteWagnerPlanarity P)
    {n : Nat} (H : SimpleGraph (Fin n)) (S : Fin n → Prop)
    (support : ∀ ⦃u v⦄, H.Adj u v → S u ∧ S v)
    (sub : SubWagner H S) : Good P H S ∨ ChordAt H S := by
  obtain ⟨e,mem,edges⟩ := sub
  rcases subgraph_cases (fun u v => H.Adj (e u) (e v)) (fun {_ _} h => H.symm h) edges with
    full | ⟨a,b,cycle,cut⟩ | ⟨a,cut⟩ | ⟨a,b,cut⟩
  · have next : ∀ i : Fin 8, K5Audit.wagnerAdj i (i+1) = true := by decide
    exact Or.inl (Or.inr ⟨e,fun v => ⟨mem v,by
      rintro ⟨i,rfl⟩
      exact (support (full _ _ (next i))).1⟩,fun i j => ⟨edges i j,full i j⟩⟩)
  · exact Or.inl (Or.inl (finite.cutCycle H S e a b mem cycle cut support))
  · have chord : ∀ i : Fin 4, chordEdge (chordStart i) (chordEnd i) = true := by decide
    have next : ∀ (i : Fin 4) (j : Fin 8), deleteEdge (chordStart i) (chordEnd i) j (j+1) = true := by decide
    exact Or.inr ⟨e,chordStart a,chordEnd a,chord a,fun v => ⟨mem v,by
      rintro ⟨i,rfl⟩
      exact (support ((cut _ _).mpr (next a i))).1⟩,cut⟩
  · exact Or.inl (Or.inl (finite.twoChords H S e a b mem cut support))

/-- All chord deletions can be repaired before merging, using only
the supplied initial clique-sum existence and finite template planarity. -/
theorem sane_of_wagner_source (P : BagPlanarity) (restrict : PlanarityRestriction P)
    (finite : FiniteWagnerPlanarity P) (source : WagnerSourceExistence P) :
    SaneWagnerExistence P := by
  intro n G free
  obtain ⟨T,D,classes⟩ := split_classified_of_wagner_source P restrict source n G free
  let tag : T → Kind := fun _ => .planar
  let E : RepairState (T := D.raw.Node) G P :=
    ⟨D.raw.split tag,D.raw.split_sane_connected tag,D.raw.split_sane_contact tag,fun s => by
      rcases classes s with flat | wagner
      · exact Or.inl (Or.inl flat)
      · exact classify_subwagner finite _ _ (fun {_ _} e => ⟨e.2.1,e.2.2.1⟩) wagner⟩
  exact E.normalize finite

#print axioms RepairState.decrease
#print axioms sane_of_wagner_source
end K5Audit.Local.WagnerRepair
