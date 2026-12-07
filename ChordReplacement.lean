import BagReplacement
import WagnerRepair

namespace K5Audit.Local.WagnerRepair

/-- One old torso, with its vertices indexed so that the missing chord
has endpoints 0 and 4. -/
structure ChordTorso {n : Nat} {T : Type} {G : SimpleGraph (Fin n)}
    (D : RootedTreeBags (T := T) G) (pivot : T) where
  emb : Fin 8 ↪ Fin n
  bag_iff : ∀ v, v ∈ D.bag pivot ↔ v ∈ Set.range emb
  edge_iff : ∀ i j, (D.completedTorso pivot).Adj (emb i) (emb j) ↔ deleteEdge 0 4 i j = true

namespace ChordTorso
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)}
  {D : RootedTreeBags (T := T) G} {pivot : T} (C : ChordTorso D pivot)

/-- Renumber the endpoints of any deleted Wagner chord to 0 and 4. -/
def ofChord (e : Fin 8 ↪ Fin n) (a b : Fin 8) (removed : chordEdge a b = true)
    (vertices : ∀ v, v ∈ D.bag pivot ↔ v ∈ Set.range e)
    (adj : ∀ i j, (D.completedTorso pivot).Adj (e i) (e j) ↔ deleteEdge a b i j = true) :
    ChordTorso D pivot where
  emb := ⟨e ∘ rotateVertex a,e.injective.comp (rotate_bijective a).1⟩
  bag_iff := by
    intro v
    rw [vertices]
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := (rotate_bijective a).2 i
      exact ⟨j,congrArg e hj⟩
    · rintro ⟨i,rfl⟩
      exact ⟨rotateVertex a i,rfl⟩
  edge_iff := by
    intro i j
    change (D.completedTorso pivot).Adj (e (rotateVertex a i)) (e (rotateVertex a j)) ↔
      deleteEdge 0 4 i j = true
    rw [adj]
    have eq := rotate_delete a 4 i j
    rw [(chord_rotation a b removed).1,(chord_rotation a b removed).2] at eq
    rw [eq]

def liftedPiece (i : Fin 3) : Finset (Fin n) := (piece i).map C.emb

theorem mem_piece {i : Fin 3} {v : Fin 8} :
    C.emb v ∈ C.liftedPiece i ↔ v ∈ piece i := Finset.mem_map' C.emb

private theorem lift_sub (i : Fin 3) : C.liftedPiece i ⊆ D.bag pivot := by
  intro v mem
  obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp mem
  exact (C.bag_iff _).mpr ⟨u,rfl⟩

private theorem old_clique_lift (S : Finset (Fin n))
    (inside : S ⊆ D.bag pivot) (clique : Triangle.Clique (D.completedTorso pivot).Adj S) :
    ∃ i, S ⊆ C.liftedPiece i := by
  classical
  let pre := Finset.univ.filter (fun v => C.emb v ∈ S)
  have fits : Triangle.Clique (fun u v => deleteEdge 0 4 u v = true) pre := by
    intro u um v vm ne
    exact (C.edge_iff u v).mp (clique _ (Finset.mem_filter.mp um).2
      _ (Finset.mem_filter.mp vm).2 (fun eq => ne (C.emb.injective eq)))
  obtain ⟨i,sub⟩ := old_clique_fits pre fits
  refine ⟨i,?_⟩
  intro v mem
  obtain ⟨u,rfl⟩ := (C.bag_iff v).mp (inside mem)
  exact C.mem_piece.mpr (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem⟩))

private theorem own_clique : Triangle.Clique (D.completedTorso pivot).Adj (D.adhesion pivot) :=
  fun u um v vm ne => ⟨ne,(D.bag_eq _ _).mpr (Or.inr um),
    (D.bag_eq _ _).mpr (Or.inr vm),Or.inr (Or.inl ⟨um,vm⟩)⟩

private theorem incoming_fits : ∃ i, D.adhesion pivot ⊆ C.liftedPiece i :=
  C.old_clique_lift _ (fun _ hv => (D.bag_eq _ _).mpr (Or.inr hv)) (own_clique (D := D) (pivot := pivot))

noncomputable def centerIndex : Fin 3 := Classical.choose C.incoming_fits

abbrev Leaf := {i : Fin 3 // i ≠ C.centerIndex}

private theorem outgoing_fits (c : T) (dep : D.depth c ≠ 0) (par : D.parent c = pivot) :
    ∃ i, D.adhesion c ⊆ C.liftedPiece i := by
  have parentBag : D.adhesion c ⊆ D.bag pivot := by
    rw [D.adhesion_eq dep,par]
    exact Finset.inter_subset_right
  exact C.old_clique_lift _ parentBag (fun u um v vm ne =>
    ⟨ne,parentBag um,parentBag vm,Or.inr (Or.inr ⟨c,dep,par,um,vm⟩)⟩)

private noncomputable def attachment (c : T) : Option C.Leaf := by
  classical
  exact if h : D.depth c ≠ 0 ∧ D.parent c = pivot then
    let i := Classical.choose (C.outgoing_fits c h.1 h.2)
    if p : i = C.centerIndex then none else some ⟨i,p⟩
  else none

theorem lifted_overlap {i j : Fin 3} (ne : i ≠ j) :
    C.liftedPiece i ∩ C.liftedPiece j = separator.map C.emb := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨x,xin,rfl⟩ := Finset.mem_map.mp (Finset.mem_inter.mp h).1
    have both := Finset.mem_inter.mpr ⟨xin,C.mem_piece.mp (Finset.mem_inter.mp h).2⟩
    rw [piece_overlap i j ne] at both
    exact Finset.mem_map.mpr ⟨x,both,rfl⟩
  · intro h
    obtain ⟨x,xin,rfl⟩ := Finset.mem_map.mp h
    have both : x ∈ piece i ∩ piece j := by rwa [piece_overlap i j ne]
    exact Finset.mem_inter.mpr ⟨C.mem_piece.mpr (Finset.mem_inter.mp both).1,
      C.mem_piece.mpr (Finset.mem_inter.mp both).2⟩

noncomputable def replacement : BagReplacement (L := C.Leaf) D pivot where
  center := C.liftedPiece C.centerIndex
  leaf := fun i => C.liftedPiece i.val
  attach := C.attachment
  center_sub := C.lift_sub _
  leaf_sub := fun i => C.lift_sub i.val
  cover := by
    intro v mem
    obtain ⟨u,rfl⟩ := (C.bag_iff v).mp mem
    obtain ⟨i,hi⟩ := piece_cover u
    by_cases eq : i = C.centerIndex
    · exact Or.inl (C.mem_piece.mpr (eq ▸ hi))
    · exact Or.inr ⟨⟨i,eq⟩,C.mem_piece.mpr hi⟩
  edge_cover := by
    intro u v edge
    obtain ⟨a,rfl⟩ := (C.bag_iff u).mp edge.2.1
    obtain ⟨b,rfl⟩ := (C.bag_iff v).mp edge.2.2.1
    obtain ⟨i,ha,hb⟩ := piece_cover_edge a b ((C.edge_iff a b).mp edge)
    by_cases eq : i = C.centerIndex
    · exact Or.inl ⟨C.mem_piece.mpr (eq ▸ ha),C.mem_piece.mpr (eq ▸ hb)⟩
    · exact Or.inr ⟨⟨i,eq⟩,C.mem_piece.mpr ha,C.mem_piece.mpr hb⟩
  common := by
    intro i j ne v ha hb
    have h := Finset.mem_inter.mpr ⟨ha,hb⟩
    rw [C.lifted_overlap (fun e => ne (Subtype.ext e))] at h
    obtain ⟨w,sep,rfl⟩ := Finset.mem_map.mp h
    exact C.mem_piece.mpr (Finset.mem_union_left _ sep)
  inner_width := by
    intro i
    rw [C.lifted_overlap i.property,Finset.card_map,separator_card]
  incoming := Classical.choose_spec C.incoming_fits
  outgoing := by
    classical
    intro c dep par
    have h : D.depth c ≠ 0 ∧ D.parent c = pivot := ⟨dep,par⟩
    have chosen := Classical.choose_spec (C.outgoing_fits c dep par)
    unfold attachment
    rw [dif_pos h]
    dsimp only
    split
    · rename_i e
      change D.adhesion c ⊆ C.liftedPiece C.centerIndex
      simpa only [e] using chosen
    · exact chosen

noncomputable abbrev refined := C.replacement.rooted

noncomputable def newIndex (x : T ⊕ C.Leaf) : Fin 3 := x.elim (fun _ => C.centerIndex) Subtype.val

theorem refined_bag {x : T ⊕ C.Leaf}
    (atPivot : BagReplacement.origin (pivot := pivot) x = pivot) :
    C.refined.bag x = C.liftedPiece (C.newIndex x) := by
  classical
  cases x with
  | inl t =>
    change t = pivot at atPivot
    subst t
    change C.replacement.bag (.inl pivot) = C.liftedPiece C.centerIndex
    simp [BagReplacement.bag,replacement]
  | inr i => rfl

theorem refined_torso_le {x : T ⊕ C.Leaf}
    (atPivot : BagReplacement.origin (pivot := pivot) x = pivot) (u v : Fin 8)
    (edge : (C.refined.completedTorso x).Adj (C.emb u) (C.emb v)) :
    completedPiece (C.newIndex x) u v = true := by
  apply decide_eq_true
  refine ⟨fun eq => edge.1 (congrArg C.emb eq),?_,?_,?_⟩
  · exact C.mem_piece.mp (C.refined_bag atPivot ▸ edge.2.1)
  · exact C.mem_piece.mp (C.refined_bag atPivot ▸ edge.2.2.1)
  · rcases C.replacement.new_torso_sources atPivot edge with old | ⟨l,a,b⟩
    · exact Or.inl ((C.edge_iff u v).mp old)
    · change C.emb u ∈ C.liftedPiece l.val ∩ C.liftedPiece C.centerIndex at a
      change C.emb v ∈ C.liftedPiece l.val ∩ C.liftedPiece C.centerIndex at b
      rw [C.lifted_overlap l.property] at a b
      exact Or.inr ⟨(Finset.mem_map' C.emb).mp a,(Finset.mem_map' C.emb).mp b⟩

/-- The actual refined torso, with the vertices of the old bag indexed
by the Wagner template, inherits the two-page drawing. -/
theorem refined_noncrossing {x : T ⊕ C.Leaf}
    (atPivot : BagReplacement.origin (pivot := pivot) x = pivot) :
    ∃ page : Fin 8 → Fin 8 → Bool, ∀ a b c d : Fin 8,
      (C.refined.completedTorso x).Adj (C.emb a) (C.emb b) →
      (C.refined.completedTorso x).Adj (C.emb c) (C.emb d) →
      a < c → c < b → b < d → page a b ≠ page c d := by
  refine ⟨piecePage (C.newIndex x),?_⟩
  intro a b c d ab cd ac cb bd
  exact pieces_noncrossing (C.newIndex x) a b c d
    (C.refined_torso_le atPivot a b ab) (C.refined_torso_le atPivot c d cd) ac cb bd

theorem unaffected_torso_eq {t : T} (hp : t ≠ pivot) :
    C.refined.completedTorso (.inl t) = D.completedTorso t :=
  C.replacement.outside_torso_eq hp

#print axioms ofChord
#print axioms replacement
#print axioms refined_torso_le
#print axioms refined_noncrossing
#print axioms unaffected_torso_eq
end ChordTorso
end K5Audit.Local.WagnerRepair
