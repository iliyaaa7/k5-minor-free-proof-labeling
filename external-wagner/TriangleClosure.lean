import TriangleFacial
import ReversePlaneMap
import BookObstruction
import WagnerObstructionSource

namespace K5Audit.Local.ExternalWagner

open Equiv SimpleGraph LeanPool.K5MinorFreeChoosability

private theorem oriented_faces {V : Type} [Finite V] {G : SimpleGraph V}
    (M : PlaneMap G) (t : Fin 3 ↪ V)
    (clique : ∀ i j, i ≠ j → G.Adj (t i) (t j))
    (X : Set V) (out : ∀ i, t i ∉ X) (conn : ConnSet G X)
    (cover : ∀ d : G.Dart, d.fst ∈ Set.range t ∨ d.fst ∈ X) :
    (∃ (P : PlaneMap G) (a : Fin 3 ↪ G.Dart), (∀ i, (a i).snd = t i) ∧
      ∀ i : Fin 3, P.facePerm (a i) = a (i + 1)) ∧
    (∃ (P : PlaneMap G) (b : Fin 3 ↪ G.Dart), (∀ i, (b i).snd = t i) ∧
      ∀ i : Fin 3, P.facePerm (b i) = b (i - 1)) := by
  classical
  have asThree (x : V) :
      x ∈ Set.range t ↔ x = t 0 ∨ x = t 1 ∨ x = t 2 := by
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  let p : G.Dart := ⟨(t 0,t 1),clique 0 1 (by decide)⟩
  let q : G.Dart := ⟨(t 1,t 2),clique 1 2 (by decide)⟩
  let r : G.Dart := ⟨(t 2,t 0),clique 2 0 (by decide)⟩
  let a' (i : Fin 3) : G.Dart := if i=0 then r else if i=1 then p else q
  let b' (i : Fin 3) : G.Dart := if i=0 then p.symm else if i=1 then q.symm else r.symm
  have ha (i : Fin 3) : (a' i).snd = t i := by
    fin_cases i <;> rfl
  have hb (i : Fin 3) : (b' i).snd = t i := by
    fin_cases i <;> rfl
  let a : Fin 3 ↪ G.Dart := ⟨a',fun i j h => t.injective
    ((ha i).symm.trans ((congrArg (fun d : G.Dart => d.snd) h).trans (ha j)))⟩
  let b : Fin 3 ↪ G.Dart := ⟨b',fun i j h => t.injective
    ((hb i).symm.trans ((congrArg (fun d : G.Dart => d.snd) h).trans (hb j)))⟩
  have faces := triangle_facial_of_connected_exterior M p.adj q.adj r.adj X (out 0) (out 1)
    (out 2) conn (fun d _ => (cover d.symm).imp (asThree d.snd).mp id)
    (fun d => (cover d).imp (asThree d.fst).mp id)
  change (M.facePerm p = q ∧ M.facePerm q = r ∧ M.facePerm r = p) ∨
    (M.facePerm p.symm = r.symm ∧ M.facePerm q.symm = p.symm ∧
      M.facePerm r.symm = q.symm) at faces
  have positive (P : PlaneMap G)
      (hp : P.facePerm p = q) (hq : P.facePerm q = r) (hr : P.facePerm r = p) :
      ∃ (P : PlaneMap G) (a : Fin 3 ↪ G.Dart), (∀ i, (a i).snd = t i) ∧
        ∀ i : Fin 3, P.facePerm (a i) = a (i+1) := by
    refine ⟨P,a,ha,?_⟩
    intro i
    fin_cases i
    · exact hr
    · exact hp
    · exact hq
  have negative (P : PlaneMap G)
      (hp : P.facePerm p.symm = r.symm) (hq : P.facePerm q.symm = p.symm)
      (hr : P.facePerm r.symm = q.symm) :
      ∃ (P : PlaneMap G) (b : Fin 3 ↪ G.Dart), (∀ i, (b i).snd = t i) ∧
        ∀ i : Fin 3, P.facePerm (b i) = b (i-1) := by
    refine ⟨P,b,hb,?_⟩
    intro i
    fin_cases i
    · exact hp
    · exact hq
    · exact hr
  rcases faces with ⟨hp,hq,hr⟩ | ⟨hp,hq,hr⟩
  · exact ⟨positive M hp hq hr,
      negative (reversePlaneMap M) (reverse_face M hr) (reverse_face M hp) (reverse_face M hq)⟩
  · exact ⟨positive (reversePlaneMap M) (by simpa using reverse_face M hq)
      (by simpa using reverse_face M hr) (by simpa using reverse_face M hp),
      negative M hp hq hr⟩

/-- This discharges the geometric triangle-gluing premise of the unified verifier. -/
theorem connected_triangle_glue : ConnectedTriangleGlue SupportedObstructionPlanarity := by
  classical
  intro n A B left right S hA hB shared clickA clickB three connA connB
  have size : Fintype.card {v // v ∈ S} = 3 := (Fintype.card_coe S).trans three
  let eq : Fin 3 ≃ {v // v ∈ S} := (Fintype.equivFinOfCardEq size).symm
  let t : Fin 3 ↪ Fin n := eq.toEmbedding.trans (Function.Embedding.subtype (fun v => v ∈ S))
  have inSet (v : Fin n) : v ∈ Set.range t ↔ v ∈ S := by
    constructor
    · rintro ⟨i,rfl⟩
      exact (eq i).property
    · intro hv
      refine ⟨eq.symm ⟨v,hv⟩,?_⟩
      exact congrArg Subtype.val (eq.apply_symm_apply ⟨v,hv⟩)
  have cliqueA (i j : Fin 3) (neq : i ≠ j) : A.Adj (t i) (t j) :=
    clickA (t i) (inSet _ |>.mp ⟨i,rfl⟩) (t j) (inSet _ |>.mp ⟨j,rfl⟩) (fun h => neq (t.injective h))
  have cliqueB (i j : Fin 3) (neq : i ≠ j) : B.Adj (t i) (t j) :=
    clickB (t i) (inSet _ |>.mp ⟨i,rfl⟩) (t j) (inSet _ |>.mp ⟨j,rfl⟩) (fun h => neq (t.injective h))
  have cover {G : SimpleGraph (Fin n)} {support : Fin n → Prop}
      (supported : ∀ ⦃u v⦄, G.Adj u v → support u ∧ support v) (d : G.Dart) :
      d.fst ∈ Set.range t ∨ d.fst ∈ ({v | support v ∧ v ∉ S} : Set (Fin n)) := by
    by_cases h : d.fst ∈ S
    · exact Or.inl ((inSet _).mpr h)
    · exact Or.inr ⟨(supported d.adj).1,h⟩
  have out (support : Fin n → Prop) (i : Fin 3) :
      t i ∉ ({v | support v ∧ v ∉ S} : Set (Fin n)) :=
    fun h => h.2 ((inSet _).mp ⟨i,rfl⟩)
  have common (v : Fin n) : (∃ u, A.Adj v u) ∧ (∃ u, B.Adj v u) ↔ v ∈ Set.range t := by
    constructor
    · rintro ⟨⟨u,hu⟩,⟨w,hw⟩⟩
      exact (inSet _).mpr ((shared _).mp ⟨(hA.2 hu).1,(hB.2 hw).1⟩)
    · rintro ⟨i,rfl⟩
      let j : Fin 3 := if i=0 then 1 else 0
      have neq : i ≠ j := by
        fin_cases i <;> decide
      exact ⟨⟨t j,cliqueA i j neq⟩,⟨t j,cliqueB i j neq⟩⟩
  obtain ⟨MA⟩ := rotation_of_obstructions hA.1
  obtain ⟨MB⟩ := rotation_of_obstructions hB.1
  obtain ⟨PA,a,headA,faceA⟩ := (oriented_faces MA t cliqueA _ (out left)
    ((connSet_iff_induce_connected _ _).mpr connA) (cover hA.2)).1
  obtain ⟨PB,b,headB,faceB⟩ := (oriented_faces MB t cliqueB _ (out right)
    ((connSet_iff_induce_connected _ _).mpr connB) (cover hB.2)).2
  refine ⟨rotation_to_obstructions (planar_union_of_facial_triangles PA PB t common cliqueA
    a b headA headB faceA faceB),?_⟩
  intro u v edge
  rcases (SimpleGraph.sup_adj _ _ _ _).mp edge with e | e
  · exact ⟨Or.inl (hA.2 e).1,Or.inl (hA.2 e).2⟩
  · exact ⟨Or.inr (hB.2 e).1,Or.inr (hB.2 e).2⟩

#print axioms connected_triangle_glue
end K5Audit.Local.ExternalWagner
