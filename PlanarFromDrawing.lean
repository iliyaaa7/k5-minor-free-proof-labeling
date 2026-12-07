import GeometricTour
import NormalizedAssembly

namespace K5Audit.Local
open Target SimpleGraph

private theorem log_mono {m n : Nat} (le : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases hz : m = 0
  · simp [hz]
  · exact (Nat.le_log2 (by omega : n ≠ 0)).mpr ((Nat.log2_self_le hz).trans le)

namespace DrawnTour
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable (D : DrawnTour G)

include D in
theorem torso_codes (n exponent : Nat) (ambient : Fintype.card V ≤ n) (id : V → Nat)
    (ids : Function.Injective id) (bounded : ∀ v, id v ≤ (n+1)^exponent)
    (degree : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ 5) :
    ∃ code : V → Bits,
      (∀ v, (code v).length ≤ (24 * max 3 (max (exponent+3) 590)) * (Nat.log2 (n+1)+1)) ∧
      ∀ v (xs : List V), xs.Nodup → (∀ u, u ∈ xs ↔ G.Adj v u) →
        checkTorso rankedTourVerifier (id v) (code v) (xs.map (fun u => (id u,code u))) = true := by
  classical
  obtain ⟨payload,accept⟩ := D.certifies degree
  let data := D.tree.numbering id payload
  let code v := false :: encodeNumbering (data v)
  have mBound : D.tree.graphSize ≤ n := by rwa [D.tree.graphSize_eq_card]
  let k := graphBudget (exponent+2) 590 n
  have kpos : 0 < k := by have := graphBudget_min (exponent+2) 590 n; omega
  have pow := (graphBudget_bounds (exponent+2) 590 n).1
  have square : 2*n+1 ≤ (n+1)^2 := by
    rw [pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_add]
    simp; omega
  have wide : 2*n+1 < 2^k :=
    (square.trans (Nat.pow_le_pow_right (by omega : 0 < n+1) (by omega : 2 ≤ exponent+2))).trans_lt pow
  have idFit (u : V) : id u < 2^k :=
    ((bounded u).trans (Nat.pow_le_pow_right (by omega : 0 < n+1) (by omega : exponent ≤ exponent+2))).trans_lt pow
  refine ⟨code,?_,?_⟩
  · intro v
    have low := D.tree.last_depth v
    have contour := D.tree.graphSize_contour
    have range := D.tree.numbering_bounds v
    have posCount : 0 < D.tree.vertexCount v := by simp [TourTree.vertexCount]
    have posRank := D.tree.rank_positive v
    have len : (payload v).length ≤ k := by
      have l := log_mono (Nat.add_le_add_right mBound 1)
      exact ((accept v).1.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right l 1))).trans
        (graphBudget_bounds (exponent+2) 590 n).2
    have parent : ∀ p, (data v).parent = some p → p < 2^k := by
      intro p eq
      by_cases r : v = D.tree.root
      · simp [data,TourTree.numbering,r] at eq
      · have same : id (D.tree.parent v) = p := by simpa [data,TourTree.numbering,r] using eq
        exact same ▸ idFit (D.tree.parent v)
    have hold := encodeNumbering_length kpos (data v) (idFit D.tree.root) parent
      (show D.tree.depth v < 2^k from lt_of_le_of_lt (by omega) wide)
      (show D.tree.graphSize < 2^k from lt_of_le_of_lt (by omega) wide)
      (show D.tree.vertexCount v < 2^k from lt_of_le_of_lt (by omega) wide)
      (show D.tree.vertexRank v < 2^k from lt_of_le_of_lt (by omega) wide) len
    simpa only [code,k,graphBudget,Nat.mul_assoc,show exponent+2+1 = exponent+3 by omega] using hold
  · intro v xs nodup actual
    have child (u : V) (h : u ∈ D.tree.children v) : u ∈ xs := (actual u).mpr (D.tree_edge v u h)
    have parent (ne : v ≠ D.tree.root) : D.tree.parent v ∈ xs := by
      exact (actual _).mpr (G.symm (D.tree_edge _ _ ((D.tree.children_exact _ _).mpr ⟨ne,rfl⟩)))
    have pre := D.tree.numbering_honest id ids payload v xs child parent nodup
    let rank := D.tree.vertexRank
    let key (a b : V) := decide (rank a ≤ rank b)
    let ordered := xs.mergeSort key
    have perm : ordered.Perm xs := List.mergeSort_perm xs key
    have listed : numberedView (xs.map (fun w => (id w,data w))) =
        ordered.map (fun w => (rank w,payload w)) := by
      unfold numberedView
      simp only [List.map_map,Function.comp_def]
      exact (List.map_mergeSort (r := key) (f := fun u => (rank u,payload u)) (fun _ _ _ _ => rfl)).symm
    have correct := (accept v).2 ordered (perm.nodup_iff.mpr nodup)
      (fun u => (perm.mem_iff).trans (actual u))
    have good := planar_accepts_numbered rankedTourVerifier (id v) (data v)
      (xs.map (fun u => (id u,data u))) pre (by rw [listed]; exact correct)
    simpa only [List.map_map,Function.comp_def,data,code] using good

end DrawnTour

/-- Planarity in terms of spanning-tree contour embeddings of the
components, with the subgraph degree bound used for packet donation. -/
noncomputable def ContourPlanarity : BagPlanarity := fun {n} G support => by
  classical
  exact ∃ component : Fin n → Fin n,
    (∀ ⦃u v⦄, G.Adj u v → component u = component v) ∧
    ∀ c : Fin n,
      let S : Set (Fin n) := {v | support v ∧ component v = c}
      Nonempty S → Nonempty (DrawnTour (G.induce S)) ∧
        (∀ X : Finset S, X.Nonempty →
          ∃ v ∈ X, (X.filter (fun u => (G.induce S).Adj v u)).card ≤ 5)

theorem planarTorsoCompleteness_contour : PlanarTorsoCompleteness ContourPlanarity rankedTourVerifier := by
  classical
  intro exponent
  refine ⟨24 * max 3 (max (exponent+3) 590),?_⟩
  intro n G bag id injective bounded inside witness
  obtain ⟨component,edgeKey,drawings⟩ := witness
  let S (c : Fin n) : Set (Fin n) := {v | bag v ∧ component v = c}
  let H (c : Fin n) := G.induce (S c)
  let F := 24 * max 3 (max (exponent+3) 590)
  let limit := F * (Nat.log2 (n+1)+1)
  have forComponent (c : Fin n) : ∃ cert : S c → Bits, (∀ v, (cert v).length ≤ limit) ∧
      ∀ v (xs : List (S c)), xs.Nodup → (∀ u, u ∈ xs ↔ (H c).Adj v u) →
        checkTorso rankedTourVerifier (id v.val) (cert v)
          (xs.map (fun u => (id u.val,cert u))) = true := by
    by_cases populated : Nonempty (S c)
    · obtain ⟨⟨D⟩,low⟩ := drawings c populated
      have card : Fintype.card (S c) ≤ n := by
        simpa using Fintype.card_le_of_injective (fun v : S c => v.val) Subtype.val_injective
      exact D.torso_codes n exponent card (fun v => id v.val)
        (injective.comp Subtype.val_injective) (fun v => bounded v.val) low
    · have empty (v : S c) : False := populated ⟨v⟩
      exact ⟨fun v => (empty v).elim,fun v => (empty v).elim,fun v => (empty v).elim⟩
  choose cert len ok using forComponent
  let atVertex (v : Fin n) : Bits := if p : bag v then cert (component v) ⟨v,p,rfl⟩ else []
  let atId (number : Nat) : Bits :=
    if h : ∃ v, id v = number then atVertex (Classical.choose h) else []
  have vertex (v : Fin n) : atId (id v) = atVertex v := by
    have h : ∃ u, id u = id v := ⟨v,rfl⟩
    have equal := injective (Classical.choose_spec h)
    simp only [atId,dif_pos h,equal]
  refine ⟨atId,?_,?_⟩
  · intro v
    rw [vertex]
    by_cases p : bag v
    · simpa only [atVertex,dif_pos p] using len (component v) ⟨v,p,rfl⟩
    · simp [atVertex,p]
  · intro v bv ms nodup sorted exactView
    let c := component v
    let here : S c := ⟨v,bv,rfl⟩
    have alongKey (d : Fin n) (w : Fin n) (p : bag w) (e : component w = d) :
        atVertex w = cert d ⟨w,p,e⟩ := by
      subst d
      simp [atVertex,p]
    have identify (u : S c) : atId (id u.val) = cert c u := by
      rw [vertex]
      exact alongKey c u.val u.property.1 u.property.2
    let getVertex (r : Nat) : S c :=
      if h : ∃ w : S c, id w.val = r then Classical.choose h else here
    have locate (u : S c) : getVertex (id u.val) = u := by
      have h : ∃ w : S c, id w.val = id u.val := ⟨u,rfl⟩
      exact Subtype.ext (injective (by simpa only [getVertex,dif_pos h] using Classical.choose_spec h))
    let xs := ms.map (fun p => getVertex p.1)
    let message (u : S c) := (id u.val,cert c u)
    have msgEq : xs.map message = ms := by
      simp only [xs,List.map_map]
      calc
        _ = ms.map _root_.id := by
          apply List.map_congr_left
          intro p pm
          obtain ⟨u,uid,edge,code⟩ := (exactView p.1 p.2).mp (Prod.eta p ▸ pm)
          let z : S c := ⟨u,(inside edge).2,(edgeKey edge).symm⟩
          have zid : id z.val = p.1 := uid
          have label : cert c z = p.2 := (identify z).symm.trans (zid ▸ code.symm)
          change message (getVertex p.1) = p
          rw [← zid,locate]
          exact Prod.ext zid label
        _ = _ := List.map_id _
    have xsNodup : xs.Nodup := List.Nodup.of_map message (by rwa [msgEq])
    have exactNeighbors (u : S c) : u ∈ xs ↔ (H c).Adj here u := by
      constructor
      · intro mem
        obtain ⟨p,pm,eq⟩ := List.mem_map.mp mem
        obtain ⟨w,wid,edge,_⟩ := (exactView p.1 p.2).mp (Prod.eta p ▸ pm)
        let z : S c := ⟨w,(inside edge).2,(edgeKey edge).symm⟩
        have zid : id z.val = p.1 := wid
        have equal : z = u := by rwa [← zid,locate] at eq
        exact equal ▸ (show (H c).Adj here z from edge)
      · intro e
        have msg := (exactView (id u.val) (cert c u)).mpr ⟨u.val,rfl,e,(identify u).symm⟩
        exact List.mem_map.mpr ⟨_,msg,locate u⟩
    have accepted := ok c here xs xsNodup exactNeighbors
    rw [msgEq] at accepted
    change checkTorso rankedTourVerifier (id here.val) (atId (id here.val)) ms = true
    rw [identify here]
    exact accepted

theorem logarithmicK5PLS_of_normalized_drawings
    (normal : NormalizedWagnerExistence ContourPlanarity) : logarithmicK5PLS :=
  logarithmicK5PLS_of_normalized ContourPlanarity normal planarTorsoCompleteness_contour

#print axioms planarTorsoCompleteness_contour
#print axioms logarithmicK5PLS_of_normalized_drawings
end K5Audit.Local
