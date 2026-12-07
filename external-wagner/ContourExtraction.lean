import ContourTransitions
import RotationDegree

namespace K5Audit.Local.ExternalWagner

open Equiv Equiv.Perm SimpleGraph LeanPool.K5MinorFreeChoosability

/-- An ordered traversal of a tree, given as a cyclic order of darts. At a
tree dart the next tail is its head. Other darts stay in the current visit. -/
def TreeContourExtraction : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G T : SimpleGraph V)
    (σ pair : Perm G.Dart) {m : Nat} (rank : G.Dart ≃ Fin m),
    0 < m → T ≤ G → T.IsTree →
    (∀ d : G.Dart, (T.Adj d.fst d.snd → pair d = d) ∧
      (¬ T.Adj d.fst d.snd → pair d = d.symm)) →
    (∀ d, (rank (σ d)).val = ((rank d).val + 1) % m) →
    (∀ d : G.Dart, (T.Adj d.fst d.snd → (σ d).fst = d.snd) ∧
      (¬ T.Adj d.fst d.snd → (σ d).fst = d.fst)) →
    ∃ C : TourTree V,
      (∀ u v, T.Adj u v ↔ u ∈ C.children v ∨ v ∈ C.children u) ∧
      (∀ d : G.Dart, contourVisit rank pair d ∈ C.slots d.fst)

/-- Contracting a plane map produces the cyclic itinerary of a spanning tree.
The untouched darts give the noncrossing chords once the visits are listed. -/
theorem connected_plane_drawings_of_tree_contour (extract : TreeContourExtraction) :
    ConnectedPlaneDrawings := by
  classical
  intro V _ _ G conn plane edges
  obtain ⟨M⟩ := plane
  obtain ⟨u,v,adj⟩ := edges
  letI : Nonempty G.Dart := ⟨⟨(u,v),adj⟩⟩
  have one : numComponents M.rot (dartSymm G) = 1 :=
    Nat.le_antisymm (numComponents_le_one_of_connected M.isRotationSystem conn)
      (one_le_numComponents M.rot (dartSymm G))
  obtain ⟨σ,α,m,rank,steps,one',face,succRank,noCross⟩ :=
    contract_to_numbered_noncrossing M.rot (dartSymm G) Dart.symm_involutive
      M.eulerDefect_eq_zero one
  obtain ⟨T,le,tree,pairs⟩ := contracted_darts_spanning_tree M conn
    ⟨u,v,adj⟩ steps one'
  have head_next (d : G.Dart) : (σ (α d)).fst = d.snd := by
    change ((σ * α) d).fst = d.snd
    rw [face]
    exact facePerm_fst M.isRotationSystem d
  have move (d : G.Dart) :
      (T.Adj d.fst d.snd → (σ d).fst = d.snd) ∧
      (¬ T.Adj d.fst d.snd → (σ d).fst = d.fst) := by
    constructor
    · intro hd
      simpa only [(pairs d).1 hd] using head_next d
    · intro hd
      have h : ¬ T.Adj d.symm.fst d.symm.snd := fun edge => hd edge.symm
      have hd' := head_next d.symm
      rw [(pairs d.symm).2 h,Dart.symm_symm] at hd'
      exact hd' 
  have positive : 0 < m := ((rank ⟨(u,v),adj⟩).isLt).pos
  obtain ⟨C,children,slots⟩ := extract G T σ α rank positive le tree pairs succRank move
  have treeEdge (v u : V) (mem : u ∈ C.children v) : G.Adj v u :=
    le ((children v u).mpr (Or.inr mem))
  have retained (d : G.Dart) (forward : d.snd ∉ C.children d.fst)
      (backward : d.fst ∉ C.children d.snd) : α d = d.symm :=
    (pairs d).2 (fun h => ((children d.fst d.snd).mp h).elim backward forward)
  exact ⟨draw_of_numbered_darts C rank α treeEdge retained slots noCross⟩

/-- The outstanding purely combinatorial step. An Euler walk traverses
each oriented edge of a tree exactly once. Its visits must be assembled
into the first-visit and last-visit intervals used by `tourSlots`. -/
def EulerTreeIntervals : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (k : Nat) (visit : Nat → V), T.IsTree → visit 1 = visit (k+1) →
    (∀ i, 1 ≤ i → i ≤ k → T.Adj (visit i) (visit (i+1))) →
    (∀ u v, T.Adj u v → ∃! i : Nat, 1 ≤ i ∧ i ≤ k ∧ visit i = u ∧ visit (i+1) = v) →
    ∃ C : TourTree V,
      (∀ u v, T.Adj u v ↔ u ∈ C.children v ∨ v ∈ C.children u) ∧
      (∀ i, 1 ≤ i → i ≤ k+1 → i ∈ C.slots (visit i))

theorem tree_contour_extraction_of_euler_intervals (intervals : EulerTreeIntervals) :
    TreeContourExtraction := by
  classical
  intro V _ _ G T σ pair m rank positive le tree pairs succRank move
  have fixed_iff (d : G.Dart) : pair d = d ↔ T.Adj d.fst d.snd := by
    refine ⟨fun h => ?_,(pairs d).1⟩
    by_contra absent
    have same := h.symm.trans ((pairs d).2 absent)
    exact d.adj.ne (congrArg (fun z : G.Dart => z.fst) same)
  obtain ⟨visit,closed,every,departures⟩ := exists_compressed_closed_walk rank σ pair
    positive succRank (fun d h => (move d).2 (fun e => h ((pairs d).1 e)))
    (fun d h => (move d).1 ((fixed_iff d).mp h))
  let k := (fixedRanks rank pair).card
  have along (i : Nat) (start : 1 ≤ i) (stop : i ≤ k) :
      T.Adj (visit i) (visit (i+1)) := by
    obtain ⟨d,⟨fixed,_,src,dst⟩,_⟩ := departures i start stop
    rw [← src,← dst]
    exact (fixed_iff d).mp fixed
  have once (u v : V) (adj : T.Adj u v) :
      ∃! i : Nat, 1 ≤ i ∧ i ≤ k ∧ visit i = u ∧ visit (i+1) = v := by
    let d : G.Dart := ⟨(u,v),le adj⟩
    let i := contourVisit rank pair d
    have fixed := (fixed_iff d).mpr adj
    have start : 1 ≤ i := by
      change 1 ≤ 1 + _
      omega
    have stop : i ≤ k := by
      have strict : ((fixedRanks rank pair).filter (· < rank d)).card < k := by
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun eq => ?_⟩
        have hit : rank d ∈ fixedRanks rank pair := by simp [fixed]
        have hit' := eq.symm ▸ hit
        simpa using hit'
      change 1 + ((fixedRanks rank pair).filter (· < rank d)).card ≤ k
      omega
    obtain ⟨e,he,_⟩ := departures i start stop
    have eq : d = e := by
      by_contra different
      have unequal : rank d ≠ rank e := fun h => different (rank.injective h)
      rcases lt_or_gt_of_ne unequal with before | after
      · exact (Nat.ne_of_lt (contourVisit_strict_of_fixed rank pair fixed before)) he.2.1.symm
      · exact (Nat.ne_of_lt (contourVisit_strict_of_fixed rank pair he.1 after)) he.2.1
    have hd := eq.symm ▸ he
    refine ⟨i,⟨start,stop,hd.2.2.1.symm,hd.2.2.2.symm⟩,?_⟩
    intro j hj
    obtain ⟨f,hf,_⟩ := departures j hj.1 hj.2.1
    have eqF : f = d := (Dart.ext_iff _ _).mpr
      (Prod.ext (hf.2.2.1.trans hj.2.2.1) (hf.2.2.2.trans hj.2.2.2))
    exact (eqF ▸ hf.2.1).symm
  obtain ⟨C,children,slots⟩ := intervals T k visit tree closed along once
  refine ⟨C,children,fun d => ?_⟩
  have whereIs (d : G.Dart) : contourVisit rank pair d ≤ k+1 := by
    have bound := Finset.card_filter_le (fixedRanks rank pair) (· < rank d)
    change 1 + ((fixedRanks rank pair).filter (· < rank d)).card ≤ k+1
    omega
  rw [← every d]
  exact slots _ (by unfold contourVisit; omega) (whereIs d)

#print axioms connected_plane_drawings_of_tree_contour
#print axioms tree_contour_extraction_of_euler_intervals
end K5Audit.Local.ExternalWagner
