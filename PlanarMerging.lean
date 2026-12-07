import ForestMerge
import PlanarFromDrawing

namespace K5Audit.Local
open Target SimpleGraph

def HasTwoFullBridges {n : Nat} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ A B, Triangle.FullBridge H.Adj S A ∧ Triangle.FullBridge H.Adj S B ∧
    ∀ v ∈ A, v ∉ B

/-- The geometric inputs to the merge phase. The last law is the facial
triangle criterion together with gluing along a common face. -/
structure PlanarGlueLaws (P : BagPlanarity) : Prop where
  subgraphs : ∀ {n : Nat} (A B : SimpleGraph (Fin n)) (support : Fin n → Prop),
    A ≤ B → P B support → P A support
  small : ∀ {n : Nat} (A B : SimpleGraph (Fin n)) (left right : Fin n → Prop) (S : Finset (Fin n)),
    P A left → P B right → (∀ v, left v ∧ right v ↔ v ∈ S) →
    Triangle.Clique A.Adj S → Triangle.Clique B.Adj S →
    S.card ≤ 2 → P (A ⊔ B) (fun v => left v ∨ right v)
  triangle : ∀ {n : Nat} (A B : SimpleGraph (Fin n)) (left right : Fin n → Prop) (S : Finset (Fin n)),
    P A left → P B right → (∀ v, left v ∧ right v ↔ v ∈ S) →
    Triangle.Clique A.Adj S → Triangle.Clique B.Adj S → S.card = 3 →
    (B.induce {v | right v ∧ v ∉ S}).Connected → ¬ HasTwoFullBridges A S →
    P (A ⊔ B) (fun v => left v ∨ right v)

structure SanePieces {n : Nat} {T : Type} (G : SimpleGraph (Fin n)) (P : BagPlanarity) where
  bags : ForestBags (T := T) G
  sane_connected : ∀ t, (G.induce (bags.cone t)).Connected
  sane_contact : ∀ t a, a ∈ bags.adhesion t → ∃ v ∈ bags.cone t, G.Adj v a
  wagner : ∀ t, bags.kind t = .wagner → bags.Exceptional t
  planar : ∀ t, bags.kind t = .planar → P (bags.torso t) (bags.bag t)

namespace ForestBags
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : ForestBags (T := T) G)

theorem exceptional_clique {t : T} (spec : D.Exceptional t) (S : Finset (Fin n))
    (clique : Triangle.Clique (D.torso t).Adj S) : S.card ≤ 2 := by
  classical
  by_contra! too
  obtain ⟨u,v,um,vm,uv⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  have e := clique u um v vm uv
  obtain ⟨f,bag,adj⟩ := spec
  have ban : ∀ a b c : Fin 8, K5Audit.wagnerAdj a b = true →
      K5Audit.wagnerAdj b c = true → K5Audit.wagnerAdj a c = false := by decide
  have all : S ⊆ {u,v} := by
    intro w wm
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_contra not
    have uw : u ≠ w := fun h => not (Or.inl h.symm)
    have vw : v ≠ w := fun h => not (Or.inr h.symm)
    have e' := clique u um w wm uw
    obtain ⟨a,rfl⟩ := (bag u).mp e.2.1
    obtain ⟨b,rfl⟩ := (bag v).mp e.2.2.1
    obtain ⟨c,rfl⟩ := (bag w).mp e'.2.2.1
    have falseEdge := ban a b c ((adj a b).mp e) ((adj b c).mp (clique _ vm _ wm vw))
    exact (by simpa [falseEdge] using (adj a c).mp e' : False)
  have limit := (Finset.card_le_card all).trans Finset.card_le_two
  omega

theorem adhesion_parent_clique (t : T) (dep : D.depth t ≠ 0) :
    Triangle.Clique (D.torso (D.parent t)).Adj (D.adhesion t) := by
  intro u um v vm ne
  exact ⟨ne,D.parent_bag t u um,D.parent_bag t v vm,Or.inr (Or.inr ⟨t,dep,rfl,um,vm⟩)⟩

theorem adhesion_own_clique (t : T) : Triangle.Clique (D.torso t).Adj (D.adhesion t) :=
  fun _ um _ vm ne => ⟨ne,Or.inr um,Or.inr vm,Or.inr (Or.inl ⟨um,vm⟩)⟩

end ForestBags

namespace SanePieces
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} {P : BagPlanarity}
variable (D : SanePieces (T := T) G P)

noncomputable abbrev mergeForest (c : T) (dep : D.bags.depth c ≠ 0) :=
  D.bags.merge c dep D.sane_connected

noncomputable def mergedParent (c : T) (dep : D.bags.depth c ≠ 0) : ForestBags.Kept c :=
  D.bags.mergeNode c dep c

theorem parent_val (c : T) (dep : D.bags.depth c ≠ 0) :
    (D.mergedParent c dep).val = D.bags.parent c := by
  simp [mergedParent]

/-- Closure of the sane representation under a planar parent-child merge.
Every other torso is unaffected. -/
noncomputable def merge (c : T) (dep : D.bags.depth c ≠ 0)
    (parentP : D.bags.kind (D.bags.parent c) = .planar)
    (fits : P ((D.mergeForest c dep).torso (D.mergedParent c dep))
      ((D.mergeForest c dep).bag (D.mergedParent c dep))) :
    SanePieces (T := ForestBags.Kept c) G P where
  bags := D.mergeForest c dep
  sane_connected := fun t => by
    rw [D.bags.merge_cone c dep D.sane_connected]
    exact D.sane_connected t.val
  sane_contact := fun t a h => by
    rw [D.bags.merge_cone c dep D.sane_connected]
    exact D.sane_contact t.val a h
  wagner := by
    intro t kind
    have notParent : t.val ≠ D.bags.parent c := by
      intro eq
      change D.bags.kind t.val = .wagner at kind
      rw [eq,parentP] at kind
      contradiction
    obtain ⟨f,bag,e⟩ := D.wagner t.val kind
    exact ⟨f,fun x => (D.bags.merge_other_bag c dep D.sane_connected notParent x).trans (bag x),
      fun i j => by rw [D.bags.merge_other_torso c dep D.sane_connected notParent]; exact e i j⟩
  planar := by
    intro t kind
    by_cases eq : t = D.mergedParent c dep
    · subst t
      exact fits
    · have notParent : t.val ≠ D.bags.parent c := fun h => eq (Subtype.ext (h.trans (D.parent_val c dep).symm))
      have bag : (D.mergeForest c dep).bag t = D.bags.bag t.val :=
        funext (fun x => propext (D.bags.merge_other_bag c dep D.sane_connected notParent x))
      rw [D.bags.merge_other_torso c dep D.sane_connected notParent,bag]
      exact D.planar t.val kind

private theorem merge_support (c : T) (dep : D.bags.depth c ≠ 0) :
    (D.mergeForest c dep).bag (D.mergedParent c dep) =
      (fun v => D.bags.bag (D.bags.parent c) v ∨ D.bags.bag c v) := by
  funext v
  apply propext
  unfold mergedParent
  rw [D.bags.mergeNode_child]
  exact D.bags.merge_parent_bag c dep D.sane_connected v

theorem merge_small (law : PlanarGlueLaws P) (c : T) (dep : D.bags.depth c ≠ 0)
    (parentP : D.bags.kind (D.bags.parent c) = .planar) (childP : D.bags.kind c = .planar)
    (small : (D.bags.adhesion c).card ≤ 2) :
    P ((D.mergeForest c dep).torso (D.mergedParent c dep))
      ((D.mergeForest c dep).bag (D.mergedParent c dep)) := by
  have united := law.small _ _ _ _ (D.bags.adhesion c)
    (D.planar _ parentP) (D.planar _ childP) (D.bags.parent_child_intersection c dep)
    (D.bags.adhesion_parent_clique c dep) (D.bags.adhesion_own_clique c) small
  rw [D.merge_support c dep]
  apply law.subgraphs _ _ _ _ united
  unfold mergedParent
  rw [D.bags.mergeNode_child]
  exact D.bags.merge_parent_torso_le c dep D.sane_connected

theorem merge_triangle (law : PlanarGlueLaws P) (c : T) (dep : D.bags.depth c ≠ 0)
    (parentP : D.bags.kind (D.bags.parent c) = .planar) (childP : D.bags.kind c = .planar)
    (three : (D.bags.adhesion c).card = 3)
    (noTwo : ¬ HasTwoFullBridges (D.bags.torso (D.bags.parent c)) (D.bags.adhesion c)) :
    P ((D.mergeForest c dep).torso (D.mergedParent c dep))
      ((D.mergeForest c dep).bag (D.mergedParent c dep)) := by
  let C := D.bags.saneConesOf D.sane_connected D.sane_contact
  have changeSet : {v | D.bags.bag c v ∧ v ∉ D.bags.adhesion c} = {v | D.bags.home v = c} :=
    Set.ext (fun v => D.bags.torso_exterior_margin c v)
  have inside : ((D.bags.torso c).induce {v | D.bags.bag c v ∧ v ∉ D.bags.adhesion c}).Connected := by
    rw [changeSet]
    exact C.torso_margin_connected c
  have united := law.triangle _ _ _ _ (D.bags.adhesion c)
    (D.planar _ parentP) (D.planar _ childP) (D.bags.parent_child_intersection c dep)
    (D.bags.adhesion_parent_clique c dep) (D.bags.adhesion_own_clique c) three inside noTwo
  rw [D.merge_support c dep]
  apply law.subgraphs _ _ _ _ united
  unfold mergedParent
  rw [D.bags.mergeNode_child]
  exact D.bags.merge_parent_torso_le c dep D.sane_connected

end SanePieces

/-- Sane decompositions before eliminating mergeable planar pairs. -/
def SaneWagnerExistence (P : BagPlanarity) : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)), ¬ HasK5Minor G →
    ∃ T : Type, Nonempty (SanePieces (T := T) G P)

theorem normalized_of_sane (P : BagPlanarity) (gluing : PlanarGlueLaws P)
    (sane : SaneWagnerExistence P) : NormalizedWagnerExistence P := by
  classical
  intro n G free
  let candidate (k : Nat) := ∃ (T : Type) (F : Fintype T),
    @Fintype.card T F = k ∧ Nonempty (SanePieces (T := T) G P)
  have existsCandidate : ∃ k, candidate k := by
    obtain ⟨T,⟨D⟩⟩ := sane n G free
    let FT : Fintype T := Fintype.ofSurjective D.bags.home D.bags.leaders
    exact ⟨@Fintype.card T FT,T,FT,rfl,⟨D⟩⟩
  obtain ⟨T,FT,card,⟨D⟩⟩ := Nat.find_spec existsCandidate
  letI : Fintype T := FT
  have minimal (c : T) (dep : D.bags.depth c ≠ 0) (parentP : D.bags.kind (D.bags.parent c) = .planar) :
      ¬ P ((D.mergeForest c dep).torso (D.mergedParent c dep))
        ((D.mergeForest c dep).bag (D.mergedParent c dep)) := by
    intro e
    let merged := D.merge c dep parentP e
    have smaller : Fintype.card (ForestBags.Kept c) < Fintype.card T :=
      Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective (fun s => by
        obtain ⟨u,eq⟩ := s c
        exact u.property eq)
    have atLeast := Nat.find_min' existsCandidate
      (show candidate (Fintype.card (ForestBags.Kept c)) from
        ⟨ForestBags.Kept c,inferInstance,rfl,⟨merged⟩⟩)
    change Fintype.card T = Nat.find existsCandidate at card
    omega
  refine ⟨T,⟨{
    bags := D.bags
    sane_connected := D.sane_connected
    sane_contact := D.sane_contact
    wagner := D.wagner
    planar := D.planar
    no_planar_link := ?_
    two_bridges := ?_ }⟩⟩
  · intro c dep two parentP childP
    exact minimal c dep parentP (D.merge_small gluing c dep parentP childP (by omega))
  · intro t S tri
    obtain ⟨c,dep,par,rfl,three⟩ := tri
    have parentP : D.bags.kind (D.bags.parent c) = .planar := by
      cases kind : D.bags.kind (D.bags.parent c) with
      | planar => rfl
      | wagner =>
        have too := D.bags.exceptional_clique (D.wagner _ kind) _ (D.bags.adhesion_parent_clique c dep)
        omega
    have childP : D.bags.kind c = .planar := by
      cases kind : D.bags.kind c with
      | planar => rfl
      | wagner =>
        have too := D.bags.exceptional_clique (D.wagner _ kind) _ (D.bags.adhesion_own_clique c)
        omega
    apply Classical.byContradiction
    intro noBridges
    have noTwo : ¬ HasTwoFullBridges (D.bags.torso (D.bags.parent c)) (D.bags.adhesion c) := by
      rwa [par]
    exact minimal c dep parentP (D.merge_triangle gluing c dep parentP childP three noTwo)

theorem logarithmicK5PLS_of_sane_drawings
    (gluing : PlanarGlueLaws ContourPlanarity)
    (sane : SaneWagnerExistence ContourPlanarity) : logarithmicK5PLS :=
  logarithmicK5PLS_of_normalized_drawings (normalized_of_sane _ gluing sane)

/-- A geometric model can be used via its gluing laws and its
unlabelled contour construction. The label compiler does not depend on
that model. -/
theorem logarithmicK5PLS_of_plane_model (P : BagPlanarity)
    (gluing : PlanarGlueLaws P) (sane : SaneWagnerExistence P)
    (unfolding : ∀ {n : Nat} (H : SimpleGraph (Fin n)) (S : Fin n → Prop),
      P H S → ContourPlanarity H S) : logarithmicK5PLS := by
  apply logarithmicK5PLS_of_normalized P (normalized_of_sane P gluing sane)
  intro exponent
  obtain ⟨factor,make⟩ := planarTorsoCompleteness_contour exponent
  refine ⟨factor,?_⟩
  intro n H S id ids bounded inside planar
  exact make n H S id ids bounded inside (unfolding H S planar)

#print axioms logarithmicK5PLS_of_plane_model
#print axioms normalized_of_sane
#print axioms logarithmicK5PLS_of_sane_drawings
end K5Audit.Local
