import K5Core
import TriangleAbsorber
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic

namespace K5Audit.Local.WagnerRepair
open K5Audit

def sameEdge (u v a b : Fin 8) : Bool :=
  (u == a && v == b) || (u == b && v == a)

def cycleEdge (u v : Fin 8) : Bool :=
  decide ((u.val + 1) % 8 = v.val ∨ (v.val + 1) % 8 = u.val)

def chordEdge (u v : Fin 8) : Bool :=
  decide ((u.val + 4) % 8 = v.val)

def deleteEdge (a b u v : Fin 8) : Bool :=
  wagnerAdj u v && !sameEdge u v a b

def separator : Finset (Fin 8) := {1, 3, 6}

def piece (i : Fin 3) : Finset (Fin 8) :=
  separator ∪ (if i = 0 then {2} else if i = 1 then {4, 5} else {0, 7})

def completedPiece (i : Fin 3) (u v : Fin 8) : Bool :=
  decide (u ≠ v ∧ u ∈ piece i ∧ v ∈ piece i ∧
    (deleteEdge 0 4 u v = true ∨ (u ∈ separator ∧ v ∈ separator)))

theorem separator_card : separator.card = 3 := by decide

private theorem some_piece {P : Fin 3 → Prop} (h : P 0 ∨ P 1 ∨ P 2) : ∃ i, P i := by
  rcases h with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

theorem piece_cover (v : Fin 8) : ∃ i : Fin 3, v ∈ piece i := by
  have h : ∀ z : Fin 8, z ∈ piece 0 ∨ z ∈ piece 1 ∨ z ∈ piece 2 := by decide
  exact some_piece (h v)

theorem piece_overlap : ∀ i j : Fin 3, i ≠ j → piece i ∩ piece j = separator := by decide

theorem piece_cover_edge (u v : Fin 8) (edge : deleteEdge 0 4 u v = true) :
    ∃ i : Fin 3, u ∈ piece i ∧ v ∈ piece i := by
  have h : ∀ a b : Fin 8, deleteEdge 0 4 a b = true →
      (a ∈ piece 0 ∧ b ∈ piece 0) ∨ (a ∈ piece 1 ∧ b ∈ piece 1) ∨
      (a ∈ piece 2 ∧ b ∈ piece 2) := by decide
  exact some_piece (h u v edge)

theorem old_clique_fits (S : Finset (Fin 8))
    (clique : Triangle.Clique (fun u v => deleteEdge 0 4 u v = true) S) :
    ∃ i : Fin 3, S ⊆ piece i := by
  classical
  have triangleFree : ∀ a b c : Fin 8, deleteEdge 0 4 a b = true →
      deleteEdge 0 4 b c = true → deleteEdge 0 4 a c = false := by decide
  by_cases small : S.card ≤ 1
  · obtain ⟨u,one⟩ := Finset.card_le_one_iff_subset_singleton.mp small
    obtain ⟨i,mem⟩ := piece_cover u
    refine ⟨i,?_⟩
    intro v vm
    simpa only [Finset.mem_singleton.mp (one vm)] using mem
  · obtain ⟨u,v,um,vm,uv⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
    have edge := clique u um v vm uv
    obtain ⟨i,ui,vi⟩ := piece_cover_edge u v edge
    refine ⟨i,?_⟩
    intro w wm
    by_cases eq : w = u ∨ w = v
    · rcases eq with rfl | rfl
      · exact ui
      · exact vi
    · have uw : u ≠ w := fun h => eq (Or.inl h.symm)
      have vw : v ≠ w := fun h => eq (Or.inr h.symm)
      have noEdge := triangleFree u v w edge (clique v vm w wm vw)
      have yesEdge : deleteEdge 0 4 u w = true := clique u um w wm uw
      simp [yesEdge] at noEdge

/-- For vertices in the given linear order, endpoints of two same-page
edges cannot alternate. Edges sharing an endpoint do not cross. -/
def NoCrossing (edge : Fin 8 → Fin 8 → Bool) (rank : Fin 8 → Fin 8)
    (page : Fin 8 → Fin 8 → Bool) : Prop :=
  ∀ a b c d : Fin 8, edge a b = true → edge c d = true →
    rank a < rank c → rank c < rank b → rank b < rank d →
    page a b ≠ page c d

private instance (edge : Fin 8 → Fin 8 → Bool) (rank : Fin 8 → Fin 8)
    (page : Fin 8 → Fin 8 → Bool) : Decidable (NoCrossing edge rank page) := by
  unfold NoCrossing
  infer_instance

def piecePage (i : Fin 3) (u v : Fin 8) : Bool :=
  if i = 0 then sameEdge u v 2 6 else if i = 1 then sameEdge u v 3 6 else sameEdge u v 3 7

def cycleDeletionRank (v : Fin 8) : Fin 8 := ([0, 2, 3, 1, 5, 4, 6, 7] : List (Fin 8))[v.val]!

def cycleDeletionPage (u v : Fin 8) : Bool :=
  sameEdge u v 2 3 || sameEdge u v 2 6 || sameEdge u v 3 7 || sameEdge u v 5 6

theorem cycleDeletionRank_injective : Function.Injective cycleDeletionRank := by
  unfold Function.Injective
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cycleDeletion_noncrossing :
    NoCrossing (deleteEdge 0 1) cycleDeletionRank cycleDeletionPage := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem pieces_noncrossing (i : Fin 3) : NoCrossing (completedPiece i) id (piecePage i) := by
  have i0 : NoCrossing (completedPiece 0) id (piecePage 0) := by decide
  have i1 : NoCrossing (completedPiece 1) id (piecePage 1) := by decide
  have i2 : NoCrossing (completedPiece 2) id (piecePage 2) := by decide
  have all : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases all i with rfl | rfl | rfl
  · exact i0
  · exact i1
  · exact i2

/-- A cycle with up to two selected chords. The chords are placed on
different pages, while a cycle edge cannot alternate with any edge. -/
def twoChords (u v x y a b : Fin 8) : Bool :=
  cycleEdge a b || sameEdge a b u v || sameEdge a b x y

private theorem cycleEdge_not_cross : ∀ a b c d : Fin 8,
    a < c → c < b → b < d → cycleEdge a b = false ∧ cycleEdge c d = false := by decide

private theorem sameEdge_ends {a b u v : Fin 8} (h : sameEdge a b u v = true) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  simpa [sameEdge, Bool.or_eq_true, Bool.and_eq_true] using h

private theorem sameEdge_not_cross {u v a b c d : Fin 8}
    (ab : sameEdge a b u v = true) (cd : sameEdge c d u v = true) :
    ¬ (a < c ∧ c < b ∧ b < d) := by
  rintro ⟨ac,cb,bd⟩
  rcases sameEdge_ends ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases sameEdge_ends cd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem twoChords_noncrossing (u v x y : Fin 8) :
    NoCrossing (twoChords u v x y) id (fun a b => sameEdge a b x y) := by
  intro a b c d ab cd ac cb bd page
  change sameEdge a b x y = sameEdge c d x y at page
  have noCycle := cycleEdge_not_cross a b c d ac cb bd
  by_cases chosen : sameEdge a b x y = true
  · have chosen' : sameEdge c d x y = true := page ▸ chosen
    exact sameEdge_not_cross chosen chosen' ⟨ac,cb,bd⟩
  · have noAB : sameEdge a b x y = false := Bool.eq_false_iff.mpr chosen
    have noCD : sameEdge c d x y = false := page ▸ noAB
    have first : sameEdge a b u v = true := by simpa [twoChords,noCycle.1,noAB] using ab
    have second : sameEdge c d u v = true := by simpa [twoChords,noCycle.2,noCD] using cd
    exact sameEdge_not_cross first second ⟨ac,cb,bd⟩

def rotateVertex (offset v : Fin 8) : Fin 8 := offset + v

theorem rotate_bijective (offset : Fin 8) : Function.Bijective (rotateVertex offset) := by
  have inj : ∀ o a b : Fin 8, rotateVertex o a = rotateVertex o b → a = b := by decide
  have undo : ∀ o a : Fin 8, rotateVertex o (a-o) = a := by decide
  exact ⟨inj offset,fun a => ⟨a-offset,undo offset a⟩⟩

theorem rotate_delete : ∀ o x u v : Fin 8,
    deleteEdge (rotateVertex o 0) (rotateVertex o x) (rotateVertex o u) (rotateVertex o v) =
      deleteEdge 0 x u v := by decide

theorem chord_rotation (a b : Fin 8) (h : chordEdge a b = true) :
    rotateVertex a 0 = a ∧ rotateVertex a 4 = b := by
  have all : ∀ u v : Fin 8, chordEdge u v = true →
      rotateVertex u 0 = u ∧ rotateVertex u 4 = v := by decide
  exact all a b h

theorem cycle_rotation (a b : Fin 8) (h : cycleEdge a b = true) :
    (rotateVertex a 0 = a ∧ rotateVertex a 1 = b) ∨
      (rotateVertex b 0 = b ∧ rotateVertex b 1 = a) := by
  have all : ∀ u v : Fin 8, cycleEdge u v = true →
      (rotateVertex u 0 = u ∧ rotateVertex u 1 = v) ∨
      (rotateVertex v 0 = v ∧ rotateVertex v 1 = u) := by decide
  exact all a b h

def chordStart (i : Fin 4) : Fin 8 := ⟨i.val,by have := i.isLt; omega⟩
def chordEnd (i : Fin 4) : Fin 8 := chordStart i + 4

private theorem edge_type : ∀ u v : Fin 8, wagnerAdj u v = true →
    cycleEdge u v = true ∨ chordEdge u v = true := by decide

private theorem chord_index (u v : Fin 8) (h : chordEdge u v = true) :
    ∃ i : Fin 4, sameEdge u v (chordStart i) (chordEnd i) = true := by
  let i : Fin 4 := ⟨u.val % 4,Nat.mod_lt _ (by decide)⟩
  have check : ∀ a b : Fin 8, chordEdge a b = true →
      sameEdge a b (chordStart ⟨a.val % 4,Nat.mod_lt _ (by decide)⟩)
        (chordEnd ⟨a.val % 4,Nat.mod_lt _ (by decide)⟩) = true := by decide
  exact ⟨i,check u v h⟩

private theorem choose_two (S : Finset (Fin 4)) (h : S.card ≤ 2) :
    ∃ i j : Fin 4, S ⊆ {i,j} := by
  by_cases small : S.card ≤ 1
  · obtain ⟨i,hi⟩ := Finset.card_le_one_iff_subset_singleton.mp small
    exact ⟨i,i,by simpa using hi⟩
  · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp (by omega : S.card = 2)
    exact ⟨i,j,Finset.Subset.rfl⟩

/-- Every symmetric edge relation contained in Wagner's template falls
into the full template, a cycle-edge deletion, a single chord deletion,
or the cycle with at most two selected chords. -/
theorem subgraph_cases (R : Fin 8 → Fin 8 → Prop) (symm : Symmetric R)
    (leWagner : ∀ u v, R u v → wagnerAdj u v = true) :
    (∀ u v, wagnerAdj u v = true → R u v) ∨
    (∃ a b, cycleEdge a b = true ∧ ∀ u v, R u v → deleteEdge a b u v = true) ∨
    (∃ a : Fin 4, ∀ u v, R u v ↔ deleteEdge (chordStart a) (chordEnd a) u v = true) ∨
    (∃ a b : Fin 4, ∀ u v, R u v →
      twoChords (chordStart a) (chordEnd a) (chordStart b) (chordEnd b) u v = true) := by
  classical
  have edgeTransfer {a b u v : Fin 8} (same : sameEdge u v a b = true) : R u v ↔ R a b := by
    rcases sameEdge_ends same with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Iff.rfl
    · exact ⟨fun e => symm e,fun e => symm e⟩
  have removed (a b : Fin 8) (absent : ¬ R a b) {u v : Fin 8} (e : R u v) :
      deleteEdge a b u v = true := by
    have diff : sameEdge u v a b = false :=
      Bool.eq_false_iff.mpr (fun h => absent ((edgeTransfer h).mp e))
    simp [deleteEdge,leWagner u v e,diff]
  by_cases allCycle : ∀ u v, cycleEdge u v = true → R u v
  · let present := Finset.univ.filter (fun i : Fin 4 => R (chordStart i) (chordEnd i))
    have mem (i : Fin 4) : i ∈ present ↔ R (chordStart i) (chordEnd i) := by simp [present]
    by_cases few : present.card ≤ 2
    · obtain ⟨a,b,incl⟩ := choose_two present few
      refine Or.inr (Or.inr (Or.inr ⟨a,b,?_⟩))
      intro u v e
      rcases edge_type u v (leWagner u v e) with cycle | chord
      · simp [twoChords,cycle]
      · obtain ⟨i,hi⟩ := chord_index u v chord
        have either := incl ((mem i).mpr ((edgeTransfer hi).mp e))
        simp only [Finset.mem_insert,Finset.mem_singleton] at either
        rcases either with rfl | rfl <;> simp [twoChords,hi]
    · by_cases full : ∀ i : Fin 4, i ∈ present
      · refine Or.inl (fun u v h => ?_)
        rcases edge_type u v h with c | c
        · exact allCycle u v c
        · obtain ⟨i,hi⟩ := chord_index u v c
          exact (edgeTransfer hi).mpr ((mem i).mp (full i))
      · push_neg at full
        obtain ⟨a,absent⟩ := full
        have others {i : Fin 4} (ia : i ≠ a) : i ∈ present := by
          by_contra missing
          have incl : present ⊆ (Finset.univ : Finset (Fin 4)) \ {i,a} := by
            intro j hj
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
            intro bad
            rcases Finset.mem_insert.mp bad with rfl | hb
            · exact missing hj
            · exact absent ((Finset.mem_singleton.mp hb) ▸ hj)
          have bound := Finset.card_le_card incl
          rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_pair ia] at bound
          have four : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
          omega
        refine Or.inr (Or.inr (Or.inl ⟨a,?_⟩))
        intro u v
        refine ⟨removed _ _ (fun e => absent ((mem a).mpr e)),?_⟩
        intro e
        have both : wagnerAdj u v = true ∧ (!sameEdge u v (chordStart a) (chordEnd a)) = true := by
          simpa only [deleteEdge, Bool.and_eq_true] using e
        rcases edge_type u v both.1 with c | c
        · exact allCycle u v c
        · obtain ⟨i,hi⟩ := chord_index u v c
          have ne : i ≠ a := by
            intro eq
            subst i
            rw [hi] at both
            simp at both
          exact (edgeTransfer hi).mpr ((mem i).mp (others ne))
  · push_neg at allCycle
    obtain ⟨a,b,edge,absent⟩ := allCycle
    exact Or.inr (Or.inl ⟨a,b,edge,fun _ _ => removed a b absent⟩)

#print axioms old_clique_fits
#print axioms cycleDeletion_noncrossing
#print axioms pieces_noncrossing
#print axioms rotate_delete
#print axioms twoChords_noncrossing
#print axioms subgraph_cases
end K5Audit.Local.WagnerRepair
