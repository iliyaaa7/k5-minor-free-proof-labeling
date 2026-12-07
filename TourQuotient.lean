import TourCodec
import PlanarReduction

namespace K5Audit.Local
open Target

namespace TourLift
variable {V : Type} {adj : V → V → Prop} {length : Nat} (T : TourLift adj length)

/-- Join successive visits to the same vertex on the opposite page. -/
def joins (i j : Nat) : Prop :=
  0 < i ∧ i ≤ length ∧ 0 < j ∧ j ≤ length ∧ T.owner i = T.owner j ∧
    (i < j ∧ (∀ k, i < k → k < j → T.owner k ≠ T.owner i) ∨
     j < i ∧ (∀ k, j < k → k < i → T.owner k ≠ T.owner i))

theorem joins_symm {i j : Nat} (e : T.joins i j) : T.joins j i := by
  obtain ⟨il,ir,jl,jr,eq,side⟩ := e
  exact ⟨jl,jr,il,ir,eq.symm,by simpa only [eq] using side.symm⟩

theorem joins_ne {i j : Nat} (h : T.joins i j) : i ≠ j := by
  rcases h.2.2.2.2.2 with ⟨lt,_⟩ | ⟨lt,_⟩
  · omega
  · omega

theorem joins_noCrossings (i j k l : Nat) : ¬ Crossing T.joins i j k l := by
  rintro ⟨ij,jk,kl,ik,jl⟩
  obtain ⟨ilo,ihi,klo,khi,ikEq,ikCon⟩ := ik
  obtain ⟨jlo,jhi,llo,lhi,jlEq,_⟩ := jl
  have different : T.owner i ≠ T.owner j := by
    intro eq
    rcases ikCon with ⟨_,noMid⟩ | ⟨lt,_⟩
    · exact noMid j ij jk eq.symm
    · omega
  exact T.tree.no_alternation different ij jk kl
    ((T.owner_exact _ _).mpr ⟨ilo,ihi,rfl⟩) ((T.owner_exact _ _).mpr ⟨klo,khi,ikEq.symm⟩)
    ((T.owner_exact _ _).mpr ⟨jlo,jhi,rfl⟩) ((T.owner_exact _ _).mpr ⟨llo,lhi,jlEq.symm⟩)

def pages (i j : Nat) : Prop := T.lifted i j ∨ T.joins i j

def bookGraph (loopless : ∀ v, ¬ adj v v) : SimpleGraph (Fin (length+1)) where
  Adj i j := T.pages i.val j.val
  symm := fun _ _ e => e.imp (fun x => T.symmetric x) (fun x => T.joins_symm x)
  loopless := fun _ h => h.elim (fun e => loopless _ (T.projects e))
    (fun e => T.joins_ne e rfl)

end TourLift

/-- The independent geometric fact needed by the reconstructed two-page
drawing. The two edge relations are given on the same linear order. -/
def TwoPageSound : Prop :=
  ∀ (m : Nat) (G : SimpleGraph (Fin m)) (a b : Nat → Nat → Prop),
    (∀ i j : Fin m, G.Adj i j ↔ a i.val j.val ∨ b i.val j.val) →
    (∀ i j k l, ¬ Crossing a i j k l) →
    (∀ i j k l, ¬ Crossing b i j k l) →
    ¬ HasK5Minor G

namespace TourLift
variable {n length : Nat} {G : SimpleGraph (Fin n)} {support : Fin n → Prop}
variable (T : TourLift (fun u v : Subtype support => G.Adj u.val v.val) length)

private abbrev realOwner (i : Fin (length+1)) := (T.owner i.val).val
private noncomputable def pull (B : Finset (Fin n)) : Finset (Fin (length+1)) := by
  classical
  exact Finset.univ.filter (fun i => 0 < i.val ∧ T.realOwner i ∈ B)

private theorem mem_pull {B : Finset (Fin n)} {i : Fin (length+1)} :
    i ∈ T.pull B ↔ 0 < i.val ∧ T.realOwner i ∈ B := by
  simp [pull]

private def graph := T.bookGraph (fun u => G.loopless u.val)

private theorem reverse_walk {m : Nat} {H : SimpleGraph (Fin m)} {B : Finset (Fin m)}
    {x y : Fin m} (w : InWalk H B x y) : InWalk H B y x := by
  have prepend {a b c : Fin m} (first : H.Adj a b) (ha : a ∈ B)
      (w : InWalk H B b c) : InWalk H B a c := by
    induction w with
    | refl hm => exact .tail (.refl ha) first hm
    | tail _ edge hm ih => exact .tail ih edge hm
  induction w with
  | refl h => exact .refl h
  | tail path edge hz ih => exact prepend (H.symm edge) hz ih

private theorem append_walk {m : Nat} {H : SimpleGraph (Fin m)} {B : Finset (Fin m)}
    {x y z : Fin m} (left : InWalk H B x y) (right : InWalk H B y z) :
    InWalk H B x z := by
  induction right with
  | refl => exact left
  | tail _ e mem ih => exact .tail ih e mem

private theorem same_owner_forward (B : Finset (Fin n)) (x y : Fin (length+1))
    (lo : x.val ≤ y.val) (xe : x ∈ T.pull B) (ye : y ∈ T.pull B)
    (same : T.owner x.val = T.owner y.val) :
    InWalk T.graph (T.pull B) x y := by
  by_cases equal : x.val = y.val
  · obtain rfl : x = y := Fin.ext equal
    exact .refl xe
  · classical
    have nextExists : ∃ k, x.val < k ∧ k ≤ y.val ∧ T.owner k = T.owner x.val :=
      ⟨y.val,by omega,le_rfl,same.symm⟩
    let step := Nat.find nextExists
    have good : x.val < step ∧ step ≤ y.val ∧ T.owner step = T.owner x.val :=
      Nat.find_spec nextExists
    let mid : Fin (length+1) := ⟨step,by have := y.isLt; omega⟩
    have left := (T.mem_pull.mp xe).1
    have midMem : mid ∈ T.pull B := T.mem_pull.mpr
      ⟨by change 0 < step; omega,by simpa only [realOwner,mid,good.2.2] using (T.mem_pull.mp xe).2⟩
    have glue : T.joins x.val mid.val := by
      refine ⟨left,by have := x.isLt; omega,by change 0 < step; omega,
        by change step ≤ length; have := y.isLt; omega,good.2.2.symm,Or.inl ⟨good.1,?_⟩⟩
      intro k xk km eq
      have lower := Nat.find_min' nextExists ⟨xk,by change k < step at km; omega,eq⟩
      change step ≤ k at lower
      exact (Nat.not_lt_of_ge lower) km
    have suffix := same_owner_forward B mid y good.2.1 midMem ye (good.2.2.trans same)
    exact append_walk (.tail (.refl xe) (Or.inr glue) midMem) suffix
termination_by y.val - x.val
decreasing_by
  change y.val - step < y.val - x.val
  omega

private theorem same_owner_walk (B : Finset (Fin n)) (x y : Fin (length+1))
    (xe : x ∈ T.pull B) (ye : y ∈ T.pull B) (same : T.realOwner x = T.realOwner y) :
    InWalk T.graph (T.pull B) x y := by
  have exactEq : T.owner x.val = T.owner y.val := Subtype.ext same
  by_cases earlier : x.val ≤ y.val
  · exact T.same_owner_forward B x y earlier xe ye exactEq
  · exact reverse_walk (T.same_owner_forward B y x (by omega) ye xe exactEq.symm)

private theorem real_edge_lifts (inside : ∀ ⦃u v⦄, G.Adj u v → support u ∧ support v)
    {u v : Fin n} (edge : G.Adj u v) :
    ∃ i j : Fin (length+1), 0 < i.val ∧ 0 < j.val ∧
      T.lifted i.val j.val ∧ T.realOwner i = u ∧ T.realOwner j = v := by
  obtain ⟨i,j,p,ei,ej⟩ := T.reflects (u := ⟨u,(inside edge).1⟩)
    (v := ⟨v,(inside edge).2⟩) edge
  have ir := T.domain p
  have jr := T.domain (T.symmetric p)
  exact ⟨⟨i,by omega⟩,⟨j,by omega⟩,ir.1,jr.1,p,congrArg Subtype.val ei,congrArg Subtype.val ej⟩

private theorem walk_lifts (inside : ∀ ⦃u v⦄, G.Adj u v → support u ∧ support v)
    {B : Finset (Fin n)} {x y : Fin (length+1)}
    (xm : x ∈ T.pull B) (ym : y ∈ T.pull B) (w : InWalk G B (T.realOwner x) (T.realOwner y)) :
    InWalk T.graph (T.pull B) x y := by
  have lift {z : Fin n} (walk : InWalk G B (T.realOwner x) z) :
      ∀ j : Fin (length+1), j ∈ T.pull B → T.realOwner j = z → InWalk T.graph (T.pull B) x j := by
    induction walk with
    | refl =>
      intro j jm e
      exact T.same_owner_walk B x j xm jm e.symm
    | @tail a b pre edge bm ih =>
      intro j jm e
      obtain ⟨i,k,il,kl,p,ei,ek⟩ := T.real_edge_lifts @inside edge
      have kMem : k ∈ T.pull B := T.mem_pull.mpr ⟨kl,ek ▸ bm⟩
      have iMem : i ∈ T.pull B := T.mem_pull.mpr ⟨il,ei ▸ by
        cases pre with
        | refl mem => exact mem
        | tail _ _ mem => exact mem⟩
      have seq := InWalk.tail (ih i iMem ei) (Or.inl p) kMem
      exact append_walk seq (T.same_owner_walk B k j kMem jm (ek.trans e.symm))
  exact lift w y ym rfl

theorem k5_lifts (inside : ∀ ⦃u v⦄, G.Adj u v → support u ∧ support v)
    (minor : HasK5Minor G) : HasK5Minor T.graph := by
  obtain ⟨B,nonempty,disjoint,connected,adjacent⟩ := minor
  have crosses (i j : Fin 5) (ne : i ≠ j) :
      ∃ x ∈ T.pull (B i), ∃ y ∈ T.pull (B j), T.graph.Adj x y := by
    obtain ⟨u,um,v,vm,e⟩ := adjacent i j ne
    obtain ⟨x,y,xl,yl,edge,ex,ey⟩ := T.real_edge_lifts @inside e
    exact ⟨x,T.mem_pull.mpr ⟨xl,ex ▸ um⟩,y,T.mem_pull.mpr ⟨yl,ey ▸ vm⟩,Or.inl edge⟩
  refine ⟨fun i => T.pull (B i),?_,?_,?_,crosses⟩
  · intro i
    obtain ⟨j,ne⟩ := exists_ne i
    obtain ⟨x,mem,_,_,_⟩ := crosses i j ne.symm
    exact ⟨x,mem⟩
  · intro i j ne
    rw [Finset.disjoint_left]
    intro p l r
    exact Finset.disjoint_left.mp (disjoint i j ne) (T.mem_pull.mp l).2 (T.mem_pull.mp r).2
  · intro i x xm y ym
    exact T.walk_lifts @inside xm ym
      (connected i _ (T.mem_pull.mp xm).2 _ (T.mem_pull.mp ym).2)

include T in
theorem k5_free_of_twoPage (geom : TwoPageSound)
    (inside : ∀ ⦃u v⦄, G.Adj u v → support u ∧ support v) : ¬ HasK5Minor G := by
  intro h
  exact geom (length+1) T.graph T.lifted T.joins (fun _ _ => Iff.rfl) T.no_crossing
    T.joins_noCrossings (T.k5_lifts @inside h)

end TourLift

theorem rankedTourVerifier_sound_of_twoPage (geom : TwoPageSound) :
    RankedPlanarSound rankedTourVerifier := by
  classical
  intro n G support size rank label inside injective range accepted
  let V := Subtype support
  by_cases empty : size = 0
  · intro minor
    obtain ⟨_,_,_,_,adjacent⟩ := minor
    obtain ⟨x,_,y,_,edge⟩ := adjacent 0 1 (by decide)
    have impossible := (range (rank ⟨x,(inside edge).1⟩)).mp ⟨_,rfl⟩
    omega
  · obtain ⟨root,rootRank⟩ := (range 1).mpr ⟨by omega,by omega⟩
    choose view accept exactView using accepted
    have typed (v : V) (p : Nat × Bits) :
        p ∈ view v ↔ ∃ w : V, G.Adj v.val w.val ∧ p = (rank w,label w) := by
      obtain ⟨i,c⟩ := p
      rw [exactView v i c]
      constructor
      · rintro ⟨w,edge,rfl,rfl⟩
        exact ⟨w,edge,rfl⟩
      · rintro ⟨w,edge,h⟩
        exact ⟨w,edge,congrArg Prod.fst h,congrArg Prod.snd h⟩
    obtain ⟨T⟩ := rankedTourVerifier_reconstruct
      (fun v w : V => G.Adj v.val w.val) rank injective root rootRank
      (fun {_ _} e => G.symm e) size label view typed accept
    exact T.k5_free_of_twoPage geom @inside

#print axioms TourLift.joins_noCrossings
#print axioms TourLift.k5_lifts
#print axioms rankedTourVerifier_sound_of_twoPage
end K5Audit.Local
