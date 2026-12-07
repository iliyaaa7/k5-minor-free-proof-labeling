import PlanarNumbering
import WagnerSoundness

namespace K5Audit.Local
open Target

/-- Soundness obligation of the underlying planar scheme with genuine vertex numbers.
The vertices outside the support are isolated in the ambient graph. -/
def RankedPlanarSound (planar : PlanarVerifier) : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)) (support : Fin n → Prop)
    (size : Nat) (rank : {v // support v} → Nat) (label : {v // support v} → Bits),
    (∀ ⦃u v⦄, G.Adj u v → support u ∧ support v) →
    Function.Injective rank →
    (∀ k, (∃ v, rank v = k) ↔ 1 ≤ k ∧ k ≤ size) →
    (∀ v, ∃ messages, planar size (rank v) (label v) messages = true ∧
      ∀ x l, (x,l) ∈ messages ↔ ∃ u, G.Adj v.val u.val ∧ x = rank u ∧ l = label u) →
    ¬ HasK5Minor G

private theorem walk_reaches {n : Nat} {G : SimpleGraph (Fin n)}
    {B : Finset (Fin n)} {x y : Fin n} (w : InWalk G B x y) :
    Relation.ReflTransGen G.Adj x y := by
  induction w with
  | refl _ => exact .refl
  | tail _ edge _ ih => exact .tail ih edge

private theorem walk_stays_in_side {n : Nat} {G : SimpleGraph (Fin n)}
    {B : Finset (Fin n)} {x y : Fin n} (w : InWalk G B x y)
    (R : Fin n → Prop) (closed : ∀ ⦃u v⦄, G.Adj u v → R u → R v) (hx : R x) :
    R y ∧ InWalk (Side G R) B x y := by
  induction w with
  | refl hxB => exact ⟨hx,.refl hxB⟩
  | tail _ edge hy ih =>
    have inside := closed edge ih.1
    exact ⟨inside,.tail ih.2 ⟨edge,ih.1,inside⟩ hy⟩

private theorem lift_walk {V : Type} {adj : V → V → Prop} {A : V → Prop}
    (closed : ∀ ⦃u v⦄, adj u v → A u → A v)
    {x y : V} (hx : A x) (hy : A y) (walk : Relation.ReflTransGen adj x y) :
    Relation.ReflTransGen (fun u v : Subtype A => adj u.val v.val) ⟨x,hx⟩ ⟨y,hy⟩ := by
  have preserved {z : V} (path : Relation.ReflTransGen adj x z) : A z := by
    induction path with
    | refl => exact hx
    | tail _ e ih => exact closed e ih
  induction walk with
  | refl => exact .refl
  | @tail z v init edge ih =>
    exact .tail (ih (preserved init)) edge

theorem planar_mode_sound_of_ranked (planar : PlanarVerifier)
    (base : RankedPlanarSound planar) : PlanarModeSound planar := by
  classical
  intro n G id injective support labels inside isPlanar accepted model
  obtain ⟨B,nonempty,disjoint,connected,adjacent⟩ := model
  obtain ⟨start,startSet,_,_,startEdge⟩ := adjacent 0 1 (by decide)
  let C := fun v => Relation.ReflTransGen G.Adj start v
  have closed {u v : Fin n} (edge : G.Adj u v) (reach : C u) : C v := .tail reach edge
  have inSupport {v : Fin n} (reach : C v) : support v := by
    induction reach with
    | refl => exact (inside startEdge).1
    | tail _ e _ => exact (inside e).2
  have branchIn (i : Fin 5) (v : Fin n) (hv : v ∈ B i) : C v := by
    by_cases zero : i = 0
    · subst i
      exact walk_reaches (connected 0 start startSet v hv)
    · obtain ⟨x,hx,y,hy,edge⟩ := adjacent 0 i (Ne.symm zero)
      exact (closed edge (walk_reaches (connected 0 start startSet x hx))).trans
        (walk_reaches (connected i y hy v hv))
  let H := Side G C
  have subModel : HasK5Minor H := by
    refine ⟨B,nonempty,disjoint,?_,?_⟩
    · intro i x hx y hy
      exact (walk_stays_in_side (connected i x hx y hy) C @closed (branchIn i x hx)).2
    · intro i j ne
      obtain ⟨x,hx,y,hy,edge⟩ := adjacent i j ne
      exact ⟨x,hx,y,hy,edge,branchIn i x hx,branchIn j y hy⟩
  let V := {v // C v}
  let graph : V → V → Prop := fun u v => G.Adj u.val v.val
  let anchor : V := ⟨start,.refl⟩
  have conn (v : V) : Relation.ReflTransGen graph anchor v :=
    lift_walk @closed .refl v.property v.property
  let rankId : V → Nat := fun v => id v.val
  have ids : Function.Injective rankId := fun _ _ e => Subtype.ext (injective e)
  let body : V → Bits := fun v => (labels v.val).drop 1
  have tag (v : V) : labels v.val = false :: body v := by
    have mode := isPlanar _ (inSupport v.property)
    unfold planarSide at mode
    cases lab : labels v.val with
    | nil => simp [lab] at mode
    | cons b tail =>
      have e : b = false := by simpa [lab] using mode
      simp [body,lab,e]
  have accepts (v : V) : ∃ ms, checkTorso planar (rankId v) (false :: body v) ms = true ∧
      ∀ x l, (x,l) ∈ ms ↔ ∃ u : V, graph v u ∧ x = rankId u ∧ l = false :: body u := by
    obtain ⟨ms,run,exactly⟩ := accepted _ (inSupport v.property)
    refine ⟨ms,by rw [← tag]; exact run, ?_⟩
    intro x l
    rw [exactly]
    constructor
    · rintro ⟨u,ux,edge,ul⟩
      let w : V := ⟨u,closed edge v.property⟩
      exact ⟨w,edge,ux.symm,ul.trans (tag w)⟩
    · rintro ⟨w,edge,eq,lab⟩
      exact ⟨w.val,eq.symm,edge,lab.trans (tag w).symm⟩
  obtain ⟨size,rank,label,unique,range,check⟩ :=
    planar_checked_component graph rankId ids (fun {_ _} e => G.symm e) anchor conn planar body accepts
  apply base n H C size rank label (fun {_ _} e => e.2) unique range _ subModel
  intro v
  obtain ⟨msg,run,exactly⟩ := check v
  refine ⟨msg,run,fun x l => ?_⟩
  rw [exactly]
  constructor
  · rintro ⟨u,e,rfl,rfl⟩
    exact ⟨u,⟨e,v.property,u.property⟩,rfl,rfl⟩
  · rintro ⟨u,e,rfl,rfl⟩
    exact ⟨u,e.1,rfl,rfl⟩

theorem accepted_is_minor_free_of_ranked {n : Nat} (planar : PlanarVerifier)
    (base : RankedPlanarSound planar) (G : SimpleGraph (Fin n))
    (dec : DecidableRel G.Adj) (I : Fin n → Nat) (injective : Function.Injective I)
    (bits : Fin n → Bits) (accepted : AcceptAll (verifier planar) G dec I bits) :
    ¬ HasK5Minor G :=
  accepted_is_minor_free_of_planar planar (planar_mode_sound_of_ranked planar base) G dec I injective bits accepted

#print axioms accepted_is_minor_free_of_ranked
end K5Audit.Local
