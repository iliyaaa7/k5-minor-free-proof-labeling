import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

namespace K5Audit.Local

/-- A path down a rooted index tree with all its indices in a given set. -/
inductive DownIn {T : Type} (parent : T → T) (depth : T → Nat) (S : T → Prop) :
    T → T → Prop
  | refl {t : T} : S t → DownIn parent depth S t t
  | down {t c : T} : DownIn parent depth S t (parent c) → depth c ≠ 0 → S c →
      DownIn parent depth S t c

namespace DownIn
variable {T : Type} {parent : T → T} {depth : T → Nat} {S : T → Prop}

theorem start {t c} (p : DownIn parent depth S t c) : S t := by
  induction p with
  | refl h => exact h
  | down _ _ _ ih => exact ih

theorem finish {t c} (p : DownIn parent depth S t c) : S c := by
  cases p with
  | refl h => exact h
  | down _ _ h => exact h

theorem levels (step : ∀ t, depth t ≠ 0 → depth (parent t)+1 = depth t)
    {t c} (p : DownIn parent depth S t c) :
    depth t ≤ depth c ∧ (depth t = depth c → t = c) := by
  induction p with
  | refl => exact ⟨le_rfl,fun _ => rfl⟩
  | @down c _ dep _ ih =>
    have grow := step c dep
    exact ⟨by have := ih.1; omega,fun eq => by have := ih.1; omega⟩

/-- If two paths end at the same index, the deeper starting point lies
on the other path. Membership follows from the path's labels. -/
theorem later_on_path {S' : T → Prop}
    (step : ∀ t, depth t ≠ 0 → depth (parent t)+1 = depth t)
    {a b t} (p : DownIn parent depth S a t) (q : DownIn parent depth S' b t)
    (later : depth a ≤ depth b) :
    S b ∧ (a ≠ b → S (parent b)) := by
  induction p generalizing b with
  | refl ha =>
    have hb := q.levels step
    have eq := hb.2 (Nat.le_antisymm hb.1 later)
    exact ⟨eq.symm ▸ ha,fun ne => (ne eq.symm).elim⟩
  | @down c past dep here ih =>
    cases q with
    | refl =>
      exact ⟨here,fun _ => past.finish⟩
    | down prior _ _ => exact ih prior later

end DownIn

/-- Rooted tree-decomposition in which running intersection is expressed
by the two paths from a common ancestor. On a tree those are exactly
the two halves of the path between the pair of bags. -/
structure RootedTreeBags {n : Nat} {T : Type} (G : SimpleGraph (Fin n)) where
  parent : T → T
  depth : T → Nat
  bag : T → Finset (Fin n)
  depthStep : ∀ t, depth t ≠ 0 → depth (parent t)+1 = depth t
  all_vertices : ∀ v, ∃ t, v ∈ bag t
  all_edges : ∀ ⦃u v⦄, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  running : ∀ v t u, v ∈ bag t → v ∈ bag u →
    ∃ a, DownIn parent depth (fun z => v ∈ bag z) a t ∧
      DownIn parent depth (fun z => v ∈ bag z) a u
  width : ∀ t, depth t ≠ 0 → (bag t ∩ bag (parent t)).card ≤ 3

namespace RootedTreeBags
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : RootedTreeBags (T := T) G)

private theorem exists_nearest (v : Fin n) : ∃ t, v ∈ D.bag t ∧
    ∀ u, v ∈ D.bag u → D.depth t ≤ D.depth u := by
  classical
  have w : ∃ k, ∃ t, v ∈ D.bag t ∧ D.depth t = k :=
    by obtain ⟨t,tv⟩ := D.all_vertices v; exact ⟨_,t,tv,rfl⟩
  obtain ⟨t,tv,same⟩ := Nat.find_spec w
  refine ⟨t,tv,?_⟩
  intro u hit
  rw [same]
  exact Nat.find_min' w ⟨u,hit,rfl⟩

noncomputable def home (v : Fin n) : T := Classical.choose (D.exists_nearest v)

theorem home_bag (v : Fin n) : v ∈ D.bag (D.home v) :=
  (Classical.choose_spec (D.exists_nearest v)).1

theorem home_depth (v : Fin n) {t : T} (mem : v ∈ D.bag t) : D.depth (D.home v) ≤ D.depth t :=
  (Classical.choose_spec (D.exists_nearest v)).2 t mem

theorem home_path (v : Fin n) {t : T} (mem : v ∈ D.bag t) :
    DownIn D.parent D.depth (fun z => v ∈ D.bag z) (D.home v) t := by
  obtain ⟨a,first,second⟩ := D.running v (D.home v) t (D.home_bag v) mem
  have level := first.levels D.depthStep
  have low := D.home_depth v first.start
  have eq := level.2 (by omega)
  exact eq ▸ second

noncomputable def adhesion (t : T) : Finset (Fin n) := by
  classical
  exact if D.depth t = 0 then ∅ else D.bag t ∩ D.bag (D.parent t)

theorem adhesion_eq {t : T} (dep : D.depth t ≠ 0) :
    D.adhesion t = D.bag t ∩ D.bag (D.parent t) := by
  classical
  simp [adhesion,dep]

theorem bag_eq (t : T) (v : Fin n) :
    v ∈ D.bag t ↔ D.home v = t ∨ v ∈ D.adhesion t := by
  classical
  constructor
  · intro mem
    have path := D.home_path v mem
    by_cases home : D.home v = t
    · exact Or.inl home
    · cases path with
      | refl => exact (home rfl).elim
      | down trace dep inside =>
        exact Or.inr (by rw [D.adhesion_eq dep]; exact Finset.mem_inter.mpr ⟨inside,trace.finish⟩)
  · rintro (rfl | mem)
    · exact D.home_bag v
    · unfold adhesion at mem
      split at mem
      · simp at mem
      · exact (Finset.mem_inter.mp mem).1

theorem home_edge {u v : Fin n} (edge : G.Adj u v) :
    D.home u = D.home v ∨ v ∈ D.adhesion (D.home u) ∨ u ∈ D.adhesion (D.home v) := by
  obtain ⟨t,ut,vt⟩ := D.all_edges edge
  have pu := D.home_path u ut
  have pv := D.home_path v vt
  by_cases same : D.home u = D.home v
  · exact Or.inl same
  · have older {a b : Fin n} (p : DownIn D.parent D.depth (fun z => a ∈ D.bag z) (D.home a) t)
        (q : DownIn D.parent D.depth (fun z => b ∈ D.bag z) (D.home b) t)
        (different : D.home a ≠ D.home b) (h : D.depth (D.home a) ≤ D.depth (D.home b)) :
        a ∈ D.adhesion (D.home b) := by
      have both := p.later_on_path D.depthStep q h
      have dep : D.depth (D.home b) ≠ 0 := by
        intro zero
        have d := D.home_depth a both.1
        have eq : D.depth (D.home a) = D.depth (D.home b) := by omega
        have path := D.home_path a both.1
        exact different ((path.levels D.depthStep).2 eq)
      rw [D.adhesion_eq dep]
      exact Finset.mem_inter.mpr ⟨both.1,both.2 different⟩
    rcases Nat.le_total (D.depth (D.home u)) (D.depth (D.home v)) with h | h
    · exact Or.inr (Or.inr (older pu pv same h))
    · exact Or.inr (Or.inl (older pv pu (Ne.symm same) h))

/-- The original bag with every incident adhesion completed. -/
def completedTorso (t : T) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u ∈ D.bag t ∧ v ∈ D.bag t ∧
    (G.Adj u v ∨ (u ∈ D.adhesion t ∧ v ∈ D.adhesion t) ∨
      ∃ c, D.depth c ≠ 0 ∧ D.parent c = t ∧ u ∈ D.adhesion c ∧ v ∈ D.adhesion c)
  symm := by
    try constructor
    rintro u v ⟨ne,bu,bv,real | ⟨a,b⟩ | ⟨c,dep,par,a,b⟩⟩
    · exact ⟨ne.symm,bv,bu,Or.inl real.symm⟩
    · exact ⟨ne.symm,bv,bu,Or.inr (Or.inl ⟨b,a⟩)⟩
    · exact ⟨ne.symm,bv,bu,Or.inr (Or.inr ⟨c,dep,par,b,a⟩)⟩
  loopless := by
    try constructor
    exact fun _ e => e.1 rfl

end RootedTreeBags
end K5Audit.Local
