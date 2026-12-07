import ConeProjection

namespace K5Audit.Local
open SimpleGraph

namespace ForestBags
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : ForestBags (T := T) G)

inductive Descends : T → T → Prop
  | self (t : T) : Descends t t
  | down {t c : T} : Descends t (D.parent c) → D.depth c ≠ 0 → Descends t c

theorem Descends.trans {a b c : T} (left : D.Descends a b) (right : D.Descends b c) :
    D.Descends a c := by
  induction right with
  | self => exact left
  | down _ ne ih => exact .down ih ne

theorem Descends.depth_le {a b : T} (h : D.Descends a b) : D.depth a ≤ D.depth b := by
  induction h with
  | self => exact le_rfl
  | @down c _ nz ih =>
    have := D.depth_step c nz
    omega

theorem Descends.eq_at_depth {a b c : T} (first : D.Descends a c) (second : D.Descends b c)
    (depth : D.depth a = D.depth b) : a = b := by
  induction first generalizing b with
  | self =>
    cases second with
    | self => rfl
    | @down _ h dep =>
      have below := Descends.depth_le D h
      have step := D.depth_step _ dep
      omega
  | @down c first dep ih =>
    cases second with
    | self =>
      have below := Descends.depth_le D first
      have step := D.depth_step c dep
      omega
    | @down _ h nz => exact ih h depth

theorem Descends.child_split {t s : T} (h : D.Descends t s) :
    s = t ∨ ∃ c, D.depth c ≠ 0 ∧ D.parent c = t ∧ D.Descends c s := by
  induction h with
  | self => exact Or.inl rfl
  | @down c _ dep ih =>
    rcases ih with par | ⟨b,bd,bp,tail⟩
    · exact Or.inr ⟨c,dep,par,.self _⟩
    · exact Or.inr ⟨b,bd,bp,.down tail dep⟩

theorem adhesion_descends (v : Fin n) (t : T) (h : v ∈ D.adhesion t) :
    D.Descends (D.home v) t := by
  have dep : D.depth t ≠ 0 := by
    intro zero
    simp [(D.adhesion_empty t).mpr zero] at h
  apply Descends.down _ dep
  rcases D.parent_bag t v h with atParent | propagate
  · rw [atParent]
    exact .self _
  · exact adhesion_descends v (D.parent t) propagate
termination_by D.depth t
decreasing_by have := D.depth_step t dep; omega

theorem adhesion_propagates {t s : T} {v : Fin n}
    (h : D.Descends t s) (mem : v ∈ D.adhesion s) :
    v ∈ D.adhesion t ∨ D.Descends t (D.home v) := by
  induction h with
  | self => exact Or.inl mem
  | @down c past _ ih =>
    rcases D.parent_bag c v mem with h | h
    · exact Or.inr (h.symm ▸ past)
    · exact ih h

def cone (t : T) : Set (Fin n) := {v | D.Descends t (D.home v)}

theorem cone_separates {t : T} {v u : Fin n} (hv : v ∈ D.cone t) (hu : u ∉ D.cone t)
    (edge : G.Adj v u) : u ∈ D.adhesion t := by
  rcases D.coverage edge with same | boundary | boundary
  · have h : D.Descends t (D.home u) := same ▸ hv
    exact (hu h).elim
  · exact (D.adhesion_propagates hv boundary).resolve_right hu
  · exact (hu (Descends.trans D hv (D.adhesion_descends v _ boundary))).elim

/-- The cone partition and separation follow from the actual bag parent
relations. Only the two sanity properties are supplied separately. -/
def saneConesOf
    (connected : ∀ t, (G.induce (D.cone t)).Connected)
    (contact : ∀ t a, a ∈ D.adhesion t → ∃ v ∈ D.cone t, G.Adj v a) :
    SaneCones D where
  cone := D.cone
  margin := by
    intro t v e
    change D.Descends t (D.home v)
    rw [e]
    exact .self _
  partition := fun _ _ mem => Descends.child_split D mem
  child_subset := fun c dep _ point => Descends.trans D (.down (.self _) dep) point
  child_not_margin := by
    intro c dep v mem eq
    have step := D.depth_step c dep
    have le := Descends.depth_le D mem
    change D.depth c ≤ D.depth (D.home v) at le
    rw [eq] at le
    omega
  child_unique := by
    intro c d cd dd eq v hc hd
    have cDepth := D.depth_step c cd
    have dDepth := D.depth_step d dd
    rw [eq] at cDepth
    exact Descends.eq_at_depth D hc hd (by omega)
  adhesion_outside := fun t v h mem =>
    (Nat.not_le_of_lt (D.earlier t v h)) (Descends.depth_le D mem)
  separation := fun _ _ _ => D.cone_separates
  sane_connected := connected
  sane_contact := contact

#print axioms saneConesOf
end ForestBags
end K5Audit.Local
