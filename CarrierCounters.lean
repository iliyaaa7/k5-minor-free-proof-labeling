import Mathlib.Combinatorics.SimpleGraph.Metric

namespace K5Audit.Local

/-- Distances from every carrier vertex to a nonempty target set. -/
noncomputable def targetDistance {V : Type} (G : SimpleGraph V)
    (target : V → Prop) (nonempty : ∃ t, target t) (v : V) : Nat := by
  classical
  have existsDistance : ∃ k, ∃ t, target t ∧ G.dist v t = k := by
    obtain ⟨t,ht⟩ := nonempty
    exact ⟨G.dist v t,t,ht,rfl⟩
  exact Nat.find existsDistance

private theorem targetDistance_attains {V : Type} (G : SimpleGraph V)
    {target : V → Prop} (nonempty : ∃ t, target t) (v : V) :
    ∃ t, target t ∧ G.dist v t = targetDistance G target nonempty v := by
  classical
  unfold targetDistance
  exact Nat.find_spec (p := fun k => ∃ t, target t ∧ G.dist v t = k) _

private theorem targetDistance_le {V : Type} (G : SimpleGraph V)
    {target : V → Prop} (nonempty : ∃ t, target t) (v t : V) (ht : target t) :
    targetDistance G target nonempty v ≤ G.dist v t := by
  classical
  exact Nat.find_min' _ ⟨t,ht,rfl⟩

theorem targetDistance_zero {V : Type} (G : SimpleGraph V) (conn : G.Connected)
    {target : V → Prop} (nonempty : ∃ t, target t) (v : V) :
    targetDistance G target nonempty v = 0 ↔ target v := by
  constructor
  · intro zero
    obtain ⟨t,ht,eq⟩ := targetDistance_attains G nonempty v
    exact (conn.dist_eq_zero_iff.mp (eq.trans zero)).symm ▸ ht
  · intro hv
    have le := targetDistance_le G nonempty v v hv
    simpa [SimpleGraph.dist_self] using le

theorem targetDistance_step {V : Type} (G : SimpleGraph V) (conn : G.Connected)
    {target : V → Prop} (nonempty : ∃ t, target t) (v : V)
    (pos : 0 < targetDistance G target nonempty v) :
    ∃ u, G.Adj v u ∧
      targetDistance G target nonempty u + 1 = targetDistance G target nonempty v := by
  obtain ⟨t,ht,eq⟩ := targetDistance_attains G nonempty v
  obtain ⟨walk, length⟩ := conn.exists_walk_length_eq_dist v t
  cases walk with
  | nil => simp at length; omega
  | @cons _ u _ edge rest =>
    have short := G.dist_le rest
    have le := targetDistance_le G nonempty u _ ht
    obtain ⟨w,hw,rank⟩ := targetDistance_attains G nonempty u
    have upper := targetDistance_le G nonempty v w hw
    have triangle := conn.dist_triangle (u := v) (v := u) (w := w)
    have one : G.dist v u = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr edge
    rw [one,rank] at triangle
    simp only [SimpleGraph.Walk.length_cons] at length
    exact ⟨u,edge,by omega⟩

theorem targetDistance_lt_card {V : Type} [Fintype V] (G : SimpleGraph V) (conn : G.Connected)
    {target : V → Prop} (nonempty : ∃ t, target t) (v : V) :
    targetDistance G target nonempty v < Fintype.card V := by
  obtain ⟨t,_,eq⟩ := targetDistance_attains G nonempty v
  obtain ⟨p,hp,len⟩ := conn.exists_path_of_dist v t
  rw [← eq, ← len]
  exact hp.length_lt

/-- Choose all honest counters on an already constructed connected carrier.
A singleton target implements the anchor counter; the in-carrier neighbors
of a boundary vertex implement its visibility counter. -/
theorem carrier_counters {V : Type} [Fintype V] (G : SimpleGraph V) (carrier : V → Prop)
    (connected : (G.induce {v | carrier v}).Connected)
    (target : {v // carrier v} → Prop) (nonempty : ∃ t, target t) :
    ∃ d : {v // carrier v} → Nat,
      (∀ v, d v < Fintype.card V) ∧ (∀ v, d v = 0 ↔ target v) ∧
      ∀ v, 0 < d v → ∃ u, G.Adj v.val u.val ∧ d u + 1 = d v := by
  classical
  let H := G.induce {v | carrier v}
  let d := targetDistance H target nonempty
  refine ⟨d, ?_, targetDistance_zero H connected nonempty, ?_⟩
  · intro v
    exact (targetDistance_lt_card H connected nonempty v).trans_le
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  · intro v pos
    exact targetDistance_step H connected nonempty v pos

#print axioms carrier_counters
end K5Audit.Local
