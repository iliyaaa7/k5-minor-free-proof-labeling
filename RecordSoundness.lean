import Verifier

namespace K5Audit.Local
open Target

/-- A parsed view contains precisely the certificates of the adjacent vertices. -/
structure AcceptedViews {V : Type} (adj : V → V → Prop) (id : V → Nat)
    (torso : TorsoVerifier) where
  vertex : V → Parsed
  neighbors : V → List Parsed
  exactNeighbors : ∀ v c, c ∈ neighbors v ↔ ∃ w, adj v w ∧ vertex w = c
  accepted : ∀ v, check torso (id v) (vertex v) (neighbors v) = true
  homeHeld : ∀ v, ∃ h ∈ (vertex v).held, h.record = (vertex v).home
  rootHeld : ∀ v, ∃ h ∈ (vertex v).held, h.record = (vertex v).root
  shape : ∀ v h, h ∈ (vertex v).held → recordShape h.record = true

variable {V : Type} {adj : V → V → Prop} {id : V → Nat} {torso : TorsoVerifier}

theorem AcceptedViews.authentic (views : AcceptedViews adj id torso) (v : V) :
    (views.vertex v).id = id v :=
  (check_authenticates_identifier _ _ _ _ (views.accepted v)).symm

theorem AcceptedViews.anchor (views : AcceptedViews adj id torso)
    (v : V) (h : Held) (hh : h ∈ (views.vertex v).held) :
    ∃ w k, k ∈ (views.vertex w).held ∧ k.record = h.record ∧
      k.anchor = 0 ∧ id w = h.record.leader ∧ (views.vertex w).home = h.record := by
  have descend : ∀ n (v : V) (h : Held), h.anchor = n →
      h ∈ (views.vertex v).held →
      ∃ w k, k ∈ (views.vertex w).held ∧ k.record = h.record ∧
        k.anchor = 0 ∧ id w = h.record.leader ∧ (views.vertex w).home = h.record := by
    intro n
    induction n with
    | zero =>
      intro v h hn hh
      have ok := (accepted_record_checks _ _ _ _ (views.accepted v) h hh).1
      have facts : id v = h.record.leader ∧ (views.vertex v).home = h.record := by
        simpa [anchorOK, sameRecord, hn] using ok
      exact ⟨v, h, hh, rfl, hn, facts.1, facts.2⟩
    | succ n ih =>
      intro v h hn hh
      have ok := (accepted_record_checks _ _ _ _ (views.accepted v) h hh).1
      have step : ∃ u ∈ views.neighbors v, ∃ k ∈ u.held,
          k.record = h.record ∧ k.anchor + 1 = h.anchor := by
        have q := (Bool.and_eq_true_iff.mp ok).2
        simpa [anchorOK, sameRecord, hn, List.any_eq_true] using q
      obtain ⟨u, hu, k, hk, hrecord, hnext⟩ := step
      obtain ⟨w, _, rfl⟩ := (views.exactNeighbors v u).mp hu
      obtain ⟨z, item, hi, eq, hz, leader, home⟩ := ih w k (by omega) hk
      exact ⟨z, item, hi, eq.trans hrecord, hz,
        leader.trans (congrArg Record.leader hrecord), home.trans hrecord⟩
  exact descend h.anchor v h rfl hh

theorem AcceptedViews.uniqueRecord (views : AcceptedViews adj id torso)
    (injective : Function.Injective id)
    {v w : V} {h k : Held} (hh : h ∈ (views.vertex v).held) (hk : k ∈ (views.vertex w).held)
    (sameLeader : h.record.leader = k.record.leader) : h.record = k.record := by
  obtain ⟨a, _, _, _, _, ha, hhome⟩ := views.anchor v h hh
  obtain ⟨b, _, _, _, _, hb, khome⟩ := views.anchor w k hk
  have eq : a = b := injective (ha.trans (sameLeader.trans hb.symm))
  subst b
  exact hhome.symm.trans khome

theorem AcceptedViews.boundaryVisible (views : AcceptedViews adj id torso)
    (v : V) (h : Held) (hh : h ∈ (views.vertex v).held) {a : Boundary} {i : Nat}
    (position : (a, i) ∈ h.record.adhesion.zipIdx) :
    ∃ w u k, adj w u ∧ id u = a.id ∧ k ∈ (views.vertex w).held ∧ k.record = h.record := by
  have descend : ∀ n (v : V) (h : Held), h ∈ (views.vertex v).held →
      (a, i) ∈ h.record.adhesion.zipIdx → h.boundaryDistance[i]? = some n →
      ∃ w u k, adj w u ∧ id u = a.id ∧ k ∈ (views.vertex w).held ∧ k.record = h.record := by
    intro n
    induction n with
    | zero =>
      intro v h hh pos hd
      have ok := (accepted_record_checks _ _ _ _ (views.accepted v) h hh).2
      have find : ∃ c ∈ views.neighbors v, c.id = a.id := by
        simpa [boundaryOK, hd, List.any_eq_true] using
          (List.all_eq_true.mp ok (a,i) pos)
      obtain ⟨c, hc, eq⟩ := find
      obtain ⟨u, edge, rfl⟩ := (views.exactNeighbors v c).mp hc
      exact ⟨v, u, h, edge, (views.authentic u).symm.trans eq, hh, rfl⟩
    | succ n ih =>
      intro v h hh pos hd
      have ok := (accepted_record_checks _ _ _ _ (views.accepted v) h hh).2
      have step : ∃ c ∈ views.neighbors v, ∃ k ∈ c.held,
          k.record = h.record ∧ k.boundaryDistance[i]? = some n := by
        simpa [boundaryOK, hd, sameRecord, List.any_eq_true] using
          (List.all_eq_true.mp ok (a,i) pos)
      obtain ⟨c, hc, k, hk, eq, hnext⟩ := step
      obtain ⟨w, _, rfl⟩ := (views.exactNeighbors v c).mp hc
      obtain ⟨z, u, item, edge, uid, hi, eq'⟩ := ih w k hk (eq.symm ▸ pos) hnext
      exact ⟨z, u, item, edge, uid, hi, eq'.trans eq⟩
  have ok := (accepted_record_checks _ _ _ _ (views.accepted v) h hh).2
  have good := List.all_eq_true.mp ok (a,i) position
  cases hget : h.boundaryDistance[i]? with
  | none => simp [boundaryOK, hget] at good
  | some n => exact descend n v h hh position hget

theorem AcceptedViews.boundaryVisibleOfMem (views : AcceptedViews adj id torso)
    (v : V) (h : Held) (hh : h ∈ (views.vertex v).held) {a : Boundary}
    (membership : a ∈ h.record.adhesion) :
    ∃ w u k, adj w u ∧ id u = a.id ∧ k ∈ (views.vertex w).held ∧ k.record = h.record := by
  have indexed : a ∈ h.record.adhesion.zipIdx.map Prod.fst := by
    rw [List.zipIdx_map_fst]
    exact membership
  obtain ⟨⟨value, index⟩, pos, eq⟩ := List.mem_map.mp indexed
  cases eq
  exact views.boundaryVisible v h hh pos

theorem AcceptedViews.edgeCoverage (views : AcceptedViews adj id torso)
    {v w : V} (edge : adj v w) :
    (views.vertex w).home.leader = (views.vertex v).home.leader ∨
    (∃ a ∈ (views.vertex v).home.adhesion, a.id = id w) ∨
    (∃ a ∈ (views.vertex w).home.adhesion, a.id = id v) := by
  have neighbor := (views.exactNeighbors v (views.vertex w)).mpr ⟨w, edge, rfl⟩
  have ok := (accepted_structure_checks _ _ _ _ (views.accepted v)).2 _ neighbor
  simpa [coversEdge, findBoundary, Bool.or_assoc, views.authentic w] using ok

theorem AcceptedViews.parentLocal (views : AcceptedViews adj id torso)
    (v : V) (r : Record) (seen : r ∈ visibleRecords (views.vertex v) (views.neighbors v))
    (boundary : (findBoundary r (id v)).isSome) :
    ∃ p ∈ visibleRecords (views.vertex v) (views.neighbors v),
      r.parent = some p.leader ∧ p.depth + 1 = r.depth ∧
      ((views.vertex v).home.leader = p.leader ∨ ∃ a ∈ p.adhesion, a.id = id v) := by
  let records := visibleRecords (views.vertex v) (views.neighbors v)
  have ok := (accepted_structure_checks _ _ _ _ (views.accepted v)).1 _ seen boundary
  cases ha : findBoundary r (id v) with
  | none => simp [ha] at boundary
  | some a =>
    let pred := fun p : Record => r.parent == some p.leader && p.depth + 1 == r.depth
    cases hp : records.find? pred with
    | none => simp [parentOK, ha, records, pred, hp] at ok
    | some p =>
      have hp' : r.parent = some p.leader ∧ p.depth + 1 = r.depth := by
        simpa [pred] using List.find?_some hp
      refine ⟨p, List.mem_of_find?_eq_some hp, hp'.1, hp'.2, ?_⟩
      by_cases home : (views.vertex v).home.leader = p.leader
      · exact Or.inl home
      · right
        have canonicalSome : (canonical (views.vertex v) p).isSome = true := by
          cases hc : canonical (views.vertex v) p <;>
            simp [parentOK, ha, records, pred, hp, hc] at ok ⊢
        simpa [canonical, home, views.authentic v, findBoundary] using canonicalSome

def AcceptedViews.HasRecord (views : AcceptedViews adj id torso) (r : Record) : Prop :=
  ∃ v h, h ∈ (views.vertex v).held ∧ h.record = r

theorem AcceptedViews.homeHasRecord (views : AcceptedViews adj id torso) (v : V) :
    views.HasRecord (views.vertex v).home := by
  obtain ⟨h, hh, eq⟩ := views.homeHeld v
  exact ⟨v, h, hh, eq⟩

theorem AcceptedViews.visibleHasRecord (views : AcceptedViews adj id torso) (v : V)
    {r : Record} (seen : r ∈ visibleRecords (views.vertex v) (views.neighbors v)) :
    views.HasRecord r := by
  obtain ⟨c, hc, hr⟩ := List.mem_flatMap.mp seen
  obtain ⟨h, hh, eq⟩ := List.mem_map.mp hr
  rcases List.mem_cons.mp hc with heq | neighbor
  · subst c
    exact ⟨v, h, hh, eq⟩
  · obtain ⟨w, _, rfl⟩ := (views.exactNeighbors v c).mp neighbor
    exact ⟨w, h, hh, eq⟩

theorem AcceptedViews.ancestryStep (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x)
    {r : Record} (hr : views.HasRecord r) {a : Boundary} (ha : a ∈ r.adhesion) :
    ∃ u p, id u = a.id ∧ views.HasRecord p ∧
      r.parent = some p.leader ∧ p.depth + 1 = r.depth ∧
      ((views.vertex u).home.leader = p.leader ∨ ∃ b ∈ p.adhesion, b.id = a.id) := by
  obtain ⟨v, h, hh, rfl⟩ := hr
  obtain ⟨w, u, k, edge, hid, hk, eq⟩ := views.boundaryVisibleOfMem v h hh ha
  have seen : h.record ∈ visibleRecords (views.vertex u) (views.neighbors u) := by
    apply List.mem_flatMap.mpr
    exact ⟨views.vertex w, List.mem_cons_of_mem _
      ((views.exactNeighbors u _).mpr ⟨w, symm edge, rfl⟩), List.mem_map.mpr ⟨k,hk,eq⟩⟩
  have found : (findBoundary h.record (id u)).isSome := by
    simp only [findBoundary, List.find?_isSome]
    exact ⟨a, ha, by simp [hid]⟩
  obtain ⟨p, hp, parent, depth, member⟩ := views.parentLocal u h.record seen found
  exact ⟨u, p, hid, views.visibleHasRecord u hp, parent, depth, by simpa [hid] using member⟩

theorem mapM_members {α β : Type} (f : α → Option β)
    (xs : List α) (ys : List β) (result : xs.mapM f = some ys) (y : β) :
    y ∈ ys ↔ ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    simp at result
    subst ys
    simp
  | cons x xs ih =>
    cases hf : f x with
    | none => simp [List.mapM_cons, hf] at result
    | some z =>
      cases htail : xs.mapM f with
      | none => simp [List.mapM_cons, hf, htail] at result
      | some zs =>
        simp [List.mapM_cons, hf, htail] at result
        subst ys
        simp [ih zs htail, hf, List.mem_cons, or_and_right, exists_or]
        exact or_congr eq_comm Iff.rfl

/-- Convert accepting executions on actual bit messages into exact parsed views. -/
noncomputable def acceptedViewsOfBits {n : Nat} (G : SimpleGraph (Fin n))
    (dec : DecidableRel G.Adj) (id : Fin n → Nat) (bits : Fin n → Bits)
    (planar : PlanarVerifier) (allAccept : AcceptAll (verifier planar) G dec id bits) :
    AcceptedViews G.Adj id (checkTorso planar) := by
  classical
  let messages v := (localView G dec bits v).sort (· ≤ ·)
  have parsed : ∀ v, ∃ a ns, parseCertificate (bits v) = some a ∧
      (messages v).mapM parseCertificate = some ns ∧ check (checkTorso planar) (id v) a ns = true :=
    fun v => verifyList_accepts_view _ _ _ _ (allAccept v)
  choose a ns pa pn pc using parsed
  refine ⟨a, ns, ?_, pc, fun v => (parseCertificate_records (pa v)).1,
    fun v => (parseCertificate_records (pa v)).2.1,
    fun v => (parseCertificate_records (pa v)).2.2⟩
  intro v c
  rw [mapM_members _ _ _ (pn v)]
  have links (b : Bits) : b ∈ messages v ↔ ∃ u, G.Adj v u ∧ bits u = b := by
    letI := dec
    simp [messages, localView, Multiset.mem_sort, Multiset.mem_map]
  constructor
  · rintro ⟨b, hb, eq⟩
    obtain ⟨u, edge, rfl⟩ := (links b).mp hb
    exact ⟨u, edge, Option.some.inj ((pa u).symm.trans eq)⟩
  · rintro ⟨u, edge, rfl⟩
    exact ⟨bits u, (links (bits u)).mpr ⟨u, edge, rfl⟩, pa u⟩

#print axioms AcceptedViews.uniqueRecord
#print axioms AcceptedViews.boundaryVisible
end K5Audit.Local
