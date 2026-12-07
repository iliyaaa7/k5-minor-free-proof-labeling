import TorsoSoundness

namespace K5Audit.Local
open Target

/-- Conditions for the three possible sources of an entry in the local torso view. -/
def Reports (id : Nat) (neighbors : List Parsed) (boundaryRecords : List Record)
    (r : Record) (x : Nat) (label : Bits) : Prop :=
  (∃ u ∈ neighbors, u.id = x ∧
    (u.home.leader = r.leader ∨ (findBoundary r u.id).isSome) ∧ canonical u r = some label) ∨
  ((findBoundary r id).isSome ∧ ∃ a ∈ r.adhesion, a.id = x ∧ a.own = label) ∨
  (∃ c ∈ boundaryRecords, c.parent = some r.leader ∧
    ∃ a ∈ c.adhesion, a.id = x ∧ a.parentLabel = label)

theorem simulatedInput_exists (id : Nat) (v : Parsed) (neighbors : List Parsed)
    (boundaryRecords : List Record) (r : Record) (own : Bits) (global : Nat → Bits)
    (self : canonical v r = some own)
    (real : ∀ u ∈ neighbors, u.home.leader = r.leader ∨ (findBoundary r u.id).isSome →
      u.id ≠ id ∧ canonical u r = some (global u.id))
    (reports : ∀ x l, x ≠ id → Reports id neighbors boundaryRecords r x l → l = global x) :
    ∃ ms, simulatedInput id v neighbors boundaryRecords r = some (own,ms) ∧
      (∀ x l, (x,l) ∈ ms ↔ x ≠ id ∧ Reports id neighbors boundaryRecords r x l) ∧
      ms.Nodup ∧ List.Sorted (fun a b => a.1 ≤ b.1) ms := by
  let genuine := neighbors.filter (fun u =>
    u.home.leader == r.leader || (findBoundary r u.id).isSome)
  let decoder := fun (u : Parsed) => (canonical u r).map (fun label => (u.id,label))
  let pLabels := if (findBoundary r id).isSome then
      (r.adhesion.filter (·.id != id)).map (fun a => (a.id,a.own))
    else []
  let cLabels := (boundaryRecords.filter (·.parent == some r.leader)).flatMap (fun c =>
    (c.adhesion.filter (·.id != id)).map (fun a => (a.id,a.parentLabel)))
  let asPair := fun (u : Parsed) => (u.id,global u.id)
  have readReal : genuine.mapM decoder = some (genuine.map asPair) := by
    have readEach : ∀ u ∈ genuine, decoder u = some (asPair u) := by
      intro u hu
      obtain ⟨hm,hf⟩ := List.mem_filter.mp hu
      have h := (real u hm (by simpa using hf)).2
      simp [decoder, asPair, h]
    generalize h : genuine = us at readEach ⊢
    clear h
    induction us with
    | nil => rfl
    | cons hd tl ih =>
      have first := readEach hd (by simp)
      have rest := ih (fun u hu => readEach u (List.mem_cons_of_mem _ hu))
      simp [List.mapM_cons,first,rest]
  let raw := genuine.map asPair ++ pLabels ++ cLabels
  have good (x : Nat) (l : Bits) (h : (x,l) ∈ raw) :
      x ≠ id ∧ Reports id neighbors boundaryRecords r x l := by
    simp only [raw,List.mem_append,or_assoc] at h
    rcases h with hr | hp | hc
    · obtain ⟨u,hu,eq⟩ := List.mem_map.mp hr
      have ux : u.id = x := congrArg Prod.fst eq
      have ul : global u.id = l := congrArg Prod.snd eq
      obtain ⟨hm,hf⟩ := List.mem_filter.mp hu
      have inside : u.home.leader = r.leader ∨ (findBoundary r u.id).isSome := by simpa using hf
      obtain ⟨ne,label⟩ := real u hm inside
      exact ⟨ux ▸ ne,Or.inl ⟨u,hm,ux,inside,ul ▸ label⟩⟩
    · by_cases present : (findBoundary r id).isSome
      · simp [pLabels,present] at hp
        obtain ⟨a,⟨ha,ne⟩,eq,label⟩ := hp
        exact ⟨eq ▸ ne,Or.inr (Or.inl ⟨present,a,ha,eq,label⟩)⟩
      · simp [pLabels,present] at hp
    · simp [cLabels,List.mem_flatMap] at hc
      obtain ⟨c,⟨hc,cp⟩,a,⟨hm,ne⟩,eq,label⟩ := hc
      exact ⟨eq ▸ ne,Or.inr (Or.inr ⟨c,hc,cp,a,hm,eq,label⟩)⟩
  have unique : uniqueLabels raw = some raw.dedup := by
    unfold uniqueLabels
    have agree : raw.all (fun p => raw.all (fun q => p.1 != q.1 || p.2 == q.2)) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      apply List.all_eq_true.mpr
      intro q hq
      by_cases same : p.1 = q.1
      · have lp := reports _ _ (good p.1 p.2 hp).1 (good p.1 p.2 hp).2
        have lq := reports _ _ (good q.1 q.2 hq).1 (good q.1 q.2 hq).2
        simp [same,lp,lq]
      · simp [same]
    simp [agree]
  have noSelf : raw.dedup.any (·.1 == id) = false := by
    cases hx : raw.dedup.any (·.1 == id)
    · rfl
    · obtain ⟨⟨x,l⟩,member,eq⟩ := List.any_eq_true.mp hx
      exact ((good x l (List.mem_dedup.mp member)).1 (by simpa using eq)).elim
  let ms := raw.dedup.mergeSort (fun a b => a.1 ≤ b.1)
  have computed : simulatedInput id v neighbors boundaryRecords r = some (own,ms) := by
    change ((canonical v r).bind fun label =>
      (genuine.mapM decoder).bind fun rl => (uniqueLabels (rl ++ pLabels ++ cLabels)).bind fun view =>
        if view.any (·.1 == id) then none else
          some (label, view.mergeSort (fun a b => a.1 ≤ b.1))) = some (own,ms)
    have h : uniqueLabels (genuine.map asPair ++ pLabels ++ cLabels) = some raw.dedup := unique
    simp only [self,readReal,h,noSelf,ms,Option.bind,Bool.false_eq_true,↓reduceIte]
  refine ⟨ms,computed,(simulatedInput_spec computed).2, ?_, ?_⟩
  · exact (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)
  · have hsort := List.sorted_mergeSort
      (le := fun (a b : Nat × Bits) => decide (a.1 ≤ b.1))
      (fun a b c ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
      (fun a b => Bool.or_eq_true_iff.mpr ((Nat.le_total a.1 b.1).imp decide_eq_true decide_eq_true))
      raw.dedup
    simpa [ms,List.Sorted] using hsort

#print axioms simulatedInput_exists
end K5Audit.Local
