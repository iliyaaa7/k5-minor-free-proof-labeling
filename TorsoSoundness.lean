import Reconstruction

namespace K5Audit.Local
open Target

theorem simulatedInput_spec {id : Nat} {v : Parsed} {neighbors : List Parsed}
    {boundaryRecords : List Record} {r : Record} {own : Bits} {messages : List (Nat × Bits)}
    (computed : simulatedInput id v neighbors boundaryRecords r = some (own, messages)) :
    canonical v r = some own ∧ ∀ x l, (x, l) ∈ messages ↔ x ≠ id ∧
      ((∃ u ∈ neighbors, u.id = x ∧
        (u.home.leader = r.leader ∨ (findBoundary r u.id).isSome) ∧
        canonical u r = some l) ∨
       ((findBoundary r id).isSome ∧ ∃ a ∈ r.adhesion, a.id = x ∧ a.own = l) ∨
       (∃ c ∈ boundaryRecords, c.parent = some r.leader ∧
         ∃ a ∈ c.adhesion, a.id = x ∧ a.parentLabel = l)) := by
  let real := neighbors.filter (fun u =>
    u.home.leader == r.leader || (findBoundary r u.id).isSome)
  let decoder := fun (u : Parsed) => (canonical u r).map (fun label => (u.id, label))
  let pLabels := if (findBoundary r id).isSome then
      (r.adhesion.filter (·.id != id)).map (fun a => (a.id, a.own))
    else []
  let cLabels := (boundaryRecords.filter (·.parent == some r.leader)).flatMap (fun c =>
    (c.adhesion.filter (·.id != id)).map (fun a => (a.id, a.parentLabel)))
  cases hc : canonical v r with
  | none => simp [simulatedInput, hc, bind, Option.bind] at computed
  | some label =>
    change ((canonical v r).bind fun label =>
      (real.mapM decoder).bind fun rl => (uniqueLabels (rl ++ pLabels ++ cLabels)).bind fun view =>
        if view.any (·.1 == id) then none
        else some (label, view.mergeSort (fun a b => a.1 ≤ b.1))) = some (own, messages) at computed
    cases hr : real.mapM decoder with
    | none => simp [hc, hr, Option.bind] at computed
    | some rl =>
      let all := rl ++ pLabels ++ cLabels
      cases hu : uniqueLabels all with
      | none =>
        have hu' : uniqueLabels (rl ++ pLabels ++ cLabels) = none := hu
        simp only [hc, hr, hu', Option.bind] at computed
        contradiction
      | some view =>
        have hu' : uniqueLabels (rl ++ pLabels ++ cLabels) = some view := hu
        simp only [hc, hr, hu', Option.bind] at computed
        split at computed
        · contradiction
        · next noSelf =>
          obtain rfl : label = own := congrArg Prod.fst (Option.some.inj computed)
          have msg : view.mergeSort (fun a b => a.1 ≤ b.1) = messages := congrArg Prod.snd (Option.some.inj computed)
          have eq : all.dedup = view := by
            unfold uniqueLabels at hu
            split at hu
            · exact Option.some.inj hu
            · contradiction
          refine ⟨rfl, ?_⟩
          intro x l
          rw [← msg, (List.mergeSort_perm _ _).mem_iff, ← eq, List.mem_dedup]
          have nonloop (h : (x,l) ∈ all) : x ≠ id := by
            intro self
            exact noSelf (List.any_eq_true.mpr ⟨(x,l), eq ▸ List.mem_dedup.mpr h, by simp [self]⟩)
          have realIff : (x,l) ∈ rl ↔
              ∃ u ∈ neighbors, u.id = x ∧
                (u.home.leader = r.leader ∨ (findBoundary r u.id).isSome) ∧ canonical u r = some l := by
            rw [mapM_members _ _ _ hr]
            constructor
            · rintro ⟨u, hu, hh⟩
              obtain ⟨hm,hf⟩ := List.mem_filter.mp hu
              cases opt : canonical u r with
              | none => simp [decoder, opt] at hh
              | some b =>
                have eq := Option.some.inj (show some (u.id,b) = some (x,l) by simpa [decoder, opt] using hh)
                exact ⟨u, hm, congrArg Prod.fst eq, by simpa using hf,
                  opt.trans (congrArg (fun p => some p.2) eq)⟩
            · rintro ⟨u, hu, rfl, filter, h⟩
              exact ⟨u, List.mem_filter.mpr ⟨hu, by simpa using filter⟩, by simp [decoder, h]⟩
          constructor
          · intro h
            refine ⟨nonloop h, ?_⟩
            simp only [all, List.mem_append, realIff, or_assoc] at h
            rcases h with realSource | parentSource | childSource
            · exact Or.inl realSource
            · right; left
              by_cases present : (findBoundary r id).isSome
              · simp [pLabels, present] at parentSource
                obtain ⟨a, ⟨ha, _⟩, ai, al⟩ := parentSource
                exact ⟨present,a,ha,ai,al⟩
              · simp [pLabels, present] at parentSource
            · right; right
              simp [cLabels, List.mem_flatMap] at childSource
              obtain ⟨c, ⟨hc, hp⟩, a, ⟨ha, _⟩, ai, al⟩ := childSource
              exact ⟨c,hc,hp,a,ha,ai,al⟩
          · rintro ⟨ne,h⟩
            simp only [all, List.mem_append, realIff, or_assoc]
            rcases h with realSource | ⟨present,a,ha,ai,al⟩ | ⟨c,hc,hp,a,ha,ai,al⟩
            · exact Or.inl realSource
            · right; left
              simp [pLabels, present]
              exact ⟨a,⟨ha,ai.symm ▸ ne⟩,ai,al⟩
            · right; right
              simp [cLabels, List.mem_flatMap]
              exact ⟨c,⟨hc,hp⟩,a,⟨ha,ai.symm ▸ ne⟩,ai,al⟩


variable {V : Type} {adj : V → V → Prop} {id : V → Nat} {torso : TorsoVerifier}

theorem boundary_lookup (views : AcceptedViews adj id torso)
    {t : Nodes views} {a : Boundary} (ha : a ∈ t.val.adhesion) :
    findBoundary t.val a.id = some a := by
  obtain ⟨v,h,hh,eq⟩ := t.property
  have shape := views.shape v h hh
  have nodup : (t.val.adhesion.map Boundary.id).Nodup := by
    simp only [recordShape, Bool.and_eq_true_iff, decide_eq_true_eq] at shape
    exact eq ▸ shape.1.1.1.2
  have found : (findBoundary t.val a.id).isSome := by
    simp [findBoundary, List.find?_isSome]
    exact ⟨a, ha, rfl⟩
  cases hf : findBoundary t.val a.id with
  | none => simp [hf] at found
  | some b =>
    have hm := List.mem_of_find?_eq_some hf
    have hb : b.id = a.id := by simpa using List.find?_some hf
    rw [List.inj_on_of_nodup_map nodup hm ha hb]

def childOf (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (t c : Nodes views) : Prop :=
  depth c ≠ 0 ∧ parentNode views symm c = t

theorem child_record_iff (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (injective : Function.Injective id)
    (t c : Nodes views) :
    c.val.parent = some t.val.leader ↔ childOf views symm t c := by
  constructor
  · intro hc
    have pos : depth c ≠ 0 := by
      intro zero
      obtain ⟨v,h,hh,eq⟩ := c.property
      have fmt : recordShape c.val = true := eq ▸ views.shape v h hh
      simp [recordShape, show c.val.depth = 0 from zero, hc] at fmt
    have hp := (parent_spec views symm c pos).1
    exact ⟨pos, leader_injective views injective (Option.some.inj (hp.symm.trans hc))⟩
  · rintro ⟨pos, eq⟩
    simpa [eq] using (parent_spec views symm c pos).1

theorem boundary_seen (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (injective : Function.Injective id)
    {t : Nodes views} {v : V} (av : adhesion views t v) :
    t.val ∈ visibleRecords (views.vertex v) (views.neighbors v) := by
  obtain ⟨a, ha, aid⟩ := av
  obtain ⟨z,h,hh,eq⟩ := t.property
  obtain ⟨w,u,k,edge,hid,hk,record⟩ := views.boundaryVisibleOfMem z h hh (eq.symm ▸ ha)
  have uv : u = v := injective (hid.trans aid)
  subst u
  apply List.mem_flatMap.mpr
  exact ⟨views.vertex w, List.mem_cons_of_mem _
    ((views.exactNeighbors v _).mpr ⟨w, symm edge, rfl⟩),
    List.mem_map.mpr ⟨k,hk,record.trans eq⟩⟩

theorem checked_parent_label (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (injective : Function.Injective id)
    {t c : Nodes views} (child : childOf views symm t c)
    {v : V} {a : Boundary} (ha : a ∈ c.val.adhesion) (aid : a.id = id v) :
    canonical (views.vertex v) t.val = some a.parentLabel := by
  have seen := boundary_seen views symm injective (t := c) ⟨a,ha,aid⟩
  have lookup : findBoundary c.val (id v) = some a := aid ▸ boundary_lookup views ha
  have ok := (accepted_structure_checks _ _ _ _ (views.accepted v)).1 _ seen (by simp [lookup])
  let records := visibleRecords (views.vertex v) (views.neighbors v)
  let pred := fun p : Record => c.val.parent == some p.leader && p.depth + 1 == c.val.depth
  cases hp : records.find? pred with
  | none => simp [parentOK, lookup, records, pred, hp] at ok
  | some p =>
    have hclaim : c.val.parent = some p.leader := by
      have truth := List.find?_some hp
      exact of_decide_eq_true (by simpa [pred] using (Bool.and_eq_true_iff.mp truth).1)
    have held := views.visibleHasRecord v (List.mem_of_find?_eq_some hp)
    have eq : (⟨p,held⟩ : Nodes views) = t :=
      leader_injective views injective
        (Option.some.inj (hclaim.symm.trans ((child_record_iff views symm injective t c).mpr child)))
    have valEq : p = t.val := congrArg Subtype.val eq
    cases hc : canonical (views.vertex v) p with
    | none => simp [parentOK, lookup, records, pred, hp, hc] at ok
    | some l =>
      have el : l = a.parentLabel := by simpa [parentOK, lookup, records, pred, hp, hc] using ok
      simpa [valEq, el] using hc


theorem boundary_lookup_iff (views : AcceptedViews adj id torso) (t : Nodes views) (v : V) :
    (findBoundary t.val (id v)).isSome ↔ adhesion views t v := by
  simp [findBoundary, adhesion, List.find?_isSome]

theorem canonical_boundary (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (injective : Function.Injective id)
    {t : Nodes views} {v : V} {a : Boundary} (ha : a ∈ t.val.adhesion) (aid : a.id = id v) :
    canonical (views.vertex v) t.val = some a.own := by
  have step := boundary_parent views symm injective
  have smaller := (adhesion_home_depth (homeNode views) (adhesion views)
    (parentNode views symm) depth step t v ⟨a,ha,aid⟩).1
  have distinct : (views.vertex v).home.leader ≠ t.val.leader := by
    intro eq
    exact (Nat.ne_of_lt smaller) (congrArg depth
      (leader_injective views injective (a₁ := homeNode views v) eq))
  have lookup := boundary_lookup views ha
  simp [canonical, bind, Option.bind, distinct, views.authentic v, ← aid, lookup]

/-- The label read by the torso verifier from a member of its mathematical bag. -/
def torsoLabel (views : AcceptedViews adj id torso) (t : Nodes views) (v : V) : Bits :=
  (canonical (views.vertex v) t.val).getD []

theorem executable_torso_view (views : AcceptedViews adj id torso)
    (symm : ∀ ⦃x y⦄, adj x y → adj y x) (injective : Function.Injective id)
    {v : V} {t : Nodes views} (member : Bag (homeNode views) (adhesion views) t v) :
    ∃ messages,
      torso (id v) (torsoLabel views t v) messages = true ∧
      ∀ x l, (x,l) ∈ messages ↔ ∃ u, id u = x ∧
        TorsoAdj adj (homeNode views) (adhesion views) (childOf views symm) t v u ∧
        l = torsoLabel views t u := by
  let visible := (visibleRecords (views.vertex v) (views.neighbors v)).filter
    (fun c => (findBoundary c (id v)).isSome)
  have run := bag_runs_torso_check views symm injective v t member
  obtain ⟨own, ms, exec, accepts⟩ := torsoOK_has_input run
  obtain ⟨ownLabel, entries⟩ := simulatedInput_spec exec
  refine ⟨ms, by simpa [torsoLabel, ownLabel] using accepts, ?_⟩
  have labelExists (u : V) (hu : Bag (homeNode views) (adhesion views) t u) :
      canonical (views.vertex u) t.val = some (torsoLabel views t u) := by
    obtain ⟨label, _, exec, _⟩ := torsoOK_has_input (bag_runs_torso_check views symm injective u t hu)
    have eq := (simulatedInput_spec exec).1
    simp [torsoLabel, eq]
  have value (u : V) (l : Bits) (h : canonical (views.vertex u) t.val = some l) :
      l = torsoLabel views t u := by simp [torsoLabel,h]
  have member_iff (u : V) :
      ((views.vertex u).home.leader = t.val.leader ∨ (findBoundary t.val (id u)).isSome) ↔
      Bag (homeNode views) (adhesion views) t u := by
    rw [boundary_lookup_iff views]
    exact or_congr ⟨fun eq => leader_injective views injective eq,
      fun eq => congrArg (fun p : Nodes views => p.val.leader) eq⟩ Iff.rfl
  intro x l
  rw [entries]
  constructor
  · rintro ⟨notSelf, real | separator | childReport⟩
    · obtain ⟨p, hp, advertised, inBag, label⟩ := real
      obtain ⟨u, edge, rfl⟩ := (views.exactNeighbors v p).mp hp
      have ux := (views.authentic u).symm.trans advertised
      have hu := (member_iff u).mp (by simpa [views.authentic u] using inBag)
      refine ⟨u, ux, ⟨?_, member, hu, Or.inl edge⟩, value u l label⟩
      rintro rfl
      exact notSelf ux.symm
    · obtain ⟨atV, a, ha, aid, al⟩ := separator
      obtain ⟨w,h,hh,eq⟩ := t.property
      obtain ⟨_,u,_,_,uid,_,_⟩ := views.boundaryVisibleOfMem w h hh (eq.symm ▸ ha)
      have ux := uid.trans aid
      have hv := (boundary_lookup_iff views t v).mp atV
      have hu : adhesion views t u := ⟨a,ha,uid.symm⟩
      refine ⟨u, ux, ⟨?_, member, Or.inr hu, Or.inr (Or.inl ⟨hv,hu⟩)⟩,
        value u l (al ▸ canonical_boundary views symm injective ha uid.symm)⟩
      rintro rfl
      exact notSelf ux.symm
    · obtain ⟨c, hc, parent, a, ha, aid, al⟩ := childReport
      obtain ⟨seen, atV⟩ := List.mem_filter.mp hc
      let cn : Nodes views := ⟨c, views.visibleHasRecord v seen⟩
      have ch := (child_record_iff views symm injective t cn).mp parent
      obtain ⟨w,h,hh,eq⟩ := cn.property
      change h.record = c at eq
      obtain ⟨_,u,_,_,uid,_,_⟩ := views.boundaryVisibleOfMem w h hh (eq.symm ▸ ha)
      have ux := uid.trans aid
      have cv := (boundary_lookup_iff views cn v).mp atV
      have cu : adhesion views cn u := ⟨a,ha,uid.symm⟩
      have hu := (boundary_parent views symm injective cn u cu).2
      rw [ch.2] at hu
      refine ⟨u, ux, ⟨?_, member, hu, Or.inr (Or.inr ⟨cn,ch,cv,cu⟩)⟩,
        value u l (al ▸ checked_parent_label views symm injective ch ha uid.symm)⟩
      rintro rfl
      exact notSelf ux.symm
  · rintro ⟨u,rfl,⟨ne,_,hu,real | separator | childReport⟩,rfl⟩
    all_goals refine ⟨fun same => ne (injective same.symm), ?_⟩
    · left
      refine ⟨views.vertex u, (views.exactNeighbors v _).mpr ⟨u,real,rfl⟩,
        views.authentic u, ?_, labelExists u hu⟩
      simpa [views.authentic u] using (member_iff u).mpr hu
    · right; left
      obtain ⟨hv, a, ha, aid⟩ := separator
      exact ⟨(boundary_lookup_iff views t v).mpr hv, a, ha, aid,
        value u a.own (canonical_boundary views symm injective ha aid)⟩
    · right; right
      obtain ⟨c,ch,cv,a,ha,aid⟩ := childReport
      refine ⟨c.val, List.mem_filter.mpr ⟨boundary_seen views symm injective cv,
        (boundary_lookup_iff views c v).mpr cv⟩, (child_record_iff views symm injective t c).mpr ch,
        a,ha,aid,value u a.parentLabel (checked_parent_label views symm injective ch ha aid)⟩

#print axioms executable_torso_view
end K5Audit.Local
