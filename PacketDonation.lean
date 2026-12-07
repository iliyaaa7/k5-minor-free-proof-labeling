import TourCodec

namespace K5Audit.Local

/-- One or two lifted edges in a packet, listed in the orientation given
by the original vertex ranks. -/
abbrev EdgeCopies := VisitEdge × Option VisitEdge

def EdgeCopies.list (copies : EdgeCopies) : List VisitEdge :=
  copies.1 :: copies.2.toList

private theorem filter_eq_singleton {V : Type} [DecidableEq V] {v : V} (xs : List V) (unique : xs.Nodup)
    (test : V → Bool) (atMost : ∀ x, test x = true ↔ x = v) :
    xs.filter test = if v ∈ xs then [v] else [] := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨notTail,nd⟩ := List.nodup_cons.mp unique
    by_cases eq : a = v
    · subst a
      have yes := (atMost v).mpr rfl
      simp [List.filter_cons,yes,ih nd,notTail]
    · have no : test a = false := Bool.eq_false_iff.mpr (fun h => eq ((atMost a).mp h))
      simp [List.filter_cons,no,ih nd,Ne.symm eq]

namespace PacketDonation
variable {V : Type} [DecidableEq V] (neighbors : V → Finset V) (rank order : V → Nat)
variable (copies : V → V → EdgeCopies) (marks : V → TourMark) (isolated : V → PathLabel)

def assigned (v : V) : Finset V := (neighbors v).filter (fun u => order v < order u)

def packet (v u : V) : TourPacket :=
  let data := if rank v < rank u then copies v u else copies u v
  ⟨rank u,data.1,data.2⟩

noncomputable def label (v : V) : TourLabel :=
  ⟨marks v,isolated v,(assigned neighbors order v).toList.map (packet rank copies v)⟩

omit [DecidableEq V] in
theorem cap (v : V) (count : (assigned neighbors order v).card ≤ 5) :
    (label neighbors rank order copies marks isolated v).packets.length ≤ 5 := by
  simpa [label] using count

private theorem read_owned (v u : V) (injective : Function.Injective rank) :
    ((label neighbors rank order copies marks isolated v).packets.filter (fun p => p.remote == rank u)) =
      if u ∈ assigned neighbors order v then [packet rank copies v u] else [] := by
  classical
  let donor := assigned neighbors order v
  have cut : ∀ w, (rank w == rank u) = true ↔ w = u := by
    intro w
    simpa only [beq_iff_eq] using injective.eq_iff (a := w) (b := u)
  unfold label
  rw [List.filter_map]
  change (donor.toList.filter (fun w => rank w == rank u)).map (packet rank copies v) = _
  rw [filter_eq_singleton _ (Finset.nodup_toList _) _ cut]
  simp only [Finset.mem_toList]
  by_cases m : u ∈ donor <;> simp [donor,m]

/-- An edge's two endpoints retrieve the same packet. Its storage is
bounded by the number of outgoing edges in the supplied order. -/
theorem resolve_on_edge (injective : Function.Injective rank) (orderInj : Function.Injective order)
    {v u : V} (ne : v ≠ u) (vu : u ∈ neighbors v) (uv : v ∈ neighbors u) :
    resolvePackets (rank v) (rank u)
      (label neighbors rank order copies marks isolated v)
      (label neighbors rank order copies marks isolated u) =
      some (if rank v < rank u then (copies v u).list else (copies u v).list.map Prod.swap) := by
  classical
  have ranks : rank v ≠ rank u := fun h => ne (injective h)
  have orders : order v ≠ order u := fun h => ne (orderInj h)
  have forPair {a b : V} (ranked : rank a < rank b)
      (different : order a ≠ order b) (ab : b ∈ neighbors a) (ba : a ∈ neighbors b) :
      ∃ p, packetFor (rank a) (rank b)
        (label neighbors rank order copies marks isolated a)
        (label neighbors rank order copies marks isolated b) = some p ∧
        p.edges = (copies a b).list := by
    unfold packetFor
    rw [read_owned neighbors rank order copies marks isolated a b injective,
      read_owned neighbors rank order copies marks isolated b a injective]
    by_cases owner : order a < order b
    · have later : ¬ order b < order a := by omega
      refine ⟨packet rank copies a b,?_,?_⟩
      · simp [assigned,ab,ba,owner,later]
      · simp [TourPacket.edges,packet,ranked,EdgeCopies.list]
    · have later : order b < order a := by omega
      refine ⟨packet rank copies b a,?_,?_⟩
      · simp [assigned,ab,ba,owner,later]
      · simp [TourPacket.edges,packet,show ¬ rank b < rank a by omega,EdgeCopies.list]
  by_cases forward : rank v < rank u
  · obtain ⟨p,hp,body⟩ := forPair forward orders vu uv
    simp [resolvePackets,forward,hp,body]
  · have back : rank u < rank v := by omega
    obtain ⟨p,hp,body⟩ := forPair back orders.symm uv vu
    simp [resolvePackets,forward,back,hp,body]

theorem collect_on_neighbors (injective : Function.Injective rank)
    (orderInj : Function.Injective order) (v : V) (xs : List V)
    (adjacent : ∀ u ∈ xs, v ≠ u ∧ u ∈ neighbors v ∧ v ∈ neighbors u) :
    collectTourEdges (rank v) (label neighbors rank order copies marks isolated v)
      (xs.map (fun u => (rank u,label neighbors rank order copies marks isolated u))) =
    some (xs.flatMap (fun u =>
      if rank v < rank u then (copies v u).list else (copies u v).list.map Prod.swap)) := by
  let get u := if rank v < rank u then (copies v u).list else (copies u v).list.map Prod.swap
  let payload u := label neighbors rank order copies marks isolated u
  have run (ls : List V) (edges : ∀ u ∈ ls, v ≠ u ∧ u ∈ neighbors v ∧ v ∈ neighbors u) :
      (ls.map (fun u => (rank u,payload u))).mapM
        (fun p => resolvePackets (rank v) p.1 (payload v) p.2) =
        some (ls.map get) := by
    induction ls with
    | nil => rfl
    | cons u ls ih =>
      obtain ⟨ne,vu,uv⟩ := edges u (by simp)
      have h := resolve_on_edge neighbors rank order copies marks isolated injective orderInj ne vu uv
      have tail := ih (fun w hw => edges w (List.mem_cons_of_mem _ hw))
      change (List.mapM (fun p => resolvePackets (rank v) p.1 (payload v) p.2) ((rank u,payload u) :: ls.map (fun w => (rank w,payload w)))) = _
      simp only [List.mapM_cons,show resolvePackets (rank v) (rank u) (payload v) (payload u) =
        some (get u) from h,tail,pure,bind,Option.bind,List.map_cons]
  unfold collectTourEdges
  rw [run xs adjacent]
  rfl

end PacketDonation
/-- Repeatedly remove a vertex of degree at most k. The resulting
elimination order supplies a donor for every edge with capacity k. -/
theorem order_of_degenerate {V : Type} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (k : Nat)
    (low : ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u => H.Adj v u)).card ≤ k) :
    ∃ order : V → Nat, Function.Injective order ∧
      ∀ v, ((Finset.univ.filter (fun u => H.Adj v u)).filter
        (fun u => order v < order u)).card ≤ k := by
  classical
  have build (S : Finset V) :
      ∃ order : V → Nat,
        (∀ v ∈ S, ∀ w ∈ S, order v = order w → v = w) ∧
        ∀ v ∈ S, (S.filter (fun w => H.Adj v w ∧ order v < order w)).card ≤ k := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases empty : S.Nonempty
      · obtain ⟨v,vm,vl⟩ := low S empty
        obtain ⟨order,unique,bound⟩ := ih (S.erase v) (Finset.erase_ssubset vm)
        let next w := if w = v then 0 else order w + 1
        refine ⟨next,?_,?_⟩
        · intro a am b bm eq
          by_cases av : a = v <;> by_cases bv : b = v
          · exact av.trans bv.symm
          · simp [next,av,bv] at eq
          · simp [next,av,bv] at eq
          · apply unique a (Finset.mem_erase.mpr ⟨av,am⟩) b (Finset.mem_erase.mpr ⟨bv,bm⟩)
            simpa [next,av,bv] using eq
        · intro a am
          by_cases av : a = v
          · subst a
            apply le_trans (Finset.card_le_card ?_) vl
            intro b hm
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,(Finset.mem_filter.mp hm).2.1⟩
          · apply le_trans (Finset.card_le_card ?_) (bound a (Finset.mem_erase.mpr ⟨av,am⟩))
            intro b bm
            obtain ⟨m,ab,lt⟩ := Finset.mem_filter.mp bm
            have bv : b ≠ v := by
              rintro rfl
              simp [next,av] at lt
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_erase.mpr ⟨bv,m⟩,ab,by simpa [next,av,bv] using lt⟩
      · exact ⟨fun _ => 0,fun _ mem => (empty ⟨_,mem⟩).elim,fun _ mem => (empty ⟨_,mem⟩).elim⟩
  obtain ⟨order,unique,bound⟩ := build Finset.univ
  refine ⟨order,fun a b eq => unique a (Finset.mem_univ _) b (Finset.mem_univ _) eq,?_⟩
  intro v
  simpa only [Finset.filter_filter,and_comm] using bound v (Finset.mem_univ _)

#print axioms order_of_degenerate
#print axioms PacketDonation.resolve_on_edge
end K5Audit.Local
