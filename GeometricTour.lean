import ContourCertificates
import ContourNumbering

namespace K5Audit.Local
open Target SimpleGraph

abbrev Positions := Nat × Nat
abbrev EdgePositions := Positions × Option Positions

def EdgePositions.list (e : EdgePositions) : List Positions := e.1 :: e.2.toList

/-- The unlabelled unfolded drawing. An original edge supplies one or two
edges between visits. It is stored in the order of the first visits to
its original endpoints. No consistency of bit strings is assumed. -/
structure DrawnTour {V : Type} (G : SimpleGraph V) where
  tree : TourTree V
  tree_edge : ∀ v u, u ∈ tree.children v → G.Adj v u
  placements : V → V → EdgePositions
  owns : ∀ ⦃v u⦄, G.Adj v u → tree.first v < tree.first u →
    ∀ e ∈ (placements v u).list, e.1 ∈ tree.slots v ∧ e.2 ∈ tree.slots u
  spine : ∀ i, 0 < i → i < tree.size →
    ∃ v u, G.Adj v u ∧ tree.first v < tree.first u ∧
      ((i,i+1) ∈ (placements v u).list ∨ (i+1,i) ∈ (placements v u).list)
  noCross : ∀ i j k l, ¬ Crossing
    (fun p q => ∃ v u, G.Adj v u ∧ tree.first v < tree.first u ∧
      ((p,q) ∈ (placements v u).list ∨ (q,p) ∈ (placements v u).list)) i j k l

namespace DrawnTour
variable {V : Type} {G : SimpleGraph V} (D : DrawnTour G)

def lifted (p q : Nat) : Prop :=
  ∃ v u, G.Adj v u ∧ D.tree.first v < D.tree.first u ∧
    ((p,q) ∈ (D.placements v u).list ∨ (q,p) ∈ (D.placements v u).list)

theorem lifted_symm {p q : Nat} (e : D.lifted p q) : D.lifted q p := by
  obtain ⟨v,u,adj,lt,mem⟩ := e
  exact ⟨v,u,adj,lt,mem.symm⟩

theorem lifted_domain {p q : Nat} (e : D.lifted p q) : 0 < p ∧ p ≤ D.tree.size := by
  obtain ⟨v,u,adj,lt,mem | mem⟩ := e
  · exact D.tree.position_range (D.owns adj lt _ mem).1
  · exact D.tree.position_range (D.owns adj lt _ mem).2

private def orderPositions (v u : V) : List Positions :=
  if D.tree.first v < D.tree.first u then (D.placements v u).list
  else (D.placements u v).list.map Prod.swap

theorem owns_ordered {v u : V} (e : G.Adj v u) (p : Positions)
    (mem : p ∈ D.orderPositions v u) : p.1 ∈ D.tree.slots v ∧ p.2 ∈ D.tree.slots u := by
  by_cases lt : D.tree.first v < D.tree.first u
  · exact D.owns e lt p (by simpa [orderPositions,lt] using mem)
  · have gt : D.tree.first u < D.tree.first v := by
      have ne : D.tree.first v ≠ D.tree.first u := fun h => G.ne_of_adj e (D.tree.first_injective h)
      omega
    have member : p ∈ (D.placements u v).list.map Prod.swap := by simpa [orderPositions,lt] using mem
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp member
    exact (D.owns (G.symm e) gt p pm).symm

theorem view_matches (v : V) {p : Nat} (own : p ∈ D.tree.slots v) (q : Nat) :
    D.lifted p q ↔ ∃ u, G.Adj v u ∧ (p,q) ∈ D.orderPositions v u := by
  constructor
  · rintro ⟨a,b,adj,lt,pm | pm⟩
    · have eq := D.tree.unique_owner own (D.owns adj lt _ pm).1
      subst a
      exact ⟨b,adj,by simpa [orderPositions,lt] using pm⟩
    · have eq := D.tree.unique_owner own (D.owns adj lt _ pm).2
      subst b
      have notLt : ¬ D.tree.first v < D.tree.first a := by omega
      exact ⟨a,G.symm adj,by
        simp only [orderPositions,if_neg notLt]
        exact List.mem_map.mpr ⟨(q,p),pm,rfl⟩⟩
  · rintro ⟨u,adj,em⟩
    by_cases lt : D.tree.first v < D.tree.first u
    · exact ⟨v,u,adj,lt,Or.inl (by simpa [orderPositions,lt] using em)⟩
    · have gt : D.tree.first u < D.tree.first v := by
        have ne : D.tree.first v ≠ D.tree.first u := fun h => G.ne_of_adj adj (D.tree.first_injective h)
        omega
      have mem : (p,q) ∈ (D.placements u v).list.map Prod.swap := by
        simpa [orderPositions,lt] using em
      obtain ⟨r,rm,eq⟩ := List.mem_map.mp mem
      have match' : r = (q,p) := by simpa [Prod.swap_swap] using congrArg Prod.swap eq
      exact ⟨u,v,G.symm adj,gt,Or.inr (match' ▸ rm)⟩

private theorem first_order {v u : V} (ne : v ≠ u) :
    D.tree.vertexRank v < D.tree.vertexRank u ↔ D.tree.first v < D.tree.first u := by
  -- Distinct vertices first encountered in a common branch are ordered
  -- before later branches. Depth can only shrink by as much as the
  -- number of contour steps between the two positions.
  have step (i : Nat) (lo : 0 < i) (hi : i < D.tree.size)
      {x y : V} (hx : i ∈ D.tree.slots x) (hy : i+1 ∈ D.tree.slots y) :
      D.tree.depth x ≤ D.tree.depth y + 1 := by
    have first : D.tree.first D.tree.root ≤ i := by rw [D.tree.root_first]; omega
    have last : i < D.tree.last D.tree.root := by rwa [D.tree.root_last]
    rcases D.tree.consecutive_owners first last hx hy with h | h
    · have := D.tree.depth_child h
      omega
    · have := D.tree.depth_child h
      omega
  have spread {i j : Nat} {x y : V} (ij : i ≤ j) (hx : i ∈ D.tree.slots x)
      (hy : j ∈ D.tree.slots y) : D.tree.depth x ≤ D.tree.depth y + (j-i) := by
    have walk : ∀ k, ∀ i x, i ≤ j → j-i ≤ k → i ∈ D.tree.slots x →
        D.tree.depth x ≤ D.tree.depth y+(j-i) := by
      intro k
      induction k with
      | zero =>
        intro i x le bound hm
        have eq : i = j := by omega
        subst i
        have e := D.tree.unique_owner hm hy
        simp [e]
      | succ k ih =>
        intro i x le bound hm
        by_cases eq : i = j
        · subst i
          have e := D.tree.unique_owner hm hy
          simp [e]
        · have il := (D.tree.position_range hm).1
          have jr := (D.tree.position_range hy).2
          obtain ⟨z,zm⟩ := D.tree.has_owner (show 1 ≤ i+1 by omega) (by omega)
          have first := step i (by omega) (by omega) hm zm
          have rest := ih (i+1) z (by omega) (by omega) zm
          omega
    exact walk _ i x ij le_rfl hx
  have mono {a b : V} (h : D.tree.first a ≤ D.tree.first b) :
      D.tree.vertexRank a ≤ D.tree.vertexRank b := by
    have ht := spread h (D.tree.facts a).start_mem (D.tree.facts b).start_mem
    unfold TourTree.vertexRank
    omega
  constructor
  · intro h
    by_contra! bad
    have opp := mono bad
    omega
  · intro h
    have le := mono (Nat.le_of_lt h)
    have strict : D.tree.vertexRank v ≠ D.tree.vertexRank u := fun e => ne (D.tree.rank_injective e)
    omega

private def decorate (lab : Nat → PathLabel) (p : Positions) : VisitEdge :=
  ((p.1,lab p.1),(p.2,lab p.2))

private def decorated (lab : Nat → PathLabel) (v u : V) : EdgeCopies :=
  let p := D.placements v u
  (decorate lab p.1,p.2.map (decorate lab))

private theorem ordered_labels (lab : Nat → PathLabel) {v u : V} (e : G.Adj v u) :
    endpointCopies D.tree.vertexRank (D.decorated lab) v u =
      (D.orderPositions v u).map (decorate lab) := by
  have order := D.first_order (G.ne_of_adj e)
  have listed (a b : V) : (D.decorated lab a b).list = (D.placements a b).list.map (decorate lab) := by
    cases h : (D.placements a b).2 <;> simp [decorated,EdgeCopies.list,EdgePositions.list,h]
  unfold endpointCopies orderPositions
  by_cases lt : D.tree.first v < D.tree.first u
  · simp [lt,order.mpr lt,listed]
  · simp [lt,show ¬ D.tree.vertexRank v < D.tree.vertexRank u from fun h => lt (order.mp h),
      listed,List.map_map,Function.comp_def,decorate,Prod.swap]

theorem certifies [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (degree : ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, (S.filter (fun u => G.Adj v u)).card ≤ 5) :
    ∃ payload : V → Bits, ∀ v,
      (payload v).length ≤ 590 * (Nat.log2 (D.tree.graphSize+1) + 1) ∧
      ∀ xs : List V, xs.Nodup → (∀ u, u ∈ xs ↔ G.Adj v u) →
        rankedTourVerifier D.tree.graphSize (D.tree.vertexRank v) (payload v)
          (xs.map (fun u => (D.tree.vertexRank u,payload u))) = true := by
  classical
  let N (v : V) := Finset.univ.filter (fun u => G.Adj v u)
  have memN (v u : V) : u ∈ N v ↔ G.Adj v u := by simp [N]
  obtain ⟨order,oinj,cap⟩ := order_of_degenerate G 5 degree
  obtain ⟨I,lab,checks,interval,labels,extrema,bounds⟩ :=
    boundedPathLabels_of_nonCrossing (adj := D.lifted) (n := D.tree.size)
      @D.lifted_symm @D.lifted_domain D.spine D.noCross
  let rank := D.tree.vertexRank
  let copies := D.decorated lab
  let marks := D.tree.mark
  let iso v := lab (D.tree.first v)
  let size := D.tree.graphSize
  have contour : D.tree.size = 2*size-1 := D.tree.graphSize_contour
  have labelFit {p : Nat} (member : ∃ v, p ∈ D.tree.slots v) : (lab p).Fits (2*size+1) := by
    obtain ⟨v,mem⟩ := member
    have ran := D.tree.position_range mem
    obtain ⟨a,b,c,d⟩ := bounds p ran.1 ran.2
    apply pathLabel_fits <;> omega
  have edgeBound {v u : V} (edge : G.Adj v u) (lt : D.tree.first v < D.tree.first u)
      {q : VisitEdge} (mem : q ∈ (copies v u).list) : VisitEdgeFits (2*size+1) q := by
    have entries : (copies v u).list = (D.placements v u).list.map (decorate lab) := by
      cases h : (D.placements v u).2 <;> simp [copies,decorated,EdgeCopies.list,EdgePositions.list,h]
    rw [entries] at mem
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hv,hu⟩ := D.owns edge lt p pm
    have bv := (D.tree.position_range hv).2
    have bu := (D.tree.position_range hu).2
    exact ⟨by change p.1 ≤ 2*size+1; omega,labelFit ⟨v,hv⟩,
      by change p.2 ≤ 2*size+1; omega,labelFit ⟨u,hu⟩⟩
  have certBound (v : V) (x : Nat)
      (h : x ∈ tourFields (PacketDonation.label N rank order copies marks iso v)) :
      x ≤ 2*size+1 := by
    apply tourFields_fit (c := PacketDonation.label N rank order copies marks iso v) (by omega) _ _ _ _ x h
    · obtain ⟨a,b,c⟩ := D.tree.mark_fits v
      have high : D.tree.size ≤ 2*size+1 := by omega
      have sizeHigh : D.tree.graphSize ≤ 2*size+1 := by change size ≤ 2*size+1; omega
      exact ⟨a.trans high,b.trans high,c.trans sizeHigh⟩
    · exact labelFit ⟨v,(D.tree.facts v).start_mem⟩
    · have cap' := PacketDonation.cap N rank order copies marks iso v (cap v)
      -- Fewer than five packets are needed on small components.
      have vertices : (PacketDonation.assigned N order v).card ≤ Fintype.card V := Finset.card_le_univ _
      rw [← D.tree.graphSize_eq_card] at vertices
      unfold PacketDonation.label
      simp only [List.length_map,Finset.length_toList]
      change (PacketDonation.assigned N order v).card ≤ 2*size+1
      omega
    · intro p pm
      change p ∈ ((PacketDonation.assigned N order v).toList.map (PacketDonation.packet rank copies v)) at pm
      obtain ⟨u,um,rfl⟩ := List.mem_map.mp pm
      have adj := (memN v u).mp (Finset.mem_filter.mp (Finset.mem_toList.mp um)).1
      have r := D.tree.numbering_bounds u
      have positive : 0 < D.tree.vertexCount u := by simp [TourTree.vertexCount]
      refine ⟨by change D.tree.vertexRank u ≤ 2*size+1; omega,?_⟩
      intro e em
      by_cases good : rank v < rank u
      · have lt := (D.first_order (G.ne_of_adj adj)).mp good
        exact edgeBound adj lt (by simpa [PacketDonation.packet,good,TourPacket.edges,EdgeCopies.list] using em)
      · have gt : rank u < rank v := by
          have ne : rank v ≠ rank u := fun h => G.ne_of_adj adj (D.tree.rank_injective h)
          omega
        have lt := (D.first_order (G.ne_of_adj (G.symm adj))).mp gt
        exact edgeBound (G.symm adj) lt (by
          simpa [PacketDonation.packet,good,TourPacket.edges,EdgeCopies.list] using em)
  have parentEdge {v : V} (nr : v ≠ D.tree.root) : G.Adj v (D.tree.parent v) :=
    G.symm (D.tree_edge _ _ ((D.tree.children_exact _ _).mpr ⟨nr,rfl⟩))
  have result := rankedTourVerifier_certificates_of_contour N rank order size
    D.tree.rank_injective oinj
    (fun v u mem => ⟨G.ne_of_adj ((memN v u).mp mem),(memN u v).mpr (G.symm ((memN v u).mp mem))⟩)
    cap marks D.tree.slots copies iso
    (fun v xs nd seen => D.tree.recover_honest v xs
      (fun u h => (seen u).mpr ((memN v u).mpr (D.tree_edge v u h)))
      (fun h => (seen _).mpr ((memN _ _).mpr (parentEdge h))) nd)
    certBound (fun v i h => by rw [← contour]; exact D.tree.position_range h)
    D.lifted I (by rw [← contour]; exact checks) (by rw [← contour]; exact interval) lab labels extrema
    (fun v u h e em => by
      have adj := (memN v u).mp h
      rw [D.ordered_labels lab adj] at em
      obtain ⟨p,pm,rfl⟩ := List.mem_map.mp em
      exact ⟨(D.owns_ordered adj p pm).1,rfl,rfl⟩)
    (fun v i own j => by
      rw [D.view_matches v own j]
      constructor
      · rintro ⟨u,adj,mem⟩
        exact ⟨u,(memN v u).mpr adj,decorate lab (i,j),by
          rw [D.ordered_labels lab adj]
          exact List.mem_map.mpr ⟨_,mem,rfl⟩,rfl,rfl⟩
      · rintro ⟨u,h,e,mem,ei,ej⟩
        have adj := (memN v u).mp h
        rw [D.ordered_labels lab adj] at mem
        obtain ⟨p,pm,rfl⟩ := List.mem_map.mp mem
        have eq : p = (i,j) := Prod.ext ei ej
        exact ⟨u,adj,eq ▸ pm⟩)
    (fun v (i : Nat) (im : i ∈ D.tree.slots v) (no : ∀ j, ¬ D.lifted i j) => by
      have ran := D.tree.position_range im
      have iEq : i = 1 := by
        by_cases same : i = 1
        · exact same
        · have edge : D.lifted (i-1) (i-1+1) := D.spine (i-1) (by omega) (by omega)
          have eg : i-1+1 = i := by omega
          rw [eg] at edge
          exact (no (i-1) (D.lifted_symm edge)).elim
      have first := ((D.tree.facts v).slot_range i im).1
      have lo := (D.tree.position_range (D.tree.facts v).start_mem).1
      change lab (D.tree.first v) = lab i
      congr 1
      omega)
  obtain ⟨payload,h⟩ := result
  exact ⟨payload,fun v => ⟨(h v).1,fun xs nd seen => (h v).2 xs nd (fun u => (seen u).trans (memN v u).symm)⟩⟩

#print axioms certifies
end DrawnTour
end K5Audit.Local
