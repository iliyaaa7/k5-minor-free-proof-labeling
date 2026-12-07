import DecompositionBridge

namespace K5Audit.Local
open SimpleGraph

/-- Replacing edges of a walk adds only vertices in the allowed set.
The original vertices may include boundary endpoints. -/
theorem replace_walk_edges {V : Type} {H G : SimpleGraph V} {x y : V}
    (p : H.Walk x y) (allowed boundary : Set V)
    (original : ∀ v ∈ p.support, v ∈ allowed ∨ v ∈ boundary)
    (replace : ∀ u v, s(u,v) ∈ p.edges →
      ∃ q : G.Walk u v, ∀ z ∈ q.support, z ∈ allowed ∨ z = u ∨ z = v) :
    ∃ q : G.Walk x y, ∀ z ∈ q.support, z ∈ allowed ∨ z ∈ boundary := by
  induction p with
  | nil => exact ⟨.nil,by simpa using original⟩
  | @cons x u y edge tail ih =>
    obtain ⟨first,one⟩ := replace x u (by simp)
    obtain ⟨rest,two⟩ := ih
      (fun v h => original v (List.mem_cons_of_mem _ h))
      (fun v w h => replace v w (List.mem_cons_of_mem _ h))
    refine ⟨first.append rest,?_⟩
    intro v h
    rcases (Walk.mem_support_append_iff first rest).mp h with hf | hr
    · rcases one v hf with good | rfl | rfl
      · exact Or.inl good
      · exact original _ (by simp)
      · exact original _ (List.mem_cons_of_mem _ tail.start_mem_support)
    · exact two v hr

/-- Data supplied by the normalized decomposition and the routing graphs
with triangular virtual edges removed. The two chosen walks at a Wagner
node have disjoint edge lists. An unused right walk at a planar node can
be a duplicate of its left walk. -/
structure RouteLayout {n : Nat} {T : Type} (G : SimpleGraph (Fin n)) where
  parent : T → T
  depth : T → Nat
  kind : T → Kind
  home : Fin n → T
  root : Fin n → T
  adhesion : T → Finset (Fin n)
  linked : T → Bool
  first : T → Fin n
  second : T → Fin n
  proxy : T → SimpleGraph (Fin n)
  depth_step : ∀ t, depth t ≠ 0 → depth (parent t) + 1 = depth t
  depth_bound : ∀ t, depth t < n
  no_planar_link : ∀ t, depth t ≠ 0 → linked t = true →
    kind (parent t) = .planar → kind t ≠ .planar
  sources : ∀ t ⦃u v⦄, (proxy t).Adj u v → G.Adj u v ∨
    ∃ c, parent c = t ∧ depth c ≠ 0 ∧ linked c = true ∧
      ((u = first c ∧ v = second c) ∨ (u = second c ∧ v = first c))
  boundary_contact : ∀ t a, a ∈ adhesion t → ∃ v, home v = t ∧ (proxy t).Adj v a
  leaders : ∀ t, ∃ v, home v = t
  root_depth : ∀ v, depth (root v) = 0
  root_agree : ∀ ⦃v u⦄, G.Adj v u → root v = root u
  home_root : ∀ t v, home v = t → depth t = 0 → root v = t
  root_walk : ∀ t x y, root x = t → root y = t →
    ∃ p : G.Walk x y, ∀ w ∈ p.support, root w = t
  adhesion_empty : ∀ t, adhesion t = ∅ ↔ depth t = 0
  adhesion_size : ∀ t, (adhesion t).card ≤ 3
  adhesion_earlier : ∀ t v, v ∈ adhesion t → depth (home v) < depth t
  parent_bag : ∀ t v, v ∈ adhesion t → home v = parent t ∨ v ∈ adhesion (parent t)
  coverage : ∀ ⦃v u⦄, G.Adj v u →
    home v = home u ∨ u ∈ adhesion (home v) ∨ v ∈ adhesion (home u)

/-- Walks chosen on the proxy graphs of a routing layout. -/
structure RouteSystem {n : Nat} {T : Type} (G : SimpleGraph (Fin n))
    extends RouteLayout (T := T) G where
  left : ∀ t, (proxy t).Walk (first t) (second t)
  right : ∀ t, (proxy t).Walk (first t) (second t)
  split_paths : ∀ t, kind t = .wagner → ∀ e, e ∈ (left t).edges → e ∉ (right t).edges
  left_inside : ∀ t v, v ∈ (left t).support → home v = t ∨ v = first t ∨ v = second t
  right_inside : ∀ t v, v ∈ (right t).support → home v = t ∨ v = first t ∨ v = second t
  margin_walk : ∀ t u v, home u = t → home v = t →
    ∃ p : (proxy t).Walk u v, ∀ w ∈ p.support, home w = t

namespace RouteSystem
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : RouteSystem (T := T) G)

noncomputable def schedule : RequestTree T := by
  classical
  exact {
    parent := D.parent
    depth := D.depth
    kind := D.kind
    link := D.linked
    initial := fun _ => true
    left := fun c => if D.kind (D.parent c) = .planar then true else
      decide (s(D.first c,D.second c) ∈ (D.left (D.parent c)).edges)
    right := fun c => decide (s(D.first c,D.second c) ∈ (D.right (D.parent c)).edges)
    depths := D.depth_step
    noPlanarLink := D.no_planar_link
    split := fun c mode h => by
      have notP : D.kind (D.parent c) ≠ .planar := by simp [mode]
      have used : s(D.first c,D.second c) ∈ (D.left (D.parent c)).edges := by
        simpa [notP] using h
      simpa using D.split_paths _ mode _ used }

def region (s : T) : Set (Fin n) :=
  {v | s = D.root v ∨ s = D.home v ∨ s ∈ D.schedule.requests (D.home v)}

private theorem seeds {t c : T} (par : D.parent c = t) (deep : D.depth c ≠ 0)
    (link : D.linked c = true) (nonroot : D.depth t ≠ 0) :
    t ∈ D.schedule.requests c := by
  rw [RequestTree.requests,dif_neg (show D.schedule.depth c ≠ 0 from deep)]
  change t ∈ (if D.linked c then D.schedule.seed c ++ _ else [])
  simp [link,RequestTree.seed,schedule,par,nonroot]

/-- Each carrier uses the left route at planar nodes, and the first half
of the incoming list uses the left route at Wagner nodes. -/
private noncomputable def useLeft (s t : T) : Prop :=
  D.kind t = .planar ∨ s ∈ (D.schedule.requests t).take (((D.schedule.requests t).length+1)/2)

private noncomputable def selected (s t : T) : (D.proxy t).Walk (D.first t) (D.second t) := by
  classical
  exact if D.useLeft s t then D.left t else D.right t

private theorem selected_inside (s t : T) (v : Fin n) (h : v ∈ (D.selected s t).support) :
    D.home v = t ∨ v = D.first t ∨ v = D.second t := by
  classical
  by_cases use : D.useLeft s t
  · exact D.left_inside t v (by simpa [selected,use] using h)
  · exact D.right_inside t v (by simpa [selected,use] using h)

private theorem forwards {s t c : T} (par : D.parent c = t) (deep : D.depth c ≠ 0)
    (link : D.linked c = true) (active : s ∈ D.schedule.requests t)
    (used : s(D.first c,D.second c) ∈ (D.selected s t).edges) :
    s ∈ D.schedule.requests c := by
  classical
  rw [RequestTree.requests,dif_neg (show D.schedule.depth c ≠ 0 from deep)]
  change s ∈ (if D.linked c then D.schedule.seed c ++ D.schedule.forwarded c
    (D.schedule.requests (D.parent c)) else [])
  rw [if_pos (by simpa using link)]
  apply List.mem_append_right
  rw [par]
  cases mode : D.kind t with
  | planar => simpa [RequestTree.forwarded,schedule,par,mode] using active
  | wagner =>
    have mode' : D.schedule.kind (D.schedule.parent c) = .wagner := by
      change D.kind (D.parent c) = .wagner
      rw [par,mode]
    rw [RequestTree.forwarded,mode']
    by_cases front : s ∈ (D.schedule.requests t).take (((D.schedule.requests t).length+1)/2)
    · have use : D.useLeft s t := Or.inr front
      have left : s(D.first c,D.second c) ∈ (D.left t).edges := by
        simpa [selected,use] using used
      have left' : D.schedule.left c = true := by
        change (if D.kind (D.parent c) = .planar then true else
          decide (s(D.first c,D.second c) ∈ (D.left (D.parent c)).edges)) = true
        subst t
        simp [mode,left]
      apply List.mem_append_left
      simpa only [left',if_true] using front
    · have use : ¬ D.useLeft s t := by simp [useLeft,mode,front]
      have right : s(D.first c,D.second c) ∈ (D.right t).edges := by
        simpa [selected,use] using used
      have back : s ∈ (D.schedule.requests t).drop (((D.schedule.requests t).length+1)/2) := by
        have all : s ∈ (D.schedule.requests t).take (((D.schedule.requests t).length+1)/2) ++
            (D.schedule.requests t).drop (((D.schedule.requests t).length+1)/2) := by simpa using active
        exact (List.mem_append.mp all).resolve_left front
      have right' : D.schedule.right c = true := by
        change decide (s(D.first c,D.second c) ∈ (D.right (D.parent c)).edges) = true
        subst t
        simp [right]
      apply List.mem_append_right
      simpa only [right',if_true] using back

private theorem reorient {c : T} {u v : Fin n}
    (pair : (u = D.first c ∧ v = D.second c) ∨ (u = D.second c ∧ v = D.first c))
    {A : Set (Fin n)} (p : G.Walk (D.first c) (D.second c))
    (valid : ∀ z ∈ p.support, z ∈ A ∨ z = D.first c ∨ z = D.second c) :
    ∃ q : G.Walk u v, ∀ z ∈ q.support, z ∈ A ∨ z = u ∨ z = v := by
  rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨p,valid⟩
  · exact ⟨p.reverse,fun z h => by
      rw [Walk.support_reverse,List.mem_reverse] at h
      exact (valid z h).imp_right Or.symm⟩

/-- Every active request has an expansion whose internal vertices are
in the requesting carrier's region. -/
theorem expand_request (s t : T) (active : s ∈ D.schedule.requests t) :
    ∃ p : G.Walk (D.first t) (D.second t),
      ∀ v ∈ p.support, v ∈ D.region s ∨ v = D.first t ∨ v = D.second t := by
  classical
  apply replace_walk_edges (D.selected s t) (D.region s) {v | v = D.first t ∨ v = D.second t}
  · intro v h
    rcases D.selected_inside s t v h with home | endpoint
    · exact Or.inl (Or.inr (Or.inr (home.symm ▸ active)))
    · exact Or.inr endpoint
  · intro u v edge
    rcases D.sources t ((D.selected s t).adj_of_mem_edges edge) with real |
      ⟨c,par,deep,link,pair⟩
    · exact ⟨.cons real .nil,by simp⟩
    · have labeled : s(D.first c,D.second c) ∈ (D.selected s t).edges := by
        rcases pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact edge
        · exact Sym2.eq_swap ▸ edge
      have request := D.forwards par deep link active labeled
      obtain ⟨p,hp⟩ := expand_request s c request
      exact D.reorient pair p hp
termination_by n - D.depth t
decreasing_by
  have step := D.depth_step c deep
  have bound := D.depth_bound c
  rw [par] at step
  omega

private theorem expand_seed (t : T) (nonroot : D.depth t ≠ 0) {u v : Fin n}
    (edge : (D.proxy t).Adj u v) :
    ∃ q : G.Walk u v, ∀ z ∈ q.support, z ∈ D.region t ∨ z = u ∨ z = v := by
  rcases D.sources t edge with real | ⟨c,par,deep,link,pair⟩
  · exact ⟨.cons real .nil,by simp⟩
  · obtain ⟨p,hp⟩ := D.expand_request t c (D.seeds par deep link nonroot)
    exact D.reorient pair p hp

private theorem margin_real (t : T) {x y : Fin n} (hx : D.home x = t ∨ D.root x = t)
    (hy : D.home y = t ∨ D.root y = t) :
    ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ D.region t := by
  by_cases zero : D.depth t = 0
  · have root_of {v : Fin n} (h : D.home v = t ∨ D.root v = t) : D.root v = t :=
      h.elim (fun eq => D.home_root t v eq zero) id
    obtain ⟨p,hp⟩ := D.root_walk t x y (root_of hx) (root_of hy)
    exact ⟨p,fun v h => Or.inl (hp v h).symm⟩
  · have home_of {v : Fin n} (h : D.home v = t ∨ D.root v = t) : D.home v = t :=
      h.resolve_right (fun eq => zero (eq ▸ D.root_depth v))
    obtain ⟨p,hp⟩ := D.margin_walk t x y (home_of hx) (home_of hy)
    obtain ⟨q,hq⟩ := replace_walk_edges p (D.region t) ∅
      (fun v hv => Or.inl (Or.inr (Or.inl (hp v hv).symm)))
      (fun u v he => D.expand_seed t zero (p.adj_of_mem_edges he))
    exact ⟨q,fun v hv => (hq v hv).resolve_right (by simp)⟩

private theorem boundary_real (t : T) {x a : Fin n} (hx : D.home x = t) (ha : a ∈ D.adhesion t) :
    ∃ p : G.Walk x a, ∀ v ∈ p.support, v ≠ a → v ∈ D.region t := by
  have earlier := D.adhesion_earlier t a ha
  have nonroot : D.depth t ≠ 0 := by omega
  obtain ⟨v,home,edge⟩ := D.boundary_contact t a ha
  obtain ⟨p,hp⟩ := D.margin_real t (Or.inl hx) (Or.inl home)
  obtain ⟨q,hq⟩ := D.expand_seed t nonroot edge
  refine ⟨p.append q,?_⟩
  intro w hw ne
  rcases (Walk.mem_support_append_iff p q).mp hw with inP | inQ
  · exact hp w inP
  · rcases hq w inQ with good | rfl | rfl
    · exact good
    · exact Or.inr (Or.inl home.symm)
    · exact (ne rfl).elim

/-- Normalize the path interface to the data consumed by the
existing serialization and certificate proofs. -/
noncomputable def toExpanded : ExpandedDecomposition (T := T) G where
  schedule := D.schedule
  home := D.home
  root := D.root
  adhesion := D.adhesion
  regions := D.region
  leaders := D.leaders
  rootDepth := D.root_depth
  rootAgree := @D.root_agree
  regionUse := fun _ _ h => h
  rootUnique := by
    intro t v h zero
    rcases h with root | home | req
    · exact root
    · exact (D.home_root t v home.symm zero).symm
    · have notRoot : D.depth t ≠ 0 := D.schedule.request_nonroot req
      exact (notRoot zero).elim
  adhesionEmpty := D.adhesion_empty
  adhesionSize := D.adhesion_size
  adhesionOutside := by
    intro t v mem h
    have earlier := D.adhesion_earlier t v mem
    rcases h with rfl | rfl | req
    · have := D.root_depth v
      omega
    · omega
    · have h := (D.schedule.requests_valid (D.home v)).2 t req
      change D.depth t < D.depth (D.home v) at h
      omega
  adhesionNotHome := by
    intro t v h eq
    have earlier := D.adhesion_earlier t v h
    rw [eq] at earlier
    omega
  parentBag := D.parent_bag
  coverage := @D.coverage
  anchorIn := fun _ _ h => Or.inr (Or.inl h.symm)
  marginPaths := fun t _ _ => D.margin_real t
  boundaryPaths := fun t _ _ => D.boundary_real t

#print axioms expand_request
#print axioms toExpanded
end RouteSystem
end K5Audit.Local
