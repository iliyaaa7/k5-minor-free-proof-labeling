import RootedTreeCore

namespace K5Audit.Local
open SimpleGraph

def BagClique {n : Nat} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → H.Adj u v

/-- A binary clique-sum certificate on a fixed ambient graph. The predicate
on leaves can encode planar pieces and embedded Wagner graphs separately. -/
inductive CliqueSumCertificate {n : Nat} (H : SimpleGraph (Fin n))
    (piece : Finset (Fin n) → Prop) : Finset (Fin n) → Prop
  | leaf {S} : piece S → CliqueSumCertificate H piece S
  | join {A B} : (A ∩ B).card ≤ 3 → BagClique H (A ∩ B) →
      (∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ H.Adj u v) →
      CliqueSumCertificate H piece A → CliqueSumCertificate H piece B →
      CliqueSumCertificate H piece (A ∪ B)

structure RootedPieceTree {n : Nat} {T : Type} (H : SimpleGraph (Fin n))
    (piece : Finset (Fin n) → Prop) (S interface : Finset (Fin n)) where
  parent : T → T
  depth : T → Nat
  root : T
  bag : T → Finset (Fin n)
  root_zero : ∀ t, depth t = 0 ↔ t = root
  depthStep : ∀ t, depth t ≠ 0 → depth (parent t)+1 = depth t
  inside : ∀ t, bag t ⊆ S
  pieces : ∀ t, piece (bag t)
  at_root : interface ⊆ bag root
  covers_cliques : ∀ C, C ⊆ S → BagClique H C → ∃ t, C ⊆ bag t
  running : ∀ v t u, v ∈ bag t → v ∈ bag u →
    ∃ a, DownIn parent depth (fun z => v ∈ bag z) a t ∧
      DownIn parent depth (fun z => v ∈ bag z) a u
  width : ∀ t, depth t ≠ 0 → (bag t ∩ bag (parent t)).card ≤ 3
  seam_clique : ∀ t, depth t ≠ 0 → BagClique H (bag t ∩ bag (parent t))

theorem clique_contained_on_side {n : Nat} {H : SimpleGraph (Fin n)}
    {A B C : Finset (Fin n)} (inside : C ⊆ A ∪ B) (clique : BagClique H C)
    (separated : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ H.Adj u v) :
    C ⊆ A ∨ C ⊆ B := by
  classical
  by_cases inA : C ⊆ A
  · exact Or.inl inA
  · have outside : ∃ v ∈ C, v ∉ A := by simpa [Finset.subset_iff] using inA
    obtain ⟨v,cv,va⟩ := outside
    have vb := (Finset.mem_union.mp (inside cv)).resolve_left va
    refine Or.inr (fun u cu => ?_)
    by_contra ub
    have ua := (Finset.mem_union.mp (inside cu)).resolve_right ub
    have uv : u ≠ v := fun eq => va (eq ▸ ua)
    exact separated u ua ub v vb va (clique cu cv uv)

namespace RootedPieceTree
variable {n : Nat} {L R : Type} {H : SimpleGraph (Fin n)}
    {piece : Finset (Fin n) → Prop} {A B C : Finset (Fin n)}
    (left : RootedPieceTree (T := L) H piece A C)
    (right : RootedPieceTree (T := R) H piece B (A ∩ B)) (attach : L)

private noncomputable def unionParent : L ⊕ R → L ⊕ R := by
  classical
  exact Sum.elim (fun t => .inl (left.parent t))
    (fun u => if u = right.root then .inl attach else .inr (right.parent u))

private def unionDepth : L ⊕ R → Nat :=
  Sum.elim left.depth (fun u => right.depth u + (left.depth attach + 1))

private theorem leftPath {v : Fin n} {a b : L}
    (path : DownIn left.parent left.depth (fun t => v ∈ left.bag t) a b) :
    DownIn (unionParent left right attach) (unionDepth left right attach)
      (fun t => v ∈ t.elim left.bag right.bag) (.inl a) (.inl b) := by
  induction path with
  | refl h => exact .refl h
  | down _ dep h ih => exact .down ih dep h

private theorem rightPath {v : Fin n} {a b : R}
    (path : DownIn right.parent right.depth (fun t => v ∈ right.bag t) a b) :
    DownIn (unionParent left right attach) (unionDepth left right attach)
      (fun t => v ∈ t.elim left.bag right.bag) (.inr a) (.inr b) := by
  classical
  induction path with
  | refl h => exact .refl h
  | @down c prev dep here ih =>
    have ne : c ≠ right.root := fun h => dep ((right.root_zero _).mpr h)
    have parent : unionParent left right attach (.inr c) = .inr (right.parent c) := by
      simp [unionParent,ne]
    refine .down (parent.symm ▸ ih) ?_ here
    change right.depth c + (left.depth attach + 1) ≠ 0
    omega

private theorem right_from_root {v : Fin n} {b : R}
    (hv : v ∈ right.bag right.root) (hb : v ∈ right.bag b) :
    DownIn right.parent right.depth (fun t => v ∈ right.bag t) right.root b := by
  obtain ⟨a,ha,ht⟩ := right.running v right.root b hv hb
  have depth := ha.levels right.depthStep
  have zero := (right.root_zero right.root).mpr rfl
  have eq := depth.2 (by omega)
  exact eq ▸ ht

private theorem enterRight {v : Fin n} {a : L} {b : R}
    (path : DownIn left.parent left.depth (fun t => v ∈ left.bag t) a attach)
    (after : DownIn right.parent right.depth (fun t => v ∈ right.bag t) right.root b) :
    DownIn (unionParent left right attach) (unionDepth left right attach)
      (fun t => v ∈ t.elim left.bag right.bag) (.inl a) (.inr b) := by
  classical
  induction after with
  | refl here =>
    have par : unionParent left right attach (.inr right.root) = .inl attach := by
      simp [unionParent]
    refine .down (par.symm ▸ leftPath left right attach path) ?_ here
    change right.depth right.root + (left.depth attach + 1) ≠ 0
    omega
  | @down c prev dep here ih =>
    have ne : c ≠ right.root := fun h => dep ((right.root_zero _).mpr h)
    have par : unionParent left right attach (.inr c) = .inr (right.parent c) := by
      simp [unionParent,ne]
    refine .down (par.symm ▸ ih) ?_ here
    change right.depth c + (left.depth attach + 1) ≠ 0
    omega

noncomputable def join (hit : A ∩ B ⊆ left.bag attach)
    (card : (A ∩ B).card ≤ 3) (clique : BagClique H (A ∩ B))
    (separated : ∀ u ∈ A, u ∉ B → ∀ v ∈ B, v ∉ A → ¬ H.Adj u v) :
    RootedPieceTree (T := L ⊕ R) H piece (A ∪ B) C where
  parent := unionParent left right attach
  depth := unionDepth left right attach
  root := .inl left.root
  bag := Sum.elim left.bag right.bag
  root_zero := by
    intro t
    cases t with
    | inl t => simpa [unionDepth] using left.root_zero t
    | inr t => simp [unionDepth]
  depthStep := by
    classical
    intro t dep
    cases t with
    | inl t => exact left.depthStep t dep
    | inr t =>
      by_cases h : t = right.root
      · subst t
        simp [unionDepth,unionParent,(right.root_zero _).mpr rfl]
      · have step := right.depthStep t (fun z => h ((right.root_zero t).mp z))
        simp only [unionDepth,unionParent,Sum.elim_inr,if_neg h]
        omega
  inside := by
    classical
    intro t v mem
    cases t with
    | inl t => exact Finset.mem_union_left _ (left.inside t mem)
    | inr t => exact Finset.mem_union_right _ (right.inside t mem)
  pieces := by
    intro t
    cases t with
    | inl t => exact left.pieces t
    | inr t => exact right.pieces t
  at_root := left.at_root
  covers_cliques := by
    intro S sub m
    rcases clique_contained_on_side sub m separated with inA | inB
    · obtain ⟨t,mem⟩ := left.covers_cliques S inA m
      exact ⟨.inl t,mem⟩
    · obtain ⟨t,mem⟩ := right.covers_cliques S inB m
      exact ⟨.inr t,mem⟩
  running := by
    classical
    have mixed (v : Fin n) (t : L) (u : R) (vt : v ∈ left.bag t) (vu : v ∈ right.bag u) :
        ∃ a : L ⊕ R, DownIn (unionParent left right attach) (unionDepth left right attach)
          (fun z => v ∈ z.elim left.bag right.bag) a (.inl t) ∧
          DownIn (unionParent left right attach) (unionDepth left right attach)
            (fun z => v ∈ z.elim left.bag right.bag) a (.inr u) := by
      have onSeam := Finset.mem_inter.mpr ⟨left.inside _ vt,right.inside _ vu⟩
      obtain ⟨a,atT,atSeam⟩ := left.running v t attach vt (hit onSeam)
      exact ⟨.inl a,leftPath left right attach atT,
        enterRight left right attach atSeam (right_from_root right (right.at_root onSeam) vu)⟩
    intro v t u vt vu
    cases t <;> cases u
    · obtain ⟨a,one,two⟩ := left.running v _ _ vt vu
      exact ⟨.inl a,leftPath left right attach one,leftPath left right attach two⟩
    · exact mixed v _ _ vt vu
    · obtain ⟨a,one,two⟩ := mixed v _ _ vu vt
      exact ⟨a,two,one⟩
    · obtain ⟨a,one,two⟩ := right.running v _ _ vt vu
      exact ⟨.inr a,rightPath left right attach one,rightPath left right attach two⟩
  width := by
    classical
    intro t dep
    cases t with
    | inl t => exact left.width t dep
    | inr t =>
      by_cases h : t = right.root
      · have sub : right.bag t ∩ left.bag attach ⊆ A ∩ B := by
          intro v hv
          obtain ⟨hr,hl⟩ := Finset.mem_inter.mp hv
          exact Finset.mem_inter.mpr ⟨left.inside _ hl,right.inside _ hr⟩
        change (right.bag t ∩ (unionParent left right attach (.inr t)).elim left.bag right.bag).card ≤ 3
        simp only [unionParent,Sum.elim_inr,if_pos h,Sum.elim_inl]
        exact (Finset.card_le_card sub).trans card
      · simpa [unionParent,h] using right.width t (fun z => h ((right.root_zero t).mp z))
  seam_clique := by
    classical
    intro t dep
    cases t with
    | inl t => exact left.seam_clique t dep
    | inr t =>
      by_cases h : t = right.root
      · change BagClique H (right.bag t ∩ (unionParent left right attach (.inr t)).elim left.bag right.bag)
        simp only [unionParent,Sum.elim_inr,if_pos h,Sum.elim_inl]
        intro u hu v hv ne
        have into (w) (mem : w ∈ right.bag t ∩ left.bag attach) : w ∈ A ∩ B := by
          obtain ⟨wr,wl⟩ := Finset.mem_inter.mp mem
          exact Finset.mem_inter.mpr ⟨left.inside _ wl,right.inside _ wr⟩
        exact clique (into u hu) (into v hv) ne
      · simpa [unionParent,h] using right.seam_clique t (fun z => h ((right.root_zero t).mp z))

private def leaf {S C : Finset (Fin n)} (h : piece S) (sub : C ⊆ S) :
    RootedPieceTree (T := Unit) H piece S C where
  parent := id
  depth := fun _ => 0
  root := ()
  bag := fun _ => S
  root_zero := by intro ⟨⟩; simp
  depthStep := fun _ no => (no rfl).elim
  inside := fun _ => Finset.Subset.rfl
  pieces := fun _ => h
  at_root := sub
  covers_cliques := fun _ inc _ => ⟨(),inc⟩
  running := by intro v ⟨⟩ ⟨⟩ hv _; exact ⟨(),.refl hv,.refl hv⟩
  width := fun _ no => (no rfl).elim
  seam_clique := fun _ no => (no rfl).elim

theorem exists_tree {S : Finset (Fin n)} (p : CliqueSumCertificate H piece S) :
    ∀ C, C ⊆ S → BagClique H C → ∃ T : Type, Nonempty (RootedPieceTree (T := T) H piece S C) := by
  induction p with
  | leaf h => exact fun C inc _ => ⟨Unit,⟨leaf h inc⟩⟩
  | @join A B card clique separated _ _ ihL ihR =>
    intro C inc common
    rcases clique_contained_on_side inc common separated with ha | hb
    · obtain ⟨L,⟨left⟩⟩ := ihL C ha common
      obtain ⟨R,⟨right⟩⟩ := ihR (A ∩ B) Finset.inter_subset_right clique
      obtain ⟨attach,hit⟩ := left.covers_cliques _ Finset.inter_subset_left clique
      exact ⟨L ⊕ R,⟨left.join right attach hit card clique separated⟩⟩
    · obtain ⟨R,⟨right⟩⟩ := ihR C hb common
      have same : B ∩ A = A ∩ B := Finset.inter_comm _ _
      have swapped : BagClique H (B ∩ A) := same.symm ▸ clique
      obtain ⟨L,⟨left⟩⟩ := ihL (B ∩ A) Finset.inter_subset_right swapped
      obtain ⟨attach,hit⟩ := right.covers_cliques _ Finset.inter_subset_left swapped
      have sep : ∀ u ∈ B, u ∉ A → ∀ v ∈ A, v ∉ B → ¬ H.Adj u v :=
        fun u hu hnu v hv hnv adj => separated v hv hnv u hu hnu adj.symm
      exact ⟨R ⊕ L,⟨Finset.union_comm B A ▸ right.join left attach hit (same.symm ▸ card) swapped sep⟩⟩

noncomputable def toRooted {G : SimpleGraph (Fin n)} {T : Type}
    (tree : RootedPieceTree (T := T) H piece Finset.univ C) (le : G ≤ H) :
    RootedTreeBags (T := T) G where
  parent := tree.parent
  depth := tree.depth
  bag := tree.bag
  depthStep := tree.depthStep
  all_vertices := by
    classical
    intro v
    obtain ⟨t,inc⟩ := tree.covers_cliques {v} (Finset.subset_univ _) (by
      intro u hu w hw ne
      exact (ne ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hw).symm)).elim)
    exact ⟨t,inc (by simp)⟩
  all_edges := by
    classical
    intro u v edge
    have adj := le edge
    obtain ⟨t,inc⟩ := tree.covers_cliques {u,v} (Finset.subset_univ _) (by
      intro a ha b hb ne
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (ne rfl).elim
      · exact adj
      · exact adj.symm
      · exact (ne rfl).elim)
    exact ⟨t,inc (by simp),inc (by simp)⟩
  running := tree.running
  width := tree.width

theorem torso_le_supergraph {G : SimpleGraph (Fin n)} {T : Type}
    (tree : RootedPieceTree (T := T) H piece Finset.univ C) (le : G ≤ H) (t : T) :
    (tree.toRooted le).completedTorso t ≤ H := by
  intro u v edge
  obtain ⟨ne,_,_,source⟩ := edge
  have seam {c : T} (a : u ∈ (tree.toRooted le).adhesion c ∧ v ∈ (tree.toRooted le).adhesion c) :
      H.Adj u v := by
    classical
    have dep : tree.depth c ≠ 0 := by
      intro zero
      have e : (tree.toRooted le).depth c = 0 := zero
      simp [RootedTreeBags.adhesion,e] at a
    have e : (tree.toRooted le).depth c ≠ 0 := dep
    rw [(tree.toRooted le).adhesion_eq e] at a
    exact tree.seam_clique c dep a.1 a.2 ne
  rcases source with real | own | ⟨c,_,_,ua,va⟩
  · exact le real
  · exact seam own
  · exact seam ⟨ua,va⟩

end RootedPieceTree

/-- The conversion used at the interface to the external Wagner existence
theorem. The torso is supported on its original leaf and all of its edges
belong to the supergraph of the clique-sum certificate. -/
theorem rooted_of_clique_sum_certificate {n : Nat} {G H : SimpleGraph (Fin n)}
    {piece : Finset (Fin n) → Prop} (le : G ≤ H)
    (certificate : CliqueSumCertificate H piece Finset.univ) :
    ∃ (T : Type) (D : RootedTreeBags (T := T) G),
      ∀ t, piece (D.bag t) ∧ D.completedTorso t ≤ H := by
  obtain ⟨T,⟨tree⟩⟩ := RootedPieceTree.exists_tree certificate ∅ (Finset.empty_subset _)
    (by intro _ mem; simp at mem)
  exact ⟨T,tree.toRooted le,fun t => ⟨tree.pieces t,tree.torso_le_supergraph le t⟩⟩

#print axioms RootedPieceTree.exists_tree
#print axioms rooted_of_clique_sum_certificate
end K5Audit.Local
