import TorsoSoundness
import CliqueSum
import Mathlib.Data.Finset.Max

namespace K5Audit.Local
open Target

variable {n : Nat} {G : SimpleGraph (Fin n)} {id : Fin n → Nat} {torso : TorsoVerifier}

def torsoGraph (views : AcceptedViews G.Adj id torso) (t : Nodes views) : SimpleGraph (Fin n) where
  Adj := TorsoAdj G.Adj (homeNode views) (adhesion views) (childOf views G.symm) t
  symm := by
    intro u v h
    obtain ⟨ne,hu,hv,edge | sep | ⟨c,hc,hcu,hcv⟩⟩ := h
    · exact ⟨ne.symm,hv,hu,Or.inl (G.symm edge)⟩
    · exact ⟨ne.symm,hv,hu,Or.inr (Or.inl sep.symm)⟩
    · exact ⟨ne.symm,hv,hu,Or.inr (Or.inr ⟨c,hc,hcv,hcu⟩)⟩
  loopless := fun _ h => h.1 rfl

private def torsoUnion (views : AcceptedViews G.Adj id torso)
    (parts : Finset (Nodes views)) : SimpleGraph (Fin n) where
  Adj u v := ∃ t ∈ parts, (torsoGraph views t).Adj u v
  symm := fun _ _ ⟨t,ht,e⟩ => ⟨t,ht,(torsoGraph views t).symm e⟩
  loopless := fun _ ⟨t,_,e⟩ => (torsoGraph views t).loopless _ e

private theorem union_localizes (views : AcceptedViews G.Adj id torso)
    (injective : Function.Injective id) (parts : Finset (Nodes views))
    (closed : ∀ t ∈ parts, depth t ≠ 0 → parentNode views G.symm t ∈ parts)
    (model : HasK5Minor (torsoUnion views parts)) :
    ∃ t ∈ parts, HasK5Minor (torsoGraph views t) := by
  classical
  revert closed model
  induction parts using Finset.strongInductionOn
  rename_i parts ih
  intro closed model
  have nonempty : parts.Nonempty := by
    obtain ⟨B,_,_,_,join⟩ := model
    obtain ⟨u,_,v,_,t,ht,_⟩ := join 0 1 (by decide)
    exact ⟨t,ht⟩
  obtain ⟨leaf, hl, maximal⟩ := parts.exists_max_image depth nonempty
  let rest := parts.erase leaf
  let L := fun v => Bag (homeNode views) (adhesion views) leaf v
  let R := fun v => ∃ t ∈ rest, Bag (homeNode views) (adhesion views) t v
  have restClosed : ∀ t ∈ rest, depth t ≠ 0 → parentNode views G.symm t ∈ rest := by
    intro t ht positive
    obtain ⟨_, old⟩ := Finset.mem_erase.mp ht
    have pOld := closed t old positive
    have dep := (parent_spec views G.symm t positive).2
    have bound := maximal t old
    exact Finset.mem_erase.mpr ⟨fun eq => by rw [eq] at dep; omega,pOld⟩
  have overlap (v : Fin n) (lv : L v) (rv : R v) : adhesion views leaf v := by
    rcases lv with home | hab
    · obtain ⟨t,ht,vt⟩ := rv
      obtain ⟨different, old⟩ := Finset.mem_erase.mp ht
      rcases vt with home' | atBoundary
      · exact (different (home'.symm.trans home)).elim
      · have step := boundary_parent views G.symm injective
        have smaller := (adhesion_home_depth (homeNode views) (adhesion views)
          (parentNode views G.symm) depth step t v atBoundary).1
        rw [home] at smaller
        exact (Nat.not_lt_of_ge (maximal t old) smaller).elim
    · exact hab
  have sharedParent {u v : Fin n} (hu : adhesion views leaf u) (hv : adhesion views leaf v)
      (ne : u ≠ v) : (torsoUnion views rest).Adj u v := by
    obtain ⟨dep, up⟩ := boundary_parent views G.symm injective leaf u hu
    have vp := (boundary_parent views G.symm injective leaf v hv).2
    have positive : depth leaf ≠ 0 := by omega
    have pIn := closed leaf hl positive
    have pRest : parentNode views G.symm leaf ∈ rest :=
      Finset.mem_erase.mpr ⟨fun eq => by rw [eq] at dep; omega,pIn⟩
    exact ⟨_,pRest,ne,up,vp,Or.inr (Or.inr ⟨leaf,⟨positive,rfl⟩,hu,hv⟩)⟩
  have sideCover (u v : Fin n) (e : (torsoUnion views parts).Adj u v) :
      (L u ∧ L v) ∨ (R u ∧ R v) := by
    obtain ⟨t,ht,_,hu,hv,_⟩ := e
    by_cases eq : t = leaf
    · subst t
      exact Or.inl ⟨hu,hv⟩
    · exact Or.inr ⟨⟨t,Finset.mem_erase.mpr ⟨eq,ht⟩,hu⟩,
        ⟨t,Finset.mem_erase.mpr ⟨eq,ht⟩,hv⟩⟩
  have clique (u v : Fin n) (hu : L u ∧ R u) (hv : L v ∧ R v) (ne : u ≠ v) :
      (torsoUnion views parts).Adj u v :=
    ⟨leaf,hl,ne,hu.1,hv.1,Or.inr (Or.inl ⟨overlap u hu.1 hu.2,overlap v hv.1 hv.2⟩)⟩
  rcases cliqueSum_localizes L R sideCover clique model with left | right
  · refine ⟨leaf,hl,subgraph_model (fun u v e => ?_) left⟩
    obtain ⟨⟨t,ht,edge⟩,lu,lv⟩ := e
    by_cases eq : t = leaf
    · simpa [eq] using edge
    · have tRest : t ∈ rest := Finset.mem_erase.mpr ⟨eq,ht⟩
      exact ⟨edge.1,lu,lv,Or.inr (Or.inl
        ⟨overlap u lu ⟨t,tRest,edge.2.1⟩,overlap v lv ⟨t,tRest,edge.2.2.1⟩⟩)⟩
  · have smaller : rest ⊂ parts := Finset.erase_ssubset hl
    have restModel : HasK5Minor (torsoUnion views rest) := by
      apply subgraph_model _ right
      intro u v e
      obtain ⟨⟨t,ht,edge⟩,ru,rv⟩ := e
      by_cases eq : t = leaf
      · subst t
        exact sharedParent (overlap u edge.2.1 ru) (overlap v edge.2.2.1 rv) edge.1
      · exact ⟨t,Finset.mem_erase.mpr ⟨eq,ht⟩,edge⟩
    obtain ⟨t,ht,tm⟩ := ih rest smaller restClosed restModel
    exact ⟨t,(Finset.mem_erase.mp ht).2,tm⟩

theorem minor_localizes_to_torso (views : AcceptedViews G.Adj id torso)
    (injective : Function.Injective id) (model : HasK5Minor G) :
    ∃ t : Nodes views, HasK5Minor (torsoGraph views t) := by
  classical
  have surj : Function.Surjective (homeNode views) := by
    intro t
    obtain ⟨v,h,hh,hr⟩ := t.property
    obtain ⟨w,_,_,_,_,_,hw⟩ := views.anchor v h hh
    exact ⟨w,Subtype.ext (hw.trans hr)⟩
  letI := Fintype.ofSurjective (homeNode views) surj
  let all : Finset (Nodes views) := Finset.univ
  have enlarged : HasK5Minor (torsoUnion views all) := by
    apply subgraph_model _ model
    intro u v edge
    obtain ⟨t,hu,hv⟩ := bags_cover_edges views injective edge
    exact ⟨t,Finset.mem_univ _,G.ne_of_adj edge,hu,hv,Or.inl edge⟩
  obtain ⟨t,_,tm⟩ := union_localizes views injective all
    (fun _ _ _ => Finset.mem_univ _) enlarged
  exact ⟨t,tm⟩

/-- The interface that an independent planar/Wagner torso checker must satisfy.
Outside the support, the ambient graph has isolated vertices. -/
def TorsoSound (check : TorsoVerifier) : Prop :=
  ∀ (n : Nat) (H : SimpleGraph (Fin n)) (I : Fin n → Nat),
    Function.Injective I → ∀ (support : Fin n → Prop) (label : Fin n → Bits),
    (∀ ⦃u v⦄, H.Adj u v → support u ∧ support v) →
    (∀ v, support v → ∃ messages,
      check (I v) (label v) messages = true ∧
      ∀ x l, (x,l) ∈ messages ↔ ∃ u, I u = x ∧ H.Adj v u ∧ l = label u) →
    ¬ HasK5Minor H

theorem accepted_is_minor_free (planar : PlanarVerifier)
    (soundTorso : TorsoSound (checkTorso planar)) (G : SimpleGraph (Fin n))
    (dec : DecidableRel G.Adj) (I : Fin n → Nat) (injective : Function.Injective I)
    (bits : Fin n → Bits) (accepted : AcceptAll (verifier planar) G dec I bits) :
    ¬ HasK5Minor G := by
  let views := acceptedViewsOfBits G dec I bits planar accepted
  intro model
  obtain ⟨t, hm⟩ := minor_localizes_to_torso views injective model
  apply soundTorso n (torsoGraph views t) I injective
    (Bag (homeNode views) (adhesion views) t) (torsoLabel views t) _ _ hm
  · intro u v edge
    exact ⟨edge.2.1,edge.2.2.1⟩
  · intro v member
    exact executable_torso_view views G.symm injective member

#print axioms accepted_is_minor_free
#print axioms minor_localizes_to_torso
end K5Audit.Local
