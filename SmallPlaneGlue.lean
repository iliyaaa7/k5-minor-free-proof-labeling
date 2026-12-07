import PlanarityModel
import PlanarMerging
import CliqueSum
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace K5Audit.Local
open Target SimpleGraph

theorem excludes_mono {n : Nat} {A B : SimpleGraph (Fin n)} (incl : A ≤ B)
    (h : ExcludesPlanarObstructions B) : ExcludesPlanarObstructions A :=
  ⟨fun m => h.1 (subgraph_model (G := A) (fun _ _ e => incl e) m),
    fun m => h.2 (subgraphWalkMinor (G := A) K33 (fun _ _ e => incl e) m)⟩

private theorem left_right (i j : Fin 3) : K33.Adj (.inl i) (.inr j) := by
  simp [K33,completeBipartiteGraph]

private theorem missed_branch {n : Nat} (B : (Fin 3 ⊕ Fin 3) → Finset (Fin n))
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (incl : Fin 3 ↪ (Fin 3 ⊕ Fin 3)) (S : Finset (Fin n)) (small : S.card ≤ 2) :
    ∃ i : Fin 3, ∀ v ∈ B (incl i), v ∉ S := by
  classical
  by_contra! all
  let f (i : Fin 3) := Classical.choose (all i)
  have prop (i : Fin 3) : f i ∈ B (incl i) ∧ f i ∈ S := Classical.choose_spec (all i)
  have injective : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact Finset.disjoint_left.mp (dis _ _ (fun e => ne (incl.injective e))) (prop i).1
      (eq.symm ▸ (prop j).1)
  have sub : Finset.univ.image f ⊆ S := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact (prop i).2
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin] at bound
  omega

private theorem walk_stays {n : Nat} {G : SimpleGraph (Fin n)} {L R : Fin n → Prop}
    (edges : ∀ x y, G.Adj x y → (L x ∧ L y) ∨ (R x ∧ R y))
    {B : Finset (Fin n)} (avoid : ∀ v ∈ B, ¬ (L v ∧ R v))
    {a b : Fin n} (p : InWalk G B a b) (start : L a) : L b := by
  induction p with
  | refl h => exact start
  | @tail y z path edge mem ih =>
    have hy : y ∈ B := by cases path <;> assumption
    exact ((edges y z edge).resolve_right (fun h => avoid y hy ⟨ih,h.1⟩)).2

theorem k33_localizes_small {n : Nat} {G : SimpleGraph (Fin n)} (L R : Fin n → Prop)
    (edges : ∀ x y, G.Adj x y → (L x ∧ L y) ∨ (R x ∧ R y))
    (S : Finset (Fin n)) (seam : ∀ v, v ∈ S ↔ L v ∧ R v)
    (small : S.card ≤ 2)
    (clique : ∀ x y, (L x ∧ R x) → (L y ∧ R y) → x ≠ y → G.Adj x y)
    (model : ContainsMinor G K33) : ContainsMinor (Side G L) K33 ∨ ContainsMinor (Side G R) K33 := by
  obtain ⟨B,_,dis,paths,contact⟩ := model
  obtain ⟨a,ha⟩ := missed_branch B dis ⟨Sum.inl,Sum.inl_injective⟩ S small
  obtain ⟨b,hb⟩ := missed_branch B dis ⟨Sum.inr,Sum.inr_injective⟩ S small
  obtain ⟨x,xm,y,ym,xy⟩ := contact _ _ (left_right a b)
  have hits (P Q : Fin n → Prop)
      (options : ∀ u v, G.Adj u v → (P u ∧ P v) ∨ (Q u ∧ Q v))
      (avoidS : ∀ v, P v ∧ Q v → v ∈ S) (hx : P x) (hy : P y) :
      ∀ i, ∃ v ∈ B i, P v := by
    have xa {v} (m : v ∈ B (.inl a)) : ¬ (P v ∧ Q v) :=
      fun h => ha _ m (avoidS v h)
    have yb {v} (m : v ∈ B (.inr b)) : ¬ (P v ∧ Q v) :=
      fun h => hb _ m (avoidS v h)
    intro i
    cases i with
    | inl i =>
      obtain ⟨z,zm,w,wm,e⟩ := contact _ _ (left_right i b)
      have pw := walk_stays options (fun _ m => yb m) (paths _ y ym w wm) hy
      exact ⟨z,zm,((options z w e).resolve_right (fun h => yb wm ⟨pw,h.2⟩)).1⟩
    | inr i =>
      obtain ⟨z,zm,w,wm,e⟩ := contact _ _ (left_right a i)
      have pz := walk_stays options (fun _ m => xa m) (paths _ x xm z zm) hx
      exact ⟨w,wm,((options z w e).resolve_right (fun h => xa zm ⟨pz,h.1⟩)).2⟩
  rcases edges x y xy with ⟨xl,yl⟩ | ⟨xr,yr⟩
  · exact Or.inl (restrictWalkMinor K33 L (fun v => L v ∧ R v)
      (fun u v e lu lv => ⟨lu,((edges u v e).resolve_left (fun h => lv h.2)).1⟩)
      clique B (hits L R edges (fun v => (seam v).mpr) xl yl) dis paths contact)
  · exact Or.inr (restrictWalkMinor K33 R (fun v => L v ∧ R v)
      (fun u v e ru rv => ⟨((edges u v e).resolve_right (fun h => rv h.2)).1,ru⟩)
      clique B (hits R L (fun u v e => (edges u v e).symm)
        (fun v h => (seam v).mpr h.symm) xr yr) dis paths contact)

/-- The order-two clique gluing law in the obstruction model of planarity. -/
theorem excludes_union_small {n : Nat} (A B : SimpleGraph (Fin n))
    (L R : Fin n → Prop) (S : Finset (Fin n))
    (left : ExcludesPlanarObstructions A) (right : ExcludesPlanarObstructions B)
    (a_support : ∀ u v, A.Adj u v → L u ∧ L v)
    (b_support : ∀ u v, B.Adj u v → R u ∧ R v)
    (seam : ∀ v, L v ∧ R v ↔ v ∈ S)
    (a_clique : Triangle.Clique A.Adj S) (b_clique : Triangle.Clique B.Adj S)
    (small : S.card ≤ 2) :
    ExcludesPlanarObstructions (A ⊔ B) := by
  have edges (u v) (e : (A ⊔ B).Adj u v) : (L u ∧ L v) ∨ (R u ∧ R v) :=
    e.elim (fun h => Or.inl (a_support u v h)) (fun h => Or.inr (b_support u v h))
  have clique (u v) (hu : L u ∧ R u) (hv : L v ∧ R v) (ne : u ≠ v) : (A ⊔ B).Adj u v :=
    Or.inl (a_clique u ((seam u).mp hu) v ((seam v).mp hv) ne)
  have intoA (u v) (e : (Side (A ⊔ B) L).Adj u v) : A.Adj u v := by
    rcases e with ⟨a | b,lu,lv⟩
    · exact a
    · obtain ⟨ru,rv⟩ := b_support _ _ b
      exact a_clique u ((seam u).mp ⟨lu,ru⟩) v ((seam v).mp ⟨lv,rv⟩) (B.ne_of_adj b)
  have intoB (u v) (e : (Side (A ⊔ B) R).Adj u v) : B.Adj u v := by
    rcases e with ⟨a | b,ru,rv⟩
    · obtain ⟨lu,lv⟩ := a_support _ _ a
      exact b_clique u ((seam u).mp ⟨lu,ru⟩) v ((seam v).mp ⟨lv,rv⟩) (A.ne_of_adj a)
    · exact b
  exact ⟨fun m => (cliqueSum_localizes L R edges clique m).elim
      (fun p => left.1 (subgraph_model intoA p)) (fun p => right.1 (subgraph_model intoB p)),
    fun m => (k33_localizes_small L R edges S (fun v => (seam v).symm) small clique m).elim
      (fun p => left.2 (subgraphWalkMinor K33 intoA p))
      (fun p => right.2 (subgraphWalkMinor K33 intoB p))⟩

#print axioms excludes_union_small
end K5Audit.Local
