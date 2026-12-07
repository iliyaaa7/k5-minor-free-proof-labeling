import K5Core
import Mathlib.Combinatorics.SimpleGraph.Path

namespace K5Audit.Local
open SimpleGraph

private theorem support_of_vertex_list {V : Type} (H : SimpleGraph V) (xs : List V)
    {x y : V} (first : xs.head? = some x) (last : xs.getLast? = some y)
    (links : ∀ e ∈ xs.zip (xs.drop 1), H.Adj e.1 e.2) :
    ∃ p : H.Walk x y, p.support = xs := by
  induction xs generalizing x y with
  | nil => simp at first
  | cons a tail ih =>
    have base : a = x := by simpa using first
    subst x
    cases tail with
    | nil =>
      have eq : a = y := by simpa using last
      subst y
      exact ⟨.nil,rfl⟩
    | cons b tail =>
      have rest : ∀ e ∈ (b :: tail).zip ((b :: tail).drop 1), H.Adj e.1 e.2 := by
        intro e mem
        apply links
        change e ∈ (a,b) :: (b :: tail).zip tail
        exact List.mem_cons_of_mem _ mem
      obtain ⟨p,support⟩ := ih (x := b) (y := y) rfl (by simpa using last) rest
      have edge : H.Adj a b := links (a,b) (by
        change (a,b) ∈ (a,b) :: (b :: tail).zip tail
        simp)
      exact ⟨.cons edge p,by simp [support]⟩

private def template (x y : Fin 8) : SimpleGraph (Fin 8) where
  Adj a b := K5Audit.wagnerAdj a b = true ∧ s(a,b) ≠ s(x,y)
  symm := by
    intro a b e
    have symm : ∀ i j : Fin 8, K5Audit.wagnerAdj i j = true → K5Audit.wagnerAdj j i = true := by decide
    exact ⟨symm a b e.1,fun h => e.2 (Sym2.eq_swap.trans h)⟩
  loopless := by
    intro a e
    have h : ∀ i : Fin 8, K5Audit.wagnerAdj i i = false := by decide
    simp [h a] at e

private theorem routeOK_walk {x y : Fin 8} {xs : List (Fin 8)} (ok : K5Audit.routeOK x y xs = true) :
    ∃ p : (template x y).Walk x y, p.support = xs := by
  simp only [K5Audit.routeOK,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at ok
  apply support_of_vertex_list (template x y) xs ok.1.1.1 ok.1.1.2
  rintro ⟨u,v⟩ mem
  have edge := List.all_eq_true.mp ok.2 _ mem
  obtain ⟨adj,no⟩ := Bool.and_eq_true_iff.mp edge
  refine ⟨adj,?_⟩
  intro eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at no

private theorem common_vertices {x y : Fin 8} {p q : List (Fin 8)}
    (check : K5Audit.interiorsDisjoint x y p q = true)
    (v : Fin 8) (first : v ∈ p) (second : v ∈ q) : v = x ∨ v = y := by
  by_contra outside
  have nx : v ≠ x := fun eq => outside (Or.inl eq)
  have ny : v ≠ y := fun eq => outside (Or.inr eq)
  have inFirst : v ∈ p.filter (fun z => z != x && z != y) := by simp [first,nx,ny]
  have inSecond : v ∈ q.filter (fun z => z != x && z != y) := by simp [second,nx,ny]
  exact (by simpa [K5Audit.interiorsDisjoint,inSecond] using
    List.all_eq_true.mp check v inFirst : False)

private theorem two_template_walks {x y : Fin 8} (adj : K5Audit.wagnerAdj x y = true) :
    ∃ p q : (template x y).Walk x y, ∀ e ∈ p.edges, e ∉ q.edges := by
  obtain ⟨pOK,qOK,disjoint⟩ := K5Audit.wagner_two_routes x y adj
  obtain ⟨p,hp⟩ := routeOK_walk pOK
  obtain ⟨q,hq⟩ := routeOK_walk qOK
  refine ⟨p,q,?_⟩
  intro e ep eq
  induction e using Sym2.inductionOn with
  | _ u v =>
    have hu : u = x ∨ u = y := common_vertices disjoint _ (hp ▸ p.fst_mem_support_of_mem_edges ep)
      (hq ▸ q.fst_mem_support_of_mem_edges eq)
    have hv : v = x ∨ v = y := common_vertices disjoint _ (hp ▸ p.snd_mem_support_of_mem_edges ep)
      (hq ▸ q.snd_mem_support_of_mem_edges eq)
    have edge := p.adj_of_mem_edges ep
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (template _ _).loopless _ edge
    · exact edge.2 rfl
    · exact edge.2 Sym2.eq_swap
    · exact (template _ _).loopless _ edge

/-- The two routes survive in any proxy graph containing all Wagner
edges except possibly the parent-adhesion pair. -/
theorem wagner_proxy_walks {V : Type} (H : SimpleGraph V) (emb : Fin 8 ↪ V) {x y : Fin 8}
    (adj : K5Audit.wagnerAdj x y = true)
    (other : ∀ u v, K5Audit.wagnerAdj u v = true → s(u,v) ≠ s(x,y) → H.Adj (emb u) (emb v)) :
    ∃ p q : H.Walk (emb x) (emb y),
      (∀ v ∈ p.support, v ∈ Set.range emb) ∧
      (∀ v ∈ q.support, v ∈ Set.range emb) ∧
      ∀ e ∈ p.edges, e ∉ q.edges := by
  let f : template x y →g H := ⟨emb,fun e => other _ _ e.1 e.2⟩
  obtain ⟨p,q,disjoint⟩ := two_template_walks adj
  refine ⟨p.map f,q.map f,?_,?_,?_⟩
  · intro v hv
    rw [Walk.support_map] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨u,rfl⟩
  · intro v hv
    rw [Walk.support_map] at hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
    exact ⟨u,rfl⟩
  · intro e ep eq
    rw [Walk.edges_map] at ep eq
    obtain ⟨a,ha,eqa⟩ := List.mem_map.mp ep
    obtain ⟨b,hb,eqb⟩ := List.mem_map.mp eq
    have eq' : a = b := Sym2.map.injective emb.injective (eqa.trans eqb.symm)
    exact disjoint a ha (eq'.symm ▸ hb)

#print axioms wagner_proxy_walks
end K5Audit.Local
