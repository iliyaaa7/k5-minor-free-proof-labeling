import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace K5Audit.Local.ExternalWagner

open SimpleGraph

/-- An edge cut of a tree is entered once and exited once by a closed
walk that uses each orientation exactly once. The entire excursion is
a single interval of visits. -/
theorem euler_tree_cut_interval {V : Type} {T : SimpleGraph V} (tree : T.IsTree)
    (k : Nat) (visit : Nat → V)
    (along : ∀ i, 1 ≤ i → i ≤ k → T.Adj (visit i) (visit (i+1)))
    (once : ∀ u v, T.Adj u v → ∃! i : Nat,
      1 ≤ i ∧ i ≤ k ∧ visit i = u ∧ visit (i+1) = v)
    {u v : V} (edge : T.Adj u v)
    (rootOnLeft : (T.deleteEdges {s(u,v)}).Reachable (visit 1) u) :
    ∃ a b : Nat, 1 ≤ a ∧ a < b ∧ b ≤ k ∧
      visit a = u ∧ visit (a+1) = v ∧ visit b = v ∧ visit (b+1) = u ∧
      ∀ i, 1 ≤ i → i ≤ k+1 →
        ((T.deleteEdges {s(u,v)}).Reachable v (visit i) ↔ a < i ∧ i ≤ b) := by
  let cut := T.deleteEdges {s(u,v)}
  let inside (i : Nat) := cut.Reachable v (visit i)
  have notUV : ¬ cut.Reachable u v :=
    (isBridge_iff.mp ((isAcyclic_iff_forall_isBridge.mp tree.isAcyclic) edge))
  have noAtStart : ¬ inside 1 :=
    fun h => notUV (rootOnLeft.symm.trans h.symm)
  obtain ⟨a,⟨a₁,ak,au,av⟩,uniqueA⟩ := once u v edge
  obtain ⟨b,⟨b₁,bk,bv,bu⟩,uniqueB⟩ := once v u edge.symm
  have ain : inside (a+1) := by change cut.Reachable v (visit (a+1)); rw [av]
  have aout : ¬ inside a := fun h => notUV (au ▸ h.symm)
  have bin : inside b := by change cut.Reachable v (visit b); rw [bv]
  have bout : ¬ inside (b+1) := fun h => notUV (bu ▸ h.symm)
  have unchanged (i : Nat) (i₁ : 1 ≤ i) (ik : i ≤ k) (ia : i ≠ a) (ib : i ≠ b) :
      inside (i+1) ↔ inside i := by
    have oldEdge : cut.Adj (visit i) (visit (i+1)) := by
      refine deleteEdges_adj.mpr ⟨along i i₁ ik,fun h => ?_⟩
      have edgeEq : s(visit i, visit (i+1)) = s(u,v) := Set.mem_singleton_iff.mp h
      rcases Sym2.eq_iff.mp edgeEq with ⟨src,dst⟩ | ⟨src,dst⟩
      · exact ia (uniqueA i ⟨i₁,ik,src,dst⟩)
      · exact ib (uniqueB i ⟨i₁,ik,src,dst⟩)
    exact ⟨fun h => h.trans oldEdge.symm.reachable,fun h => h.trans oldEdge.reachable⟩
  have beforeEntry (i : Nat) (i₁ : 1 ≤ i) (ia : i ≤ a) (ib : i ≤ b) : ¬ inside i := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases base : i = 0
      · simpa [base] using noAtStart
      · exact fun h => ih (by omega) (by omega) (by omega)
          ((unchanged i (by omega) (by omega) (by omega) (by omega)).mp h)
  have ordered : a < b := by
    by_contra! h
    exact beforeEntry b b₁ h le_rfl bin
  refine ⟨a,b,a₁,ordered,bk,au,av,bv,bu,?_⟩
  intro i i₁ ik
  change inside i ↔ a < i ∧ i ≤ b
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases start : i = 0
    · simp [start,noAtStart,show ¬ a < 1 by omega]
    by_cases entry : i = a
    · subst i
      exact iff_of_true ain ⟨by omega,by omega⟩
    by_cases exit : i = b
    · subst i
      exact iff_of_false bout (by omega)
    rw [unchanged i (by omega) (by omega) entry exit,ih (by omega) (by omega)]
    omega

#print axioms euler_tree_cut_interval
end K5Audit.Local.ExternalWagner
