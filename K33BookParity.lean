import TwoPageMinor
import SmallPlaneGlue

namespace K5Audit.Local.TwoPageParity

/-- Sum over vertex-disjoint pairs of edges of the complete bipartite
graph. Each pair of rows and columns contributes two opposite matchings. -/
private def bipartiteSum (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Parity) : Parity :=
  let both i k j l := f i j k l + f i l k j
  both 0 1 0 1 + both 0 1 0 2 + both 0 1 1 2 +
  both 0 2 0 1 + both 0 2 0 2 + both 0 2 1 2 +
  both 1 2 0 1 + both 1 2 0 2 + both 1 2 1 2

private theorem rectangle (a b c d : Nat) (bd : b ≠ d) :
    interlace a b c d + interlace a d c b =
      1 + before b c + before d c + before a b + before a d := by
  have pair : before b d + before d b = 1 := by
    by_cases h : b < d
    · simp [before,h,show ¬ d < b by omega]
    · simp [before,h,show d < b by omega]
  have twice (z : Parity) : z + z = 0 := by
    calc z + z = 2 * z := (two_mul z).symm
         _ = 0 := by rw [show (2 : Parity) = 0 by decide,zero_mul]
  unfold interlace
  linear_combination pair + twice (before a c)

private theorem three_columns (a c b d e : Nat) (bd : b ≠ d) (be : b ≠ e) (de : d ≠ e) :
    (interlace a b c d + interlace a d c b) +
    (interlace a b c e + interlace a e c b) +
    (interlace a d c e + interlace a e c d) = 1 := by
  rw [rectangle _ _ _ _ bd,rectangle _ _ _ _ be,rectangle _ _ _ _ de]
  have twice (z : Parity) : z + z = 0 := by
    calc z + z = 2 * z := (two_mul z).symm
         _ = 0 := by rw [show (2 : Parity) = 0 by decide,zero_mul]
  have three : (1 : Parity) + 1 + 1 = 1 := by decide
  linear_combination three + twice (before b c) + twice (before d c) +
    twice (before e c) + twice (before a b) + twice (before a d) + twice (before a e)

private theorem bipartite_plain (a b : Fin 3 → Nat) (inj : Function.Injective b) :
    bipartiteSum (fun i j k l => interlace (a i) (b j) (a k) (b l)) = 1 := by
  have h (i k : Fin 3) :=
    three_columns (a i) (a k) (b 0) (b 1) (b 2)
      (fun eq => (by decide : (0 : Fin 3) ≠ 1) (inj eq))
      (fun eq => (by decide : (0 : Fin 3) ≠ 2) (inj eq))
      (fun eq => (by decide : (1 : Fin 3) ≠ 2) (inj eq))
  unfold bipartiteSum
  dsimp only
  have three : (1 : Parity) + 1 + 1 = 1 := by decide
  linear_combination h 0 1 + h 0 2 + h 1 2 + three

private theorem weighted_rectangle {u v : Nat} (p : Route u v) (a b c d : Nat) :
    weighted p a c + weighted p a d + weighted p b c + weighted p b d = 0 := by
  have twice (z : Parity) : z + z = 0 := by
    calc z + z = 2 * z := (two_mul z).symm
         _ = 0 := by rw [show (2 : Parity) = 0 by decide,zero_mul]
  linear_combination weighted_triangle p a c d + weighted_triangle p b c d -
    twice (weighted p c d)

/-- The independent-edge crossing parity of a routed (K_{3,3}) is odd
when routes of independent edges have disjoint vertex sets. -/
theorem k33_routes_cross {a b : Fin 3 → Nat} (inj : Function.Injective b)
    (r : ∀ i j, Route (a i) (b j))
    (separate : ∀ i j k l, i ≠ k → j ≠ l →
       (r i j).Good (fun e => (r k l).Good (Separate e))) :
    bipartiteSum (fun i j k l => crosses (r i j) (r k l)) = 1 := by
  let plain i j k l := interlace (a i) (b j) (a k) (b l)
  let w i j k l := weighted (r i j) (a k) (b l)
  have expansion (i j k l : Fin 3) (ik : i ≠ k) (jl : j ≠ l) :
      crosses (r i j) (r k l) = plain i j k l + w i j k l + w k l i j :=
    crosses_expand _ _ (separate i j k l ik jl)
  have bare := bipartite_plain a b inj
  have even : bipartiteSum (fun i j k l => w i j k l + w k l i j) = 0 := by
    unfold bipartiteSum
    dsimp only
    linear_combination weighted_rectangle (r 0 0) (a 1) (a 2) (b 1) (b 2) +
      weighted_rectangle (r 0 1) (a 1) (a 2) (b 0) (b 2) +
      weighted_rectangle (r 0 2) (a 1) (a 2) (b 0) (b 1) +
      weighted_rectangle (r 1 0) (a 0) (a 2) (b 1) (b 2) +
      weighted_rectangle (r 1 1) (a 0) (a 2) (b 0) (b 2) +
      weighted_rectangle (r 1 2) (a 0) (a 2) (b 0) (b 1) +
      weighted_rectangle (r 2 0) (a 0) (a 1) (b 1) (b 2) +
      weighted_rectangle (r 2 1) (a 0) (a 1) (b 0) (b 2) +
      weighted_rectangle (r 2 2) (a 0) (a 1) (b 0) (b 1)
  unfold bipartiteSum at bare even ⊢
  dsimp only at bare even ⊢
  rw [expansion 0 0 1 1 (by decide) (by decide),
    expansion 0 1 1 0 (by decide) (by decide),
    expansion 0 0 1 2 (by decide) (by decide),
    expansion 0 2 1 0 (by decide) (by decide),
    expansion 0 1 1 2 (by decide) (by decide),
    expansion 0 2 1 1 (by decide) (by decide),
    expansion 0 0 2 1 (by decide) (by decide),
    expansion 0 1 2 0 (by decide) (by decide),
    expansion 0 0 2 2 (by decide) (by decide),
    expansion 0 2 2 0 (by decide) (by decide),
    expansion 0 1 2 2 (by decide) (by decide),
    expansion 0 2 2 1 (by decide) (by decide),
    expansion 1 0 2 1 (by decide) (by decide),
    expansion 1 1 2 0 (by decide) (by decide),
    expansion 1 0 2 2 (by decide) (by decide),
    expansion 1 2 2 0 (by decide) (by decide),
    expansion 1 1 2 2 (by decide) (by decide),
    expansion 1 2 2 1 (by decide) (by decide)]
  linear_combination bare + even

open Target

/-- A graph drawn on two noncrossing pages contains no (K_{3,3}) minor. -/
theorem twoPageK33Sound {m : Nat} (G : SimpleGraph (Fin m)) (a b : Nat → Nat → Prop)
    (pages : ∀ i j : Fin m, G.Adj i j ↔ a i.val j.val ∨ b i.val j.val)
    (left : ∀ i j k l, ¬ Crossing a i j k l)
    (right : ∀ i j k l, ¬ Crossing b i j k l) : ¬ ContainsMinor G K33 := by
  classical
  rintro ⟨B,nonempty,disjoint,connected,adjacent⟩
  let rep (i : Fin 3 ⊕ Fin 3) := Classical.choose (nonempty i)
  have mem (i : Fin 3 ⊕ Fin 3) : rep i ∈ B i := Classical.choose_spec (nonempty i)
  have separatePoints {i j : Fin 3 ⊕ Fin 3} (ne : i ≠ j) {x y : Nat}
      (h : pointSet (B i) x) (k : pointSet (B j) y) : x ≠ y := by
    rintro rfl
    obtain ⟨u,um,eq⟩ := h
    obtain ⟨v,vm,eq'⟩ := k
    have same : u = v := Fin.ext (eq.trans eq'.symm)
    exact Finset.disjoint_left.mp (disjoint i j ne) um (same ▸ vm)
  let x (i : Fin 3) := (rep (.inl i)).val
  let y (j : Fin 3) := (rep (.inr j)).val
  let both (i j : Fin 3) (k : Nat) := pointSet (B (.inl i)) k ∨ pointSet (B (.inr j)) k
  have injective : Function.Injective y := by
    intro i j eq
    by_contra ne
    exact separatePoints (fun h => ne (Sum.inr.inj h))
      (⟨rep (.inr i),mem (.inr i),rfl⟩ : pointSet (B (.inr i)) (y i))
      (⟨rep (.inr j),mem (.inr j),rfl⟩ : pointSet (B (.inr j)) (y j)) eq
  have existsRoute (i j : Fin 3) : ∃ p : Route (x i) (y j),
      p.Good (fun e => OnPage a b e ∧ InSupport (both i j) e) := by
    have ij : K33.Adj (.inl i) (.inr j) := by simp [K33,completeBipartiteGraph]
    obtain ⟨u,um,v,vm,edge⟩ := adjacent _ _ ij
    obtain ⟨p,gp⟩ := route_from_walk pages (connected (.inl i) _ (mem _) u um)
    obtain ⟨q,gq⟩ := route_from_walk pages (connected (.inr j) v vm _ (mem _))
    obtain ⟨c,valid⟩ := edge_page pages edge
    let link : Arc := ⟨u.val,v.val,c⟩
    have first := p.good_imp
      (q := fun e => OnPage a b e ∧ InSupport (both i j) e)
      (fun _ h => ⟨h.1,Or.inl h.2.1,Or.inl h.2.2⟩) gp
    have last := q.good_imp
      (q := fun e => OnPage a b e ∧ InSupport (both i j) e)
      (fun _ h => ⟨h.1,Or.inr h.2.1,Or.inr h.2.2⟩) gq
    have middle : (Route.cons link q).Good
        (fun e => OnPage a b e ∧ InSupport (both i j) e) :=
      ⟨⟨valid,Or.inl ⟨u,um,rfl⟩,Or.inr ⟨v,vm,rfl⟩⟩,last⟩
    exact ⟨p.append (.cons link q),p.good_append _ first middle⟩
  choose r good using existsRoute
  have separated (i j k l : Fin 3) (ik : i ≠ k) (jl : j ≠ l) :
      (r i j).Good (fun e => (r k l).Good (Separate e)) := by
    have noMeet (u v : Nat) (U : both i j u) (V : both k l v) : u ≠ v := by
      rcases U with U | U <;> rcases V with V | V
      · exact separatePoints (fun h => ik (Sum.inl.inj h)) U V
      · exact separatePoints Sum.inl_ne_inr U V
      · exact separatePoints Sum.inr_ne_inl U V
      · exact separatePoints (fun h => jl (Sum.inr.inj h)) U V
    apply (r i j).good_imp ?_ (good i j)
    intro e E
    apply (r k l).good_imp ?_ (good k l)
    intro f F
    exact ⟨noMeet _ _ E.2.1 F.2.1,noMeet _ _ E.2.1 F.2.2,
      noMeet _ _ E.2.2 F.2.1,noMeet _ _ E.2.2 F.2.2⟩
  have legal (i j : Fin 3) : (r i j).Good (OnPage a b) :=
    (r i j).good_imp (fun _ h => h.1) (good i j)
  have zero (i j k l : Fin 3) (ik : i ≠ k) (jl : j ≠ l) : crosses (r i j) (r k l) = 0 :=
    crosses_of_pages left right _ _ (legal i j) (legal k l) (separated i j k l ik jl)
  have odd := k33_routes_cross injective r separated
  unfold bipartiteSum at odd
  dsimp only at odd
  rw [zero 0 0 1 1 (by decide) (by decide),
    zero 0 0 1 2 (by decide) (by decide),
    zero 0 1 1 0 (by decide) (by decide),
    zero 0 1 1 2 (by decide) (by decide),
    zero 0 2 1 0 (by decide) (by decide),
    zero 0 2 1 1 (by decide) (by decide),
    zero 0 0 2 1 (by decide) (by decide),
    zero 0 0 2 2 (by decide) (by decide),
    zero 0 1 2 0 (by decide) (by decide),
    zero 0 1 2 2 (by decide) (by decide),
    zero 0 2 2 0 (by decide) (by decide),
    zero 0 2 2 1 (by decide) (by decide),
    zero 1 0 2 1 (by decide) (by decide),
    zero 1 0 2 2 (by decide) (by decide),
    zero 1 1 2 0 (by decide) (by decide),
    zero 1 1 2 2 (by decide) (by decide),
    zero 1 2 2 0 (by decide) (by decide),
    zero 1 2 2 1 (by decide) (by decide)] at odd
  exact (by decide : (0 : Parity) ≠ 1) (by simpa using odd)

#print axioms k33_routes_cross
#print axioms twoPageK33Sound
end K5Audit.Local.TwoPageParity
