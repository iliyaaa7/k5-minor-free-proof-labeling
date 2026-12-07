import TwoPageParity

namespace K5Audit.Local.TwoPageParity
open Target

private def Independent (i j k l : Fin 5) : Prop :=
  i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

private instance (i j k l : Fin 5) : Decidable (Independent i j k l) := by
  unfold Independent
  infer_instance

/-- Sum over each unordered pair of vertex-disjoint edges of the complete
graph on five indices. The terms are grouped by their four endpoints. -/
private def independentSum (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Parity) : Parity :=
  let pairings a b c d := f a b c d + f a c b d + f a d b c
  pairings 0 1 2 3 + pairings 0 1 2 4 + pairings 0 1 3 4 +
    pairings 0 2 3 4 + pairings 1 2 3 4

private theorem independentSum_zero (f : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Parity)
    (zero : ∀ i j k l, Independent i j k l → f i j k l = 0) :
    independentSum f = 0 := by
  unfold independentSum
  dsimp only
  rw [zero 0 1 2 3 (by decide),
    zero 0 2 1 3 (by decide),
    zero 0 3 1 2 (by decide),
    zero 0 1 2 4 (by decide),
    zero 0 2 1 4 (by decide),
    zero 0 4 1 2 (by decide),
    zero 0 1 3 4 (by decide),
    zero 0 3 1 4 (by decide),
    zero 0 4 1 3 (by decide),
    zero 0 2 3 4 (by decide),
    zero 0 3 2 4 (by decide),
    zero 0 4 2 3 (by decide),
    zero 1 2 3 4 (by decide),
    zero 1 3 2 4 (by decide),
    zero 1 4 2 3 (by decide)]
  decide

private theorem independentSum_add (f g : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Parity) :
    independentSum (fun i j k l => f i j k l + g i j k l) =
      independentSum f + independentSum g := by
  unfold independentSum
  dsimp only
  ring

private theorem route_crossings_odd (x : Fin 5 → Nat) (injective : Function.Injective x)
    (r : ∀ i j, Route (x i) (x j))
    (sep : ∀ i j k l, Independent i j k l →
      (r i j).Good (fun e => (r k l).Good (Separate e))) :
    independentSum (fun i j k l => crosses (r i j) (r k l)) = 1 := by
  let plain i j k l := interlace (x i) (x j) (x k) (x l)
  let w i j k l := weighted (r i j) (x k) (x l)
  have distinct {i j : Fin 5} (ne : i ≠ j) : x i ≠ x j := fun h => ne (injective h)
  have component (i j k l : Fin 5) (h : Independent i j k l) :
      crosses (r i j) (r k l) = plain i j k l + w i j k l + w k l i j :=
    crosses_expand _ _ (sep i j k l h)
  have eq : independentSum (fun i j k l => crosses (r i j) (r k l)) =
      independentSum (fun i j k l => plain i j k l + (w i j k l + w k l i j)) := by
    unfold independentSum
    dsimp only
    rw [component 0 1 2 3 (by decide),
    component 0 2 1 3 (by decide),
    component 0 3 1 2 (by decide),
    component 0 1 2 4 (by decide),
    component 0 2 1 4 (by decide),
    component 0 4 1 2 (by decide),
    component 0 1 3 4 (by decide),
    component 0 3 1 4 (by decide),
    component 0 4 1 3 (by decide),
    component 0 2 3 4 (by decide),
    component 0 3 2 4 (by decide),
    component 0 4 2 3 (by decide),
    component 1 2 3 4 (by decide),
    component 1 3 2 4 (by decide),
    component 1 4 2 3 (by decide)]
    ring
  have odd (a b c d : Fin 5) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
      plain a b c d + plain a c b d + plain a d b c = 1 :=
    interlace_four (distinct bc) (distinct bd) (distinct cd)
  have bare : independentSum plain = 1 := by
    unfold independentSum
    dsimp only
    rw [odd 0 1 2 3 (by decide) (by decide) (by decide),
    odd 0 1 2 4 (by decide) (by decide) (by decide),
    odd 0 1 3 4 (by decide) (by decide) (by decide),
    odd 0 2 3 4 (by decide) (by decide) (by decide),
    odd 1 2 3 4 (by decide) (by decide) (by decide)]
    decide
  have triangle (i j a b c : Fin 5) : w i j a b + w i j a c + w i j b c = 0 :=
    weighted_triangle (r i j) (x a) (x b) (x c)
  have even : independentSum (fun i j k l => w i j k l + w k l i j) = 0 := by
    unfold independentSum
    dsimp only
    linear_combination triangle 0 1 2 3 4 +
      triangle 0 2 1 3 4 +
      triangle 0 3 1 2 4 +
      triangle 0 4 1 2 3 +
      triangle 1 2 0 3 4 +
      triangle 1 3 0 2 4 +
      triangle 1 4 0 2 3 +
      triangle 2 3 0 1 4 +
      triangle 2 4 0 1 3 +
      triangle 3 4 0 1 2
  rw [eq,independentSum_add,bare,even,add_zero]


namespace Route

def append {a b c : Nat} : Route a b → Route b c → Route a c
  | .nil _, r => r
  | .cons e p, r => .cons e (append p r)

theorem good_append {a b c : Nat} (p : Route a b) (q : Route b c) {C : Arc → Prop}
    (hp : p.Good C) (hq : q.Good C) : (p.append q).Good C := by
  induction p with
  | nil => exact hq
  | cons e t ih => exact ⟨hp.1,ih q hp.2 hq⟩

end Route

def InSupport (s : Nat → Prop) (e : Arc) : Prop :=
  s e.source ∧ s e.target

abbrev pointSet {m : Nat} (B : Finset (Fin m)) (i : Nat) : Prop :=
  ∃ x ∈ B, (x : Nat) = i

theorem edge_page {m : Nat} {G : SimpleGraph (Fin m)} {a b : Nat → Nat → Prop}
    (pages : ∀ i j : Fin m, G.Adj i j ↔ a i.val j.val ∨ b i.val j.val)
    {x y : Fin m} (edge : G.Adj x y) :
    ∃ c, OnPage a b ⟨x.val,y.val,c⟩ := by
  have sorted : a (min x.val y.val) (max x.val y.val) ∨
      b (min x.val y.val) (max x.val y.val) := by
    by_cases forward : x.val ≤ y.val
    · simpa [min_def,max_def,forward] using (pages x y).mp edge
    · simpa [min_def,max_def,forward] using (pages y x).mp (G.symm edge)
  exact sorted.elim (fun h => ⟨0,Or.inl ⟨rfl,h⟩⟩) (fun h => ⟨1,Or.inr ⟨rfl,h⟩⟩)

theorem route_from_walk {m : Nat} {G : SimpleGraph (Fin m)} {a b : Nat → Nat → Prop}
    (pages : ∀ i j : Fin m, G.Adj i j ↔ a i.val j.val ∨ b i.val j.val)
    {B : Finset (Fin m)} {x y : Fin m} (w : InWalk G B x y) :
    ∃ r : Route x.val y.val, r.Good (fun e => OnPage a b e ∧ InSupport (pointSet B) e) := by
  induction w with
  | refl => exact ⟨.nil _,trivial⟩
  | @tail i j prior edge member ih =>
    obtain ⟨headRoute,good⟩ := ih
    obtain ⟨page,valid⟩ := edge_page pages edge
    let e : Arc := ⟨i.val,j.val,page⟩
    have before : i ∈ B := by cases prior with
      | refl hm => exact hm
      | tail _ _ hm => exact hm
    have one : (.cons e (.nil _) : Route i.val j.val).Good
        (fun e => OnPage a b e ∧ InSupport (pointSet B) e) :=
      ⟨⟨valid,⟨⟨i,before,rfl⟩,⟨j,member,rfl⟩⟩⟩,trivial⟩
    exact ⟨headRoute.append (.cons e (.nil _)),headRoute.good_append _ good one⟩

/-- A book with two pages has no K5 minor. The argument uses only parity
of interlaced endpoints, including for graphs whose two pages are given
as directed relations. The forward orientation alone is used. -/
theorem twoPageSound : TwoPageSound := by
  classical
  intro m G a b pages left right minor
  obtain ⟨B,nonempty,disjoint,connected,adjacent⟩ := minor
  let rep (i : Fin 5) := Classical.choose (nonempty i)
  have mem (i : Fin 5) : rep i ∈ B i := Classical.choose_spec (nonempty i)
  have separatePoints {i j : Fin 5} (ne : i ≠ j) {x y : Nat}
      (h : pointSet (B i) x) (k : pointSet (B j) y) : x ≠ y := by
    rintro rfl
    obtain ⟨u,um,eq⟩ := h
    obtain ⟨v,vm,eq'⟩ := k
    have same : u = v := Fin.ext (eq.trans eq'.symm)
    exact Finset.disjoint_left.mp (disjoint i j ne) um (same ▸ vm)
  let x (i : Fin 5) := (rep i).val
  let both (i j : Fin 5) (k : Nat) := pointSet (B i) k ∨ pointSet (B j) k
  have injective : Function.Injective x := by
    intro i j eq
    by_contra ne
    exact separatePoints ne (⟨rep i,mem i,rfl⟩ : pointSet (B i) (x i))
      (⟨rep j,mem j,rfl⟩ : pointSet (B j) (x j)) eq
  have existsRoute (i j : Fin 5) : ∃ p : Route (x i) (x j),
      p.Good (fun e => OnPage a b e ∧ InSupport (both i j) e) := by
    by_cases eq : i = j
    · subst j
      exact ⟨.nil _,trivial⟩
    · obtain ⟨u,um,v,vm,edge⟩ := adjacent i j eq
      obtain ⟨p,gp⟩ := route_from_walk pages (connected i _ (mem i) u um)
      obtain ⟨q,gq⟩ := route_from_walk pages (connected j v vm _ (mem j))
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
  have separated (i j k l : Fin 5) (h : Independent i j k l) :
      (r i j).Good (fun e => (r k l).Good (Separate e)) := by
    have noMeet (u v : Nat) (U : both i j u) (V : both k l v) : u ≠ v := by
      rcases U with U | U <;> rcases V with V | V
      · exact separatePoints h.1 U V
      · exact separatePoints h.2.1 U V
      · exact separatePoints h.2.2.1 U V
      · exact separatePoints h.2.2.2 U V
    apply (r i j).good_imp ?_ (good i j)
    intro e E
    apply (r k l).good_imp ?_ (good k l)
    intro f F
    exact ⟨noMeet _ _ E.2.1 F.2.1,noMeet _ _ E.2.1 F.2.2,
      noMeet _ _ E.2.2 F.2.1,noMeet _ _ E.2.2 F.2.2⟩
  have legal (i j : Fin 5) : (r i j).Good (OnPage a b) :=
    (r i j).good_imp (fun _ h => h.1) (good i j)
  have even := independentSum_zero (fun i j k l => crosses (r i j) (r k l)) (fun i j k l h =>
    crosses_of_pages left right _ _ (legal i j) (legal k l) (separated i j k l h))
  have odd := route_crossings_odd x injective r separated
  exact (by decide : (0 : Parity) ≠ 1) (even.symm.trans odd)

#print axioms twoPageSound

end K5Audit.Local.TwoPageParity
