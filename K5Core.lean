import Lean

/-
Ravesh–Tavakoli manuscript (2 Dec 2026): partial formalization.
Checked with Lean 4.19.0. Hypotheses describe the scope of each lemma.
It is not a formal proof of the main PLS theorem.
-/
namespace K5Audit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

section Congestion

inductive Kind where
  | planar | wagner
  deriving DecidableEq

def cap : Kind → Nat
  | .planar => 3
  | .wagner => 4

-- Arithmetic part of the Constant congestion lemma.
theorem congestion_step (p c : Kind) (q q' : Nat) (link : Bool)
    (hp : q ≤ cap p)
    (hreset : link = false → q' = 0)
    (hnopp : link = true → p = .planar → c ≠ .planar)
    (hP : link = true → p = .planar → q' ≤ q + 1)
    (hV : link = true → p = .wagner → q' ≤ 1 + (q + 1) / 2) :
    q' ≤ cap c := by
  cases link with
  | false =>
    have hz := hreset rfl
    cases c <;> simp [cap, hz]
  | true =>
    cases p with
    | planar =>
      have h := hP rfl rfl
      have hc := hnopp rfl rfl
      cases c with
      | planar => exact (hc rfl).elim
      | wagner => simp [cap] at hp ⊢; omega
    | wagner =>
      have h := hV rfl rfl
      cases c <;> simp [cap] at hp ⊢ <;> omega

-- A root-to-node chain, with the actual routing inequalities assumed.
-- Universal path length, not just a bounded numerical experiment.
theorem congestion_chain (kind : Nat → Kind) (q : Nat → Nat)
    (link : Nat → Bool) (hroot : q 0 = 0)
    (hreset : ∀ i, link i = false → q (i+1) = 0)
    (hnopp : ∀ i, link i = true → kind i = .planar → kind (i+1) ≠ .planar)
    (hP : ∀ i, link i = true → kind i = .planar → q (i+1) ≤ q i + 1)
    (hV : ∀ i, link i = true → kind i = .wagner → q (i+1) ≤ 1 + (q i + 1)/2) :
    ∀ i, q i ≤ cap (kind i) := by
  intro i
  induction i with
  | zero => rw [hroot]; exact Nat.zero_le _
  | succ i ih =>
    exact congestion_step (kind i) (kind (i+1)) (q i) (q (i+1)) (link i)
      ih (hreset i) (hnopp i) (hP i) (hV i)

theorem five_carriers (k : Kind) (q count : Nat)
    (hq : q ≤ cap k) (hc : count ≤ q + 1) : count ≤ 5 := by
  cases k <;> simp [cap] at hq <;> omega

end Congestion

section Wagner

-- Concrete graph V8, using the cycle and the four opposite chords.
def wagnerAdj (x y : Fin 8) : Bool :=
  decide (((x.val + 1) % 8 = y.val) ∨ ((y.val + 1) % 8 = x.val) ∨
    ((x.val + 4) % 8 = y.val))

def routeOK (x y : Fin 8) (p : List (Fin 8)) : Bool :=
  p.head? == some x && p.getLast? == some y &&
  decide p.Nodup &&
  (p.zip (p.drop 1)).all (fun (a,b) => wagnerAdj a b &&
    !((a == x && b == y) || (a == y && b == x)))

def interiorsDisjoint (x y : Fin 8) (p q : List (Fin 8)) : Bool :=
  (p.filter (fun z => z != x && z != y)).all (fun z =>
    !(q.filter (fun w => w != x && w != y)).contains z)

def rotate (x : Fin 8) (p : List (Fin 8)) : List (Fin 8) :=
  p.map (fun z => ⟨(x.val + z.val) % 8, Nat.mod_lt _ (by decide)⟩)

def routePair (x y : Fin 8) : List (Fin 8) × List (Fin 8) :=
  if (x.val + 4) % 8 = y.val then
    (rotate x [0,1,2,3,4], rotate x [0,7,6,5,4])
  else if (x.val + 1) % 8 = y.val then
    (rotate x [0,7,6,5,1], rotate x [0,4,3,2,1])
  else
    ((rotate y [0,7,6,5,1]).reverse, (rotate y [0,4,3,2,1]).reverse)

-- 24 ordered edge orientations, checked by kernel reduction by Lean.
theorem wagner_two_routes : ∀ x y : Fin 8,
    wagnerAdj x y = true →
    routeOK x y (routePair x y).1 = true ∧
    routeOK x y (routePair x y).2 = true ∧
    interiorsDisjoint x y (routePair x y).1 (routePair x y).2 = true := by
  decide

end Wagner

section Anchoring

variable {V R : Type _}

-- R1 and R2: abstract decreasing-counter argument.
theorem counter_reaches_zero (held : V → R → Prop) (d : V → R → Nat)
    (step : ∀ v r, held v r → d v r > 0 →
      ∃ u, held u r ∧ d u r + 1 = d v r) :
    ∀ v r, held v r → ∃ u, held u r ∧ d u r = 0 := by
  have aux : ∀ n : Nat, ∀ v r, held v r → d v r ≤ n →
      ∃ u, held u r ∧ d u r = 0 := by
    intro n
    induction n with
    | zero =>
      intro v r hv hd
      exact ⟨v, hv, Nat.eq_zero_of_le_zero hd⟩
    | succ n ih =>
      intro v r hv hd
      by_cases hz : d v r = 0
      · exact ⟨v, hv, hz⟩
      · obtain ⟨u, hu, hdu⟩ := step v r hv (by omega)
        exact ih u r hu (by omega)
  intro v r hv
  exact aux (d v r) v r hv (Nat.le_refl _)

theorem unique_record (held : V → R → Prop) (d : V → R → Nat)
    (id : V → Nat) (leader : R → Nat) (home : V → R)
    (hinj : (∀ ⦃a b⦄, id a = id b → a = b))
    (step : ∀ v r, held v r → d v r > 0 →
      ∃ u, held u r ∧ d u r + 1 = d v r)
    (zero : ∀ v r, held v r → d v r = 0 → id v = leader r ∧ home v = r)
    (v w : V) (r s : R) (hr : held v r) (hs : held w s)
    (heq : leader r = leader s) : r = s := by
  obtain ⟨a, ha, hda⟩ := counter_reaches_zero held d step v r hr
  obtain ⟨b, hb, hdb⟩ := counter_reaches_zero held d step w s hs
  obtain ⟨hia, hha⟩ := zero a r ha hda
  obtain ⟨hib, hhb⟩ := zero b s hb hdb
  have hab : a = b := hinj (hia.trans (heq.trans hib.symm))
  subst b
  exact hha.symm.trans hhb

-- R2: real adjacency at zero gives the visibility of each boundary record.
theorem boundary_visible (held : V → R → Prop) (adj : V → V → Prop)
    (d : V → R → Nat) (a : V) (r : R) (v : V) (hv : held v r)
    (step : ∀ w t, held w t → d w t > 0 →
      ∃ u, held u t ∧ d u t + 1 = d w t)
    (zero : ∀ w, held w r → d w r = 0 → adj a w) :
    ∃ w, adj a w ∧ held w r := by
  obtain ⟨w, hw, hd⟩ := counter_reaches_zero held d step v r hv
  exact ⟨w, zero w hw hd, hw⟩

end Anchoring

section Decomposition

variable {V T : Type _}

-- The parent-chain portion of R3.  It does not assume running intersection.
inductive Above (parent : T → T) : T → T → Prop where
  | immediate (t : T) : Above parent (parent t) t
  | extend {a t : T} : Above parent a (parent t) → Above parent a t

def Bag (home : V → T) (adh : T → V → Prop) (t : T) (v : V) : Prop :=
  home v = t ∨ adh t v

theorem adhesion_home_depth (home : V → T) (adh : T → V → Prop)
    (parent : T → T) (depth : T → Nat)
    (h : ∀ t a, adh t a → depth (parent t) < depth t ∧
      (home a = parent t ∨ adh (parent t) a)) :
    ∀ t a, adh t a → depth (home a) < depth t ∧ Above parent (home a) t := by
  have aux : ∀ n : Nat, ∀ t a, depth t ≤ n → adh t a →
      depth (home a) < depth t ∧ Above parent (home a) t := by
    intro n
    induction n with
    | zero =>
      intro t a hn ha
      have hp := (h t a ha).1
      omega
    | succ n ih =>
      intro t a hn ha
      obtain ⟨hd, hh⟩ := h t a ha
      rcases hh with hh | hh
      · constructor
        · rw [hh]; exact hd
        · rw [hh]; exact Above.immediate t
      · obtain ⟨hless, habove⟩ := ih (parent t) a (by omega) hh
        exact ⟨Nat.lt_trans hless hd, Above.extend habove⟩
  intro t a ha
  exact aux (depth t) t a (Nat.le_refl _) ha

theorem home_adh_disjoint (home : V → T) (adh : T → V → Prop)
    (depth : T → Nat) (t : T) (a : V)
    (h : ∀ u v, adh u v → depth (home v) < depth u) :
    ¬ (home a = t ∧ adh t a) := by
  rintro ⟨he, ha⟩
  have ht := h t a ha
  rw [he] at ht
  omega

theorem exact_parent_intersection (home : V → T) (adh : T → V → Prop)
    (parent : T → T) (depth : T → Nat) (t : T) (a : V)
    (hp : depth (parent t) < depth t)
    (hR3 : ∀ u v, adh u v → Bag home adh (parent u) v)
    (hdepth : ∀ u v, adh u v → depth (home v) < depth u) :
    Bag home adh t a ∧ Bag home adh (parent t) a ↔ adh t a := by
  constructor
  · rintro ⟨ht, hpa⟩
    rcases ht with ht | ht
    · rcases hpa with he | he
      · have heq : t = parent t := ht.symm.trans he
        have hbad : depth t = depth (parent t) := congrArg depth heq
        omega
      · have hbad := hdepth (parent t) a he
        rw [ht] at hbad
        omega
    · exact ht
  · intro ha
    exact ⟨Or.inr ha, hR3 t a ha⟩

theorem edge_coverage (home : V → T) (adh : T → V → Prop)
    (u v : V)
    (h : home u = home v ∨ adh (home v) u ∨ adh (home u) v) :
    ∃ t, Bag home adh t u ∧ Bag home adh t v := by
  rcases h with h | h | h
  · exact ⟨home v, Or.inl h, Or.inl rfl⟩
  · exact ⟨home v, Or.inr h, Or.inl rfl⟩
  · exact ⟨home u, Or.inl rfl, Or.inr h⟩

-- R5(a)-(c) edge reconstruction with visibility established by R2.
def TorsoAdj (G : V → V → Prop) (home : V → T) (adh : T → V → Prop)
    (child : T → T → Prop) (t : T) (v u : V) : Prop :=
  v ≠ u ∧ Bag home adh t v ∧ Bag home adh t u ∧
  (G v u ∨ (adh t v ∧ adh t u) ∨ ∃ c, child t c ∧ adh c v ∧ adh c u)

def SimAdj (G : V → V → Prop) (home : V → T) (adh : T → V → Prop)
    (child : T → T → Prop) (visible : V → T → Prop) (t : T) (v u : V) : Prop :=
  v ≠ u ∧ ((G v u ∧ Bag home adh t u) ∨
    (adh t v ∧ adh t u) ∨ ∃ c, visible v c ∧ child t c ∧ adh c v ∧ adh c u)

theorem exact_simulated_edges (G : V → V → Prop) (home : V → T)
    (adh : T → V → Prop) (child : T → T → Prop) (visible : V → T → Prop)
    (vis : ∀ c a, adh c a → visible a c)
    (parentmem : ∀ t c a, child t c → adh c a → Bag home adh t a)
    (t : T) (v u : V) (hv : Bag home adh t v) :
    SimAdj G home adh child visible t v u ↔ TorsoAdj G home adh child t v u := by
  constructor
  · rintro ⟨hne, hcase⟩
    rcases hcase with hreal | hparent | hchild
    · exact ⟨hne, hv, hreal.2, Or.inl hreal.1⟩
    · exact ⟨hne, hv, Or.inr hparent.2, Or.inr (Or.inl hparent)⟩
    · obtain ⟨c, _, hc, hcv, hcu⟩ := hchild
      exact ⟨hne, hv, parentmem t c u hc hcu, Or.inr (Or.inr ⟨c,hc,hcv,hcu⟩)⟩
  · rintro ⟨hne, _, hu, hcase⟩
    refine ⟨hne, ?_⟩
    rcases hcase with hreal | hparent | hchild
    · exact Or.inl ⟨hreal, hu⟩
    · exact Or.inr (Or.inl hparent)
    · obtain ⟨c,hc,hcv,hcu⟩ := hchild
      exact Or.inr (Or.inr ⟨c,vis c v hcv,hc,hcv,hcu⟩)

end Decomposition

end K5Audit

#print axioms K5Audit.congestion_chain
#print axioms K5Audit.wagner_two_routes
#print axioms K5Audit.unique_record
#print axioms K5Audit.exact_parent_intersection
#print axioms K5Audit.exact_simulated_edges
