import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find

namespace K5Audit

/-- Linear-order fragment of the path-outerplanarity verifier of
Feuilloley et al., arXiv:2005.05863, Algorithm 1. -/
structure PathChecks (n : Nat) (adj : Nat → Nat → Prop) (interval : Nat → Nat × Nat) : Prop where
  symmetric : ∀ ⦃u v⦄, adj u v → adj v u
  endpoints : ∀ ⦃u v⦄, adj u v → 0 < u ∧ u ≤ n ∧ 0 < v ∧ v ≤ n
  spine : ∀ u, 0 < u → u < n → adj u (u+1)
  contains : ∀ ⦃u v⦄, adj u v → (interval u).1 ≤ v ∧ v ≤ (interval u).2
  rightConsecutive : ∀ u v w, u < v → v < w → adj u v → adj u w →
    (∀ a, v < a → a < w → ¬ adj u a) → interval v = (u,w)
  leftConsecutive : ∀ u v w, u < v → v < w → adj w u → adj w v →
    (∀ a, u < a → a < v → ¬ adj w a) → interval v = (u,w)
  mutualExtreme : ∀ u v, u < v → adj u v →
    (∀ a, adj u a → a ≤ v) → (∀ a, adj v a → u ≤ a) → interval u = interval v

def Crossing (adj : Nat → Nat → Prop) (x y z t : Nat) : Prop :=
  x < y ∧ y < z ∧ z < t ∧ adj x z ∧ adj y t

theorem PathChecks.noCrossings {n : Nat} {adj : Nat → Nat → Prop} {I : Nat → Nat × Nat}
    (P : PathChecks n adj I) : ∀ x y z t, ¬ Crossing adj x y z t := by
  classical
  intro x₀ y₀ z₀ t₀ witness
  have someGap : ∃ k, ∃ x y z t, Crossing adj x y z t ∧ z-y = k :=
    ⟨z₀-y₀,x₀,y₀,z₀,t₀,witness,rfl⟩
  let gap := Nat.find someGap
  obtain ⟨x₁,y₁,z₁,t₁,c₁,g₁⟩ := Nat.find_spec someGap
  have someSpan : ∃ k, ∃ x y z t, Crossing adj x y z t ∧ z-y = gap ∧ t-x = k :=
    ⟨t₁-x₁,x₁,y₁,z₁,t₁,c₁,g₁,rfl⟩
  obtain ⟨x,y,z,t,c,g,span⟩ := Nat.find_spec someSpan
  have bestGap (a b c d : Nat) (e : Crossing adj a b c d) : z-y ≤ c-b := by
    rw [g]
    exact Nat.find_min' someGap ⟨a,b,c,d,e,rfl⟩
  have bestSpan (a b c d : Nat) (e : Crossing adj a b c d) (same : c-b = z-y) : t-x ≤ d-a := by
    rw [span]
    exact Nat.find_min' someSpan ⟨a,b,c,d,e,same.trans g,rfl⟩
  obtain ⟨xy,yz,zt,xz,yt⟩ := c
  have tightly (a b : Nat) (ya : y < a) (az : a < z) (e : adj a b) : y ≤ b ∧ b ≤ z := by
    constructor
    · by_contra! h
      have impossible := bestGap b y a t ⟨h,ya,by omega,P.symmetric e,yt⟩
      omega
    · by_contra! h
      have impossible := bestGap x a z b ⟨by omega,az,h,xz,e⟩
      omega
  have middleClear (a b c d : Nat) (lo : y ≤ a) (hi : d ≤ z) : ¬ Crossing adj a b c d := by
    intro e
    have minimum := bestGap a b c d e
    obtain ⟨h₁,h₂,h₃,_,_⟩ := e
    omega
  have rightN (u : Nat) (lo : 0 < u) (hi : u < n) :
      ∃ v, u < v ∧ adj u v ∧ ∀ w, adj u w → w ≤ v := by
    let ns := (Finset.range (n+1)).filter (fun v => u < v ∧ adj u v)
    have nonempty : ns.Nonempty := ⟨u+1,by simp [ns,P.spine u lo hi]; omega⟩
    let v := ns.max' nonempty
    have hv : v ∈ ns := Finset.max'_mem ns nonempty
    have h := (Finset.mem_filter.mp hv).2
    refine ⟨v,h.1,h.2,?_⟩
    intro w e
    by_cases hw : u < w
    · have wmem : w ∈ ns := by
        have lim := (P.endpoints e).2.2.2
        simp [ns,hw,e]; omega
      exact ns.le_max' w wmem
    · omega
  let right := (Finset.range (n+1)).filter (fun a => y < a ∧ a < t ∧ adj y a)
  let left := (Finset.range (n+1)).filter (fun a => x < a ∧ a < z ∧ adj z a)
  have yn := (P.endpoints yt).1
  have zn := (P.endpoints xz).2.2.2
  have rstep := P.spine y yn (by omega)
  have lstep := P.spine (z-1) (by omega) (by omega)
  have rin : y+1 ∈ right := by simp [right,rstep]; omega
  have lin : z-1 ∈ left := by
    have edge : adj z (z-1) := by
      have eq : z-1+1 = z := by omega
      exact P.symmetric (eq ▸ lstep)
    simp [left,edge]
    omega
  let r := right.max' ⟨_,rin⟩
  let l := left.min' ⟨_,lin⟩
  have re : y < r ∧ r < t ∧ adj y r := (Finset.mem_filter.mp (right.max'_mem ⟨_,rin⟩)).2
  have le : x < l ∧ l < z ∧ adj z l := (Finset.mem_filter.mp (left.min'_mem ⟨_,lin⟩)).2
  have rMax (a : Nat) (lo : y < a) (hi : a < t) (e : adj y a) : a ≤ r := by
    apply right.le_max'
    have limit := (P.endpoints e).2.2.2
    simp [right,lo,hi,e]
    omega
  have lMin (a : Nat) (lo : x < a) (hi : a < z) (e : adj z a) : l ≤ a := by
    apply left.min'_le
    have limit := (P.endpoints e).2.2.2
    simp [left,lo,hi,e]
    omega
  have rI : I r = (y,t) :=
    P.rightConsecutive y r t re.1 re.2.1 re.2.2 yt (fun a ra at' e => by
      have := rMax a (by omega) at' e
      omega)
  have lI : I l = (x,z) :=
    P.leftConsecutive x l z le.1 le.2.1 (P.symmetric xz) le.2.2 (fun a xa al e => by
      have := lMin a xa (by omega) e
      omega)
  have rInside : r < z := by
    by_contra! hz
    by_cases eq : r = z
    · have := (P.contains (P.symmetric xz)).1
      rw [← eq,rI] at this
      simp at this
      omega
    · have m := bestSpan x y z r ⟨xy,yz,by omega,xz,re.2.2⟩ rfl
      omega
  have lInside : y < l := by
    by_contra! hy
    by_cases eq : l = y
    · have := (P.contains yt).2
      rw [← eq,lI] at this
      simp at this
      omega
    · have m := bestSpan l y z t ⟨by omega,yz,zt,P.symmetric le.2.2,yt⟩ rfl
      omega
  have rBefore : r < l := by
    by_contra! h
    by_cases eq : r = l
    · rw [eq,lI] at rI
      have := congrArg Prod.fst rI
      simp at this
      omega
    · exact middleClear y l r z le_rfl le_rfl ⟨lInside,by omega,rInside,re.2.2,P.symmetric le.2.2⟩
  let inaccessible (q : Nat) :=
    ∀ a b, y ≤ a → a < q → q < b → b ≤ l → ¬ adj a b
  have initial : inaccessible r := by
    intro a b ya ar rb bl edge
    by_cases eq : a = y
    · subst a
      have := rMax b (by omega) (by omega) edge
      omega
    · exact middleClear y a r b le_rfl (by omega) ⟨by omega,ar,rb,re.2.2,edge⟩
  have advance (q : Nat) (rq : r ≤ q) (ql : q < l) (inv : inaccessible q) :
      ∃ v, q < v ∧ v ≤ l ∧ inaccessible v ∧ I q = I v := by
    obtain ⟨v,qv,edge,max⟩ := rightN q (by omega) (by omega)
    have bound := (tightly q v (by omega) (by omega) edge).2
    have vl : v ≤ l := by
      by_contra! bad
      by_cases eq : v = z
      · have := lMin q (by omega) (by omega) (P.symmetric (eq ▸ edge))
        omega
      · exact middleClear q l v z (by omega) le_rfl
          ⟨ql,bad,by omega,edge,P.symmetric le.2.2⟩
    refine ⟨v,qv,vl,?_,P.mutualExtreme q v qv edge max ?_⟩
    · intro a b ya av vb bl ab
      rcases lt_trichotomy a q with aq | eq | qa
      · exact inv a b ya aq (by omega) bl ab
      · subst a
        have := max b ab
        omega
      · exact middleClear q a v b (by omega) (by omega) ⟨qa,av,vb,edge,ab⟩
    · intro a va
      by_contra! aq
      have ya := (tightly v a (by omega) (by omega) va).1
      exact inv a v ya aq qv vl (P.symmetric va)
  have all : ∀ k q, l-q ≤ k → r ≤ q → q ≤ l → inaccessible q → I q = I l := by
    intro k
    induction k with
    | zero =>
      intro q measure rq ql inv
      have eq : q = l := by omega
      simp [eq]
    | succ k ih =>
      intro q measure rq ql inv
      by_cases eq : q = l
      · simp [eq]
      · obtain ⟨v,qv,vl,next,same⟩ := advance q rq (by omega) inv
        exact same.trans (ih v (by omega) (by omega) vl next)
  have equal := all (l-r) r le_rfl le_rfl (by omega) initial
  rw [rI,lI] at equal
  have := congrArg Prod.fst equal
  simp at this
  omega

#print axioms PathChecks.noCrossings
end K5Audit
