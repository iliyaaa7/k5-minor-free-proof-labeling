import OuterplanarCore
import Verifier
import RecordSoundness

namespace K5Audit.Local
open Target

/-- Interval for a path position and the actual least and greatest adjacent positions.
Extrema are transmitted so both ends can recognize an edge that is extreme at both ends. -/
structure PathLabel where
  lower : Nat
  upper : Nat
  least : Nat
  greatest : Nat
  deriving DecidableEq

def PathLabel.interval (c : PathLabel) : Nat × Nat := (c.lower,c.upper)

def encodePathLabel (c : PathLabel) : Bits :=
  [c.lower,c.upper,c.least,c.greatest].flatMap Codec.encode

def decodePathLabel (bits : Bits) : Option PathLabel := do
  let (l,bs) ← Codec.parse bits
  let (r,bs) ← Codec.parse bs
  let (a,bs) ← Codec.parse bs
  let (b,bs) ← Codec.parse bs
  if bs.isEmpty then some ⟨l,r,a,b⟩ else none

theorem pathLabel_decode_encode (c : PathLabel) : decodePathLabel (encodePathLabel c) = some c := by
  rcases c with ⟨l,r,a,b⟩
  have final : Codec.parse (Codec.encode b) = some (b,[]) := by simpa using Codec.parse_encode b []
  simp [decodePathLabel,encodePathLabel,List.flatMap_cons,List.append_assoc,Codec.parse_encode,
    bind,Option.bind,final]

def follows (neighbors : List (Nat × PathLabel)) (a b : Nat) : Bool :=
  a < b && !(neighbors.any (fun p => a < p.1 && p.1 < b))

def pathVertexCheck (n x : Nat) (own : PathLabel) (neighbors : List (Nat × PathLabel)) : Bool :=
  let has := fun i => neighbors.any (fun p => p.1 == i)
  decide (0 < x ∧ x ≤ n ∧ own.lower < x ∧ x < own.upper) &&
  (x == 1 || has (x-1)) && (x == n || has (x+1)) &&
  (neighbors.isEmpty || (has own.least && has own.greatest)) &&
  neighbors.all (fun a =>
    decide (0 < a.1 ∧ a.1 ≤ n ∧ own.lower ≤ a.1 ∧ a.1 ≤ own.upper ∧
      own.least ≤ a.1 ∧ a.1 ≤ own.greatest) &&
    (!(x < a.1 && a.1 == own.greatest && x == a.2.least) ||
      decide (own.interval = a.2.interval)) &&
    neighbors.all (fun b =>
      (!(x < a.1 && follows neighbors a.1 b.1) ||
        decide (a.2.interval = (x,b.1))) &&
      (!(b.1 < x && follows neighbors a.1 b.1) ||
        decide (b.2.interval = (a.1,x)))))

/-- The wrapper for the expanded path, which ultimately receives positions of
copies in the unfolded tree, together with the per-copy certificate. -/
def pathOuterplanarVerifier : PlanarVerifier := fun n x own input =>
  (do
    let label ← decodePathLabel own
    let neighbors ← input.mapM (fun (p : Nat × Bits) =>
      (decodePathLabel p.2).map (fun c => (p.1,c)))
    return pathVertexCheck n x label neighbors).getD false

theorem pathVertexCheck_sound {n : Nat} {adj : Nat → Nat → Prop} (d : Nat → PathLabel)
    (symm : ∀ ⦃u v⦄, adj u v → adj v u)
    (domain : ∀ ⦃u v⦄, adj u v → 0 < u ∧ u ≤ n)
    (view : Nat → List (Nat × PathLabel))
    (exact : ∀ u v c, (v,c) ∈ view u ↔ adj u v ∧ c = d v)
    (accept : ∀ u, 0 < u → u ≤ n → pathVertexCheck n u (d u) (view u) = true) :
    PathChecks n adj (fun u => (d u).interval) := by
  have facts (u : Nat) (lo : 0 < u) (hi : u ≤ n) := accept u lo hi
  have neigh (u v : Nat) (e : adj u v) :=
    (exact u v (d v)).mpr ⟨e,rfl⟩
  have has_to_edge (u j : Nat) (test : (view u).any (fun p => p.1 == j) = true) : adj u j := by
    obtain ⟨⟨a,c⟩,hm,eq⟩ := List.any_eq_true.mp test
    have e : a = j := by simpa using eq
    exact e ▸ ((exact u a c).mp hm).1
  have adjacencyRule (u v : Nat) (e : adj u v) :
      (d u).lower ≤ v ∧ v ≤ (d u).upper ∧
      (d u).least ≤ v ∧ v ≤ (d u).greatest := by
    have ok := facts u (domain e).1 (domain e).2
    simp only [pathVertexCheck,Bool.and_eq_true_iff] at ok
    have hv := List.all_eq_true.mp ok.2 _ (neigh u v e)
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at hv
    exact hv.1.1.2.2
  have actualExtrema (u v : Nat) (e : adj u v) :
      adj u (d u).least ∧ adj u (d u).greatest := by
    have ok := facts u (domain e).1 (domain e).2
    simp only [pathVertexCheck,Bool.and_eq_true_iff] at ok
    have disj := Bool.or_eq_true_iff.mp ok.1.2
    rcases disj with empty | both
    · have h := neigh u v e
      have empty' : view u = [] := by simpa using empty
      simp [empty'] at h
    · obtain ⟨least,greatest⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨has_to_edge u _ least,has_to_edge u _ greatest⟩
  have noBetween (u a b : Nat) (lt : a < b)
      (avoid : ∀ z, a < z → z < b → ¬ adj u z) : follows (view u) a b = true := by
    unfold follows
    simp only [Bool.and_eq_true_iff,decide_eq_true_eq,Bool.not_eq_true',List.any_eq_false]
    refine ⟨lt,?_⟩
    rintro ⟨z,l⟩ hm
    have e := ((exact u z l).mp hm).1
    have bad : ¬ (a < z ∧ z < b) := fun h => avoid z h.1 h.2 e
    simpa [Bool.and_eq_true_iff] using bad
  refine ⟨@symm,fun {_ _} e => ⟨(domain e).1,(domain e).2,(domain (symm e)).1,(domain (symm e)).2⟩,
    ?_,?_,?_,?_,?_⟩
  · intro u lo hi
    have check := facts u lo (by omega)
    simp only [pathVertexCheck,Bool.and_eq_true_iff,Bool.or_eq_true_iff,beq_iff_eq] at check
    exact has_to_edge u _ (check.1.1.2.resolve_left (by omega))
  · intro u v e
    have h := adjacencyRule u v e
    exact ⟨h.1,h.2.1⟩
  · intro u v w uv vw ev ew gap
    have check := facts u (domain ev).1 (domain ev).2
    simp only [pathVertexCheck,Bool.and_eq_true_iff] at check
    have a := List.all_eq_true.mp check.2 _ (neigh u v ev)
    have b := List.all_eq_true.mp (Bool.and_eq_true_iff.mp a).2 _ (neigh u w ew)
    have h := (Bool.and_eq_true_iff.mp b).1
    have consecutive := noBetween u v w vw gap
    simpa [uv,consecutive] using h
  · intro u v w uv vw eu ev gap
    have check := facts w (domain ev).1 (domain ev).2
    simp only [pathVertexCheck,Bool.and_eq_true_iff] at check
    have a := List.all_eq_true.mp check.2 _ (neigh w u eu)
    have b := List.all_eq_true.mp (Bool.and_eq_true_iff.mp a).2 _ (neigh w v ev)
    have h := (Bool.and_eq_true_iff.mp b).2
    have consecutive := noBetween w u v uv gap
    simpa [vw,consecutive] using h
  · intro u v lt e maximal minimal
    have upper : v = (d u).greatest :=
      Nat.le_antisymm (adjacencyRule u v e).2.2.2 (maximal _ (actualExtrema u v e).2)
    have lower : u = (d v).least :=
      Nat.le_antisymm (minimal _ (actualExtrema v u (symm e)).1) (adjacencyRule v u (symm e)).2.2.1
    have check := facts u (domain e).1 (domain e).2
    simp only [pathVertexCheck,Bool.and_eq_true_iff] at check
    have a := List.all_eq_true.mp check.2 _ (neigh u v e)
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).2
    simpa [lt,← upper,← lower] using ok

theorem pathOuterplanarVerifier_noCrossings {n : Nat} {adj : Nat → Nat → Prop}
    (symm : ∀ ⦃u v⦄, adj u v → adj v u)
    (domain : ∀ ⦃u v⦄, adj u v → 0 < u ∧ u ≤ n)
    (label : Nat → Bits) (view : Nat → List (Nat × Bits))
    (exact : ∀ u v l, (v,l) ∈ view u ↔ adj u v ∧ l = label v)
    (accept : ∀ u, 0 < u → u ≤ n → pathOuterplanarVerifier n u (label u) (view u) = true) :
    ∀ x y z t, ¬ Crossing adj x y z t := by
  classical
  let data u := (decodePathLabel (label u)).getD ⟨0,0,0,0⟩
  let decode := fun p : Nat × Bits => (decodePathLabel p.2).map (fun c => (p.1,c))
  let localView u := ((view u).mapM decode).getD []
  have parsed (u : Nat) (lo : 0 < u) (hi : u ≤ n) :
      decodePathLabel (label u) = some (data u) ∧
        (view u).mapM decode = some (localView u) ∧
        pathVertexCheck n u (data u) (localView u) = true := by
    have check := accept u lo hi
    change ((decodePathLabel (label u)).bind fun d =>
      ((view u).mapM decode).bind fun ns => some (pathVertexCheck n u d ns)).getD false = true at check
    cases own : decodePathLabel (label u) with
    | none => simp [own,Option.bind] at check
    | some d =>
      cases ns : (view u).mapM decode with
      | none => simp [own,ns,Option.bind] at check
      | some neighbors => simpa [own,ns,data,localView,Option.bind] using check
  have exactData (u v : Nat) (c : PathLabel) :
      (v,c) ∈ localView u ↔ adj u v ∧ c = data v := by
    by_cases inRange : 0 < u ∧ u ≤ n
    · have h := (parsed u inRange.1 inRange.2).2.1
      rw [mapM_members _ _ _ h]
      constructor
      · rintro ⟨⟨w,code⟩,mem,result⟩
        obtain ⟨edge,rfl⟩ := (exact u w code).mp mem
        have du := domain (symm edge)
        have cert := (parsed w du.1 du.2).1
        have both : (w,data w) = (v,c) := Option.some.inj
          (by simpa [decode,cert] using result)
        obtain rfl : w = v := congrArg Prod.fst both
        exact ⟨edge,(congrArg Prod.snd both).symm⟩
      · rintro ⟨edge,rfl⟩
        have range := domain (symm edge)
        exact ⟨(v,label v),(exact u v _).mpr ⟨edge,rfl⟩, by
          simp [decode,(parsed v range.1 range.2).1]⟩
    · have empty : view u = [] := by
        cases hv : view u with
        | nil => rfl
        | cons first tail =>
          have mem : first ∈ view u := by simp [hv]
          exact (inRange (domain ((exact u first.1 first.2).mp mem).1)).elim
      have impossible : ¬ adj u v := fun e => inRange (domain e)
      simp [localView,empty,impossible]
  exact (pathVertexCheck_sound data @symm @domain localView exactData
    (fun u lo hi => (parsed u lo hi).2.2)).noCrossings

#print axioms pathOuterplanarVerifier_noCrossings
#print axioms pathVertexCheck_sound
end K5Audit.Local
