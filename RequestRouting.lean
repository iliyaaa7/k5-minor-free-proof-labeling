import K5Core
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

namespace K5Audit

/-- Child-provider incidences for the initial paths and the two possible
inherited routes. Each mask answers whether the associated route uses the
virtual edge supplied by that child. -/
structure RequestTree (T : Type) where
  parent : T → T
  depth : T → Nat
  kind : T → Kind
  link : T → Bool
  initial : T → Bool
  left : T → Bool
  right : T → Bool
  depths : ∀ t, depth t ≠ 0 → depth (parent t) + 1 = depth t
  noPlanarLink : ∀ t, depth t ≠ 0 → link t = true → kind (parent t) = .planar → kind t ≠ .planar
  split : ∀ t, kind (parent t) = .wagner → left t = true → right t = false

namespace RequestTree
variable {T : Type} (R : RequestTree T)

def forwarded (t : T) (xs : List T) : List T :=
  match R.kind (R.parent t) with
  | .planar => if R.left t then xs else []
  | .wagner =>
    let half := (xs.length + 1) / 2
    (if R.left t then xs.take half else []) ++ (if R.right t then xs.drop half else [])

def seed (t : T) : List T :=
  if R.initial t && decide (R.depth (R.parent t) ≠ 0) then [R.parent t] else []

def requests (t : T) : List T :=
  if _h : R.depth t = 0 then []
  else if R.link t then R.seed t ++ R.forwarded t (requests (R.parent t)) else []
termination_by R.depth t
decreasing_by have := R.depths t _h; omega

private theorem forwarded_sublist (t : T) (xs : List T) :
    List.Sublist (R.forwarded t xs) xs := by
  cases mode : R.kind (R.parent t) with
  | planar =>
    by_cases left : R.left t = true
    · simp [forwarded,mode,left]
    · simp [forwarded,mode,left]
  | wagner =>
    by_cases left : R.left t = true
    · simpa [forwarded,mode,left,R.split t mode left] using List.take_sublist (i := (xs.length+1)/2) (l := xs)
    · by_cases right : R.right t = true
      · simpa [forwarded,mode,left,right] using List.drop_sublist (i := (xs.length+1)/2) (l := xs)
      · simp [forwarded,mode,left,right]

private theorem forwarded_planar (t : T) (xs : List T) :
    (R.forwarded t xs).length ≤ xs.length :=
  (R.forwarded_sublist t xs).length_le

private theorem forwarded_wagner (t : T) (xs : List T)
    (mode : R.kind (R.parent t) = .wagner) :
    (R.forwarded t xs).length ≤ (xs.length + 1) / 2 := by
  by_cases left : R.left t = true
  · simp [forwarded,mode,left,R.split t mode left]
  · by_cases right : R.right t = true
    · simp [forwarded,mode,left,right]
      omega
    · simp [forwarded,mode,left,right]

private theorem seed_shape (t : T) : R.seed t = [] ∨ R.seed t = [R.parent t] := by
  unfold seed
  split <;> simp

private theorem seed_limit (t : T) : (R.seed t).length ≤ 1 := by
  rcases R.seed_shape t with empty | singleton
  · simp [empty]
  · simp [singleton]

theorem requests_valid (t : T) :
    (R.requests t).Nodup ∧ ∀ s ∈ R.requests t, R.depth s < R.depth t := by
  have aux : ∀ k (t : T), R.depth t ≤ k →
      (R.requests t).Nodup ∧ ∀ s ∈ R.requests t, R.depth s < R.depth t := by
    intro k
    induction k with
    | zero =>
      intro t bound
      have zero : R.depth t = 0 := by omega
      rw [requests, dif_pos zero]
      simp
    | succ k ih =>
      intro t bound
      by_cases zero : R.depth t = 0
      · rw [requests, dif_pos zero]
        simp
      · have d := R.depths t zero
        have prev := ih (R.parent t) (by omega)
        rw [requests,dif_neg zero]
        cases link : R.link t
        · simp
        · simp only [link, ↓reduceIte]
          let inherited := R.forwarded t (R.requests (R.parent t))
          have sub := R.forwarded_sublist t (R.requests (R.parent t))
          have older : ∀ s ∈ inherited, R.depth s < R.depth (R.parent t) :=
            fun s hs => prev.2 s (sub.subset hs)
          have distinct := prev.1.sublist sub
          change (R.seed t ++ inherited).Nodup ∧ _
          rcases R.seed_shape t with empty | singleton
          · rw [empty,List.nil_append]
            exact ⟨distinct,fun s hs => by have := older s hs; omega⟩
          · rw [singleton,List.singleton_append]
            refine ⟨List.nodup_cons.mpr ⟨fun h => (Nat.lt_irrefl _ (older _ h)),distinct⟩,?_⟩
            intro s hs
            rcases List.mem_cons.mp hs with rfl | earlier
            · omega
            · have := older s earlier
              omega
  exact aux (R.depth t) t (Nat.le_refl _)

theorem request_nonroot {s t : T} (active : s ∈ R.requests t) : R.depth s ≠ 0 := by
  by_cases zero : R.depth t = 0
  · simp [requests,zero] at active
  · rw [requests,dif_neg zero] at active
    by_cases link : R.link t = true
    · simp only [link, ↓reduceIte,List.mem_append] at active
      rcases active with initial | inherited
      · unfold seed at initial
        split at initial
        · next h =>
          obtain rfl : s = R.parent t := by simpa using initial
          simpa using (Bool.and_eq_true_iff.mp h).2
        · simpa using initial
      · exact request_nonroot ((R.forwarded_sublist t (R.requests (R.parent t))).subset inherited)
    · simp [link] at active
termination_by R.depth t
decreasing_by have := R.depths t zero; omega

theorem requests_bound (t : T) : (R.requests t).length ≤ cap (R.kind t) := by
  have aux : ∀ k (t : T), R.depth t ≤ k → (R.requests t).length ≤ cap (R.kind t) := by
    intro k
    induction k with
    | zero =>
      intro t ht
      rw [requests,dif_pos (show R.depth t = 0 by omega)]
      simp
    | succ k ih =>
      intro t ht
      by_cases zero : R.depth t = 0
      · rw [requests,dif_pos zero]
        simp
      · have dep := R.depths t zero
        have prev := ih (R.parent t) (by omega)
        apply congestion_step (R.kind (R.parent t)) (R.kind t)
          (R.requests (R.parent t)).length _ (R.link t) prev
        · intro no
          rw [requests,dif_neg zero,no]
          rfl
        · exact R.noPlanarLink t zero
        · intro link _
          rw [requests,dif_neg zero,link]
          have forwarded := R.forwarded_planar t (R.requests (R.parent t))
          have seed := R.seed_limit t
          simp only [Bool.true_eq,↓reduceIte,List.length_append]
          omega
        · intro link mode
          rw [requests,dif_neg zero,link]
          have forwarded := R.forwarded_wagner t (R.requests (R.parent t)) mode
          have seed := R.seed_limit t
          simp only [Bool.true_eq,↓reduceIte,List.length_append]
          omega
  exact aux (R.depth t) t (Nat.le_refl _)

theorem holds_at_most_six {V : Type} (home root : V → T) (held : V → List T)
    (coverage : ∀ v, List.Sublist (held v) (root v :: home v :: R.requests (home v))) (v : V) :
    (held v).length ≤ 6 := by
  have len := (coverage v).length_le
  have requests := R.requests_bound (home v)
  cases mode : R.kind (home v) <;> simp [mode,cap] at requests <;> simp at len <;> omega

theorem holder_cardinality {V : Type} (home root : V → T) (held : V → List T)
    (nodup : ∀ v, (held v).Nodup)
    (coverage : ∀ v t, t ∈ held v → t = root v ∨ t = home v ∨ t ∈ R.requests (home v))
    (v : V) : (held v).length ≤ 6 := by
  classical
  let allowed := root v :: home v :: R.requests (home v)
  have incl : (held v).toFinset ⊆ allowed.toFinset := by
    intro t ht
    simpa [allowed] using coverage v t (List.mem_toFinset.mp ht)
  have size := (Finset.card_le_card incl).trans (List.toFinset_card_le allowed)
  rw [List.toFinset_card_of_nodup (nodup v)] at size
  have req := R.requests_bound (home v)
  cases mode : R.kind (home v) <;> simp [mode,cap] at req <;>
    simp [allowed] at size <;> omega

#print axioms holder_cardinality
#print axioms requests_valid
#print axioms requests_bound
end RequestTree
end K5Audit
