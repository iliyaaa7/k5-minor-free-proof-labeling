import TourQuotient
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace K5Audit.Local.TwoPageParity

abbrev Parity := ZMod 2

private theorem twice (q : Parity) : q + q = 0 := by
  rw [← two_mul,show (2 : Parity) = 0 by decide,zero_mul]

def before (a b : Nat) : Parity := if a < b then 1 else 0

def interlace (a b c d : Nat) : Parity :=
  (before a c + before b c) + (before a d + before b d)

private theorem complementary (x y : Nat) (ne : x ≠ y) :
    before x y + before y x = 1 := by
  by_cases lt : x < y
  · simp [before,lt,show ¬ y < x by omega]
  · simp [before,lt,show y < x by omega]

theorem interlace_symm {a b c d : Nat} (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) : interlace a b c d = interlace c d a b := by
  unfold interlace
  have four : (4 : Parity) = 0 := by decide
  linear_combination complementary a c ac + complementary a d ad +
    complementary b c bc + complementary b d bd + four
    - twice (before c a) - twice (before d a) - twice (before c b) - twice (before d b)

structure Arc where
  source : Nat
  target : Nat
  page : Parity

inductive Route : Nat → Nat → Type
  | nil (i : Nat) : Route i i
  | cons (e : Arc) {j : Nat} : Route e.target j → Route e.source j

namespace Route

def sum {a b : Nat} (f : Arc → Parity) : Route a b → Parity
  | .nil _ => 0
  | .cons e r => f e + sum f r

def Good {a b : Nat} (property : Arc → Prop) : Route a b → Prop
  | .nil _ => True
  | .cons e r => property e ∧ Good property r

theorem sum_congr {a b : Nat} (r : Route a b) {f g : Arc → Parity}
    (agree : r.Good (fun e => f e = g e)) : r.sum f = r.sum g := by
  induction r with
  | nil => rfl
  | cons e tail ih => exact congrArg₂ (· + ·) agree.1 (ih agree.2)

theorem good_imp {a b : Nat} (r : Route a b) {p q : Arc → Prop}
    (imp : ∀ e, p e → q e) (h : r.Good p) : r.Good q := by
  induction r with
  | nil => trivial
  | cons e tail ih => exact ⟨imp e h.1,ih h.2⟩

theorem good_true {a b : Nat} (r : Route a b) : r.Good (fun _ => True) := by
  induction r with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial,ih⟩

theorem good_and {a b : Nat} (r : Route a b) {p q : Arc → Prop}
    (left : r.Good p) (right : r.Good q) : r.Good (fun e => p e ∧ q e) := by
  induction r with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨left.1,right.1⟩,ih left.2 right.2⟩

theorem sum_zero {a b : Nat} (r : Route a b) : r.sum (fun _ => 0) = 0 := by
  induction r with
  | nil => rfl
  | cons e tail ih => simp [sum,ih]

theorem sum_add {a b : Nat} (r : Route a b) (f g : Arc → Parity) :
    r.sum (fun e => f e + g e) = r.sum f + r.sum g := by
  induction r with
  | nil => simp [sum]
  | cons e tail ih =>
    simp only [sum,ih]
    ring

theorem sum_mul {a b : Nat} (r : Route a b) (f : Arc → Parity) (c : Parity) :
    r.sum (fun e => c * f e) = c * r.sum f := by
  induction r with
  | nil => simp [sum]
  | cons e tail ih => simp [sum,ih,mul_add]

theorem sum_swap {a b c d : Nat} (p : Route a b) (q : Route c d) (f : Arc → Arc → Parity) :
    p.sum (fun e => q.sum (f e)) = q.sum (fun e => p.sum (fun u => f u e)) := by
  induction p with
  | nil => simp [sum,q.sum_zero]
  | cons e tail ih =>
    simp only [sum,ih,q.sum_add]

theorem sum_boundary {a b : Nat} (r : Route a b) (f : Nat → Parity) :
    r.sum (fun e => f e.source + f e.target) = f a + f b := by
  induction r with
  | nil => exact (twice _).symm
  | cons e tail ih =>
    simp only [sum,ih]
    linear_combination twice (f e.target)

theorem sum_interlace {a b c d : Nat} (r : Route c d) :
    r.sum (fun e => interlace a b e.source e.target) = interlace a b c d :=
  r.sum_boundary (fun j => before a j + before b j)

theorem sumGood {a b : Nat} (r : Route a b) (f : Arc → Parity)
    (h : r.Good (fun e => f e = 0)) : r.sum f = 0 :=
  (r.sum_congr h).trans r.sum_zero

end Route

def arcCross (e f : Arc) : Parity :=
  (1 + e.page + f.page) * interlace e.source e.target f.source f.target

def crosses {a b c d : Nat} (p : Route a b) (q : Route c d) : Parity :=
  p.sum (fun e => q.sum (arcCross e))

def weighted {a b : Nat} (p : Route a b) (c d : Nat) : Parity :=
  p.sum (fun e => e.page * interlace e.source e.target c d)

theorem weighted_triangle {a b : Nat} (p : Route a b) (c d f : Nat) :
    weighted p c d + weighted p c f + weighted p d f = 0 := by
  unfold weighted
  rw [← Route.sum_add, ← Route.sum_add]
  apply Route.sumGood
  apply Route.good_imp (p := fun _ => True)
  · intro e _
    unfold interlace
    have left := twice (e.page * (before e.source c + before e.target c))
    have center := twice (e.page * (before e.source d + before e.target d))
    have right := twice (e.page * (before e.source f + before e.target f))
    linear_combination left + center + right
  · exact p.good_true

def Separate (e f : Arc) : Prop :=
  e.source ≠ f.source ∧ e.source ≠ f.target ∧ e.target ≠ f.source ∧ e.target ≠ f.target

theorem crosses_expand {a b c d : Nat} (p : Route a b) (q : Route c d)
    (separate : p.Good (fun e => q.Good (Separate e))) :
    crosses p q = interlace a b c d + weighted p c d + weighted q a b := by
  unfold crosses arcCross
  let base (e f : Arc) := interlace e.source e.target f.source f.target
  have rew :
      p.sum (fun e => q.sum (fun f => (1+e.page+f.page) * base e f)) =
      p.sum (fun e => q.sum (base e)) +
      p.sum (fun e => e.page * q.sum (base e)) +
      p.sum (fun e => q.sum (fun f => f.page * base e f)) := by
    rw [← Route.sum_add,← Route.sum_add]
    apply Route.sum_congr
    apply Route.good_imp (p := fun _ => True)
    · intro e _
      rw [← q.sum_mul,← q.sum_add,← q.sum_add]
      apply Route.sum_congr
      apply Route.good_imp (p := fun _ => True)
      · intro f _
        ring
      · exact q.good_true
    · exact p.good_true
  have switched :
      p.sum (fun e => q.sum (fun f => f.page * base e f)) =
      p.sum (fun e => q.sum (fun f => f.page * base f e)) := by
    apply p.sum_congr
    apply p.good_imp ?_ separate
    intro e eGood
    apply q.sum_congr
    apply q.good_imp ?_ eGood
    rintro f ⟨ac,ad,bc,bd⟩
    exact congrArg (f.page * ·) (interlace_symm ac ad bc bd)
  have plain : p.sum (fun e => q.sum (base e)) = interlace a b c d := by
    have all (e : Arc) : q.sum (base e) = interlace e.source e.target c d := q.sum_interlace
    simp only [all]
    calc
      _ = p.sum (fun e => (before e.source c + before e.source d) +
          (before e.target c + before e.target d)) := by
        apply p.sum_congr
        apply p.good_imp (p := fun _ => True) _ p.good_true
        intro e _
        unfold interlace
        ring
      _ = _ := by
        rw [p.sum_boundary (fun i => before i c + before i d)]
        unfold interlace
        ring
  rw [rew,plain,switched,p.sum_swap q (fun e f => f.page * base f e)]
  simp only [base,p.sum_mul,p.sum_interlace,q.sum_interlace,weighted]

theorem interlace_four {a b c d : Nat} (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    interlace a b c d + interlace a c b d + interlace a d b c = 1 := by
  unfold interlace
  have three : (3 : Parity) = 1 := by decide
  linear_combination complementary b c bc + complementary b d bd +
    complementary c d cd + twice (before a b) + twice (before a c) + twice (before a d) + three

theorem interlace_sorted (a b c d : Nat) :
    interlace a b c d = interlace (min a b) (max a b) (min c d) (max c d) := by
  unfold interlace
  by_cases h : a ≤ b <;> by_cases k : c ≤ d <;> simp only [min_def,max_def,h,k,if_true,if_false] <;> ring

theorem interlace_zero_of_separate {a b c d : Nat}
    (ab : a ≤ b) (cd : c ≤ d) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (first : ¬ (a < c ∧ c < b ∧ b < d)) (second : ¬ (c < a ∧ a < d ∧ d < b)) :
    interlace a b c d = 0 := by
  unfold interlace before
  split_ifs <;> (first | decide | omega)

def OnPage (a b : Nat → Nat → Prop) (e : Arc) : Prop :=
  (e.page = 0 ∧ a (min e.source e.target) (max e.source e.target)) ∨
  (e.page = 1 ∧ b (min e.source e.target) (max e.source e.target))

theorem arcCross_of_pages {a b : Nat → Nat → Prop}
    (left : ∀ i j k l, ¬ Crossing a i j k l) (right : ∀ i j k l, ¬ Crossing b i j k l)
    {e f : Arc} (he : OnPage a b e) (hf : OnPage a b f) (sep : Separate e f) :
    arcCross e f = 0 := by
  have samePage (page : Nat → Nat → Prop) (no : ∀ i j k l, ¬ Crossing page i j k l)
      (E : page (min e.source e.target) (max e.source e.target))
      (F : page (min f.source f.target) (max f.source f.target)) :
      interlace e.source e.target f.source f.target = 0 := by
    obtain ⟨ne₁,ne₂,ne₃,ne₄⟩ := sep
    rw [interlace_sorted]
    apply interlace_zero_of_separate (min_le_max ..) (min_le_max ..)
    all_goals try (simp only [max_def,min_def]; split <;> split <;> assumption)
    · exact fun h => no _ _ _ _ ⟨h.1,h.2.1,h.2.2,E,F⟩
    · exact fun h => no _ _ _ _ ⟨h.1,h.2.1,h.2.2,F,E⟩
  have two : (1 : Parity) + 1 = 0 := twice 1
  rcases he with ⟨ce,ce'⟩ | ⟨ce,ce'⟩ <;> rcases hf with ⟨cf,cf'⟩ | ⟨cf,cf'⟩
  · simp [arcCross,ce,cf,samePage _ left ce' cf']
  · simp [arcCross,ce,cf,two]
  · simp [arcCross,ce,cf,two]
  · simp [arcCross,ce,cf,samePage _ right ce' cf']

theorem crosses_of_pages {a b : Nat → Nat → Prop}
    (left : ∀ i j k l, ¬ Crossing a i j k l) (right : ∀ i j k l, ¬ Crossing b i j k l)
    {u v w z : Nat} (p : Route u v) (q : Route w z)
    (hp : p.Good (OnPage a b)) (hq : q.Good (OnPage a b))
    (sep : p.Good (fun e => q.Good (Separate e))) :
    crosses p q = 0 := by
  induction p with
  | nil => rfl
  | cons e tail ih =>
    have head : q.sum (arcCross e) = 0 := by
      apply q.sumGood
      have h := q.good_and hq sep.1
      exact q.good_imp (fun f h => arcCross_of_pages left right hp.1 h.1 h.2) h
    change q.sum (arcCross e) + crosses tail q = 0
    rw [head,ih hp.2 sep.2,zero_add]

end K5Audit.Local.TwoPageParity
