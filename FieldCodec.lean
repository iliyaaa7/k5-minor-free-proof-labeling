import Std

namespace K5Audit.Codec

/-- Each binary digit uses a continuation bit and a data bit, least significant first. -/
def encode (n : Nat) : List Bool :=
  if h : n = 0 then [false]
  else true :: decide (n % 2 = 1) :: encode (n / 2)
termination_by n
decreasing_by omega

def parse : List Bool → Option (Nat × List Bool)
  | false :: rest => some (0, rest)
  | true :: b :: rest => do
      let (q, tail) ← parse rest
      return (2*q + (if b then 1 else 0), tail)
  | _ => none

theorem parse_encode (n : Nat) (rest : List Bool) :
    parse (encode n ++ rest) = some (n,rest) := by
  rw [encode]
  split
  · next h => subst n; rfl
  · next h =>
      have ih := parse_encode (n/2) rest
      simp only [List.cons_append, parse, ih]
      by_cases odd : n % 2 = 1
      · simp [odd]; omega
      · simp [odd]; omega
termination_by n
decreasing_by omega

theorem length_encode (n : Nat) :
    (encode n).length ≤ 2 * (n.log2 + 1) + 1 := by
  rw [encode]
  split
  · simp
  · next h =>
      have ih := length_encode (n/2)
      by_cases big : 2 ≤ n
      · rw [Nat.log2, if_pos big]
        simp only [List.length_cons]
        omega
      · have one : n = 1 := by omega
        subst n
        rw [show 1 / 2 = 0 by decide, encode]
        simp
        omega
termination_by n
decreasing_by omega

#print axioms parse_encode
#print axioms length_encode
end K5Audit.Codec
