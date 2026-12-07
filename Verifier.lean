import Mathlib.Data.List.Dedup
import MainTarget
import FieldCodec
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.Bool.Basic

namespace K5Audit.Local
open Target

structure Boundary where
  id : Nat
  own : Bits
  parentLabel : Bits
  deriving Repr, DecidableEq

structure Record where
  leader : Nat
  depth : Nat
  parent : Option Nat
  adhesion : List Boundary
  deriving Repr, DecidableEq

structure Held where
  record : Record
  anchor : Nat
  boundaryDistance : List Nat
  deriving Repr, DecidableEq

structure Certificate where
  id : Nat
  held : List Held
  homeIndex : Nat
  rootIndex : Nat
  homeLabel : Bits
  deriving Repr, DecidableEq

abbrev Parser := StateT Bits Option

private def bit : Parser Bool := fun
  | [] => none
  | b :: tail => some (b, tail)

private def number : Parser Nat := fun input => do
  let (val, rest) ← Codec.parse input
  if Codec.encode val ++ rest = input then some (val, rest) else none

private def bytes : Parser Bits := do
  let size ← number
  fun input =>
    if size ≤ input.length then some (input.take size, input.drop size)
    else none

private def many (count : Nat) (p : Parser α) : Parser (List α) :=
  match count with
  | 0 => pure []
  | k+1 => do
    let head ← p
    let rest ← many k p
    return head :: rest

private def boundary : Parser Boundary := do
  let id ← number
  let own ← bytes
  let parentLabel ← bytes
  return ⟨id, own, parentLabel⟩

private def optionalNumber : Parser (Option Nat) := do
  let present ← bit
  if present then some <$> number else pure none

private def encodedOptionalNumber : Option Nat → Bits
  | none => [false]
  | some p => true :: Codec.encode p

private def held : Parser Held := do
  let leader ← number
  let depth ← number
  let parent ← optionalNumber
  let size ← number
  if size > 3 then failure else do
    let adhesion ← many size boundary
    let anchor ← number
    let distances ← many size number
    return ⟨⟨leader, depth, parent, adhesion⟩, anchor, distances⟩

private def certificate : Parser Certificate := do
  let id ← number
  let size ← number
  if size > 6 then failure else do
    let records ← many size held
    let home ← number
    let root ← number
    let label ← bytes
    return ⟨id, records, home, root, label⟩

def decode (input : Bits) : Option Certificate := do
  let (result, rest) ← certificate input
  if rest.isEmpty then some result else none

private def pack (bits : Bits) : Bits := Codec.encode bits.length ++ bits

private def encodeBoundary (a : Boundary) : Bits :=
  Codec.encode a.id ++ pack a.own ++ pack a.parentLabel

private def encodeHeld (h : Held) : Bits :=
  let r := h.record
  Codec.encode r.leader ++ Codec.encode r.depth ++
    encodedOptionalNumber r.parent ++
    Codec.encode r.adhesion.length ++ r.adhesion.flatMap encodeBoundary ++
    Codec.encode h.anchor ++ h.boundaryDistance.flatMap Codec.encode

def encode (c : Certificate) : Bits :=
  Codec.encode c.id ++ Codec.encode c.held.length ++ c.held.flatMap encodeHeld ++
  Codec.encode c.homeIndex ++ Codec.encode c.rootIndex ++ pack c.homeLabel

private theorem flatMap_length_le {α : Type} (xs : List α) (f : α → Bits) (budget : Nat)
    (bound : ∀ a ∈ xs, (f a).length ≤ budget) : (xs.flatMap f).length ≤ xs.length * budget := by
  induction xs with
  | nil => simp
  | cons head tail ih =>
    have first := bound head (by simp)
    have rest := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem number_length_le {k a : Nat} (kpos : 0 < k) (bound : a < 2 ^ k) :
    (Codec.encode a).length ≤ 3*k := by
  have log : a.log2 < k := by
    by_cases h : a = 0
    · simpa [h] using kpos
    · exact (Nat.log2_lt h).mpr bound
  have length := Codec.length_encode a
  omega

private theorem label_length_le {k : Nat} {bits : Bits} (kpos : 0 < k)
    (bound : bits.length ≤ k) : (pack bits).length ≤ 4*k := by
  have n := number_length_le kpos (Nat.lt_of_le_of_lt bound (Nat.lt_two_pow_self (n := k)))
  simp only [pack, List.length_append]
  omega

def BoundaryFits (k : Nat) (a : Boundary) : Prop :=
  a.id < 2^k ∧ a.own.length ≤ k ∧ a.parentLabel.length ≤ k

def HeldFits (k : Nat) (h : Held) : Prop :=
  h.record.leader < 2^k ∧ h.record.depth < 2^k ∧
  (∀ p, h.record.parent = some p → p < 2^k) ∧
  h.record.adhesion.length ≤ 3 ∧ h.boundaryDistance.length ≤ 3 ∧
  (∀ a ∈ h.record.adhesion, BoundaryFits k a) ∧
  (∀ d ∈ h.boundaryDistance, d < 2^k) ∧ h.anchor < 2^k

def CertificateFits (k : Nat) (c : Certificate) : Prop :=
  c.id < 2^k ∧ c.homeIndex < 2^k ∧ c.rootIndex < 2^k ∧
  c.held.length ≤ 6 ∧ (∀ h ∈ c.held, HeldFits k h) ∧ c.homeLabel.length ≤ k

private theorem encodeBoundary_length {k : Nat} (kpos : 0 < k) {a : Boundary}
    (h : BoundaryFits k a) : (encodeBoundary a).length ≤ 11*k := by
  obtain ⟨ida, own, parent⟩ := h
  have h₁ := number_length_le kpos ida
  have h₂ := label_length_le kpos own
  have h₃ := label_length_le kpos parent
  simp only [encodeBoundary,List.length_append]
  omega

private theorem encodeHeld_length {k : Nat} (kmin : 3 ≤ k) {h : Held}
    (fits : HeldFits k h) : (encodeHeld h).length ≤ 60*k := by
  obtain ⟨leader, dep, par, adhesion, distances, entries, counters, anchor⟩ := fits
  have base : 8 ≤ 2^k := Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) kmin
  have kpos : 0 < k := by omega
  have l := number_length_le kpos leader
  have d := number_length_le kpos dep
  have cnt := number_length_le kpos (show h.record.adhesion.length < 2^k by omega)
  have an := number_length_le kpos anchor
  have p : (encodedOptionalNumber h.record.parent).length
      ≤ 1 + 3*k := by
    cases hp : h.record.parent with
    | none => simp [encodedOptionalNumber]
    | some p =>
      have b := number_length_le kpos (par p hp)
      simp only [encodedOptionalNumber, List.length_cons]
      omega
  have a := flatMap_length_le h.record.adhesion encodeBoundary (11*k)
    (fun x hx => encodeBoundary_length kpos (entries x hx))
  have b := flatMap_length_le h.boundaryDistance Codec.encode (3*k)
    (fun x hx => number_length_le kpos (counters x hx))
  have aa : h.record.adhesion.length * (11*k) ≤ 3*(11*k) := Nat.mul_le_mul_right _ adhesion
  have bb : h.boundaryDistance.length * (3*k) ≤ 3*(3*k) := Nat.mul_le_mul_right _ distances
  simp only [encodeHeld,List.length_append]
  omega

/-- The full wire encoding has a linear bit bound in the common label/field budget. -/
theorem encode_length_le {k : Nat} (kmin : 3 ≤ k) {c : Certificate}
    (fits : CertificateFits k c) : (encode c).length ≤ 400*k := by
  obtain ⟨id,home,root,count,records,label⟩ := fits
  have base : 8 ≤ 2^k := Nat.pow_le_pow_right (n := 2) (i := 3) (by decide) kmin
  have kpos : 0 < k := by omega
  have li := number_length_le kpos id
  have lh := number_length_le kpos home
  have lr := number_length_le kpos root
  have lc := number_length_le kpos (show c.held.length < 2^k by omega)
  have ll := label_length_le kpos label
  have raw := flatMap_length_le c.held encodeHeld (60*k)
    (fun x hx => encodeHeld_length kmin (records x hx))
  have mul : c.held.length * (60*k) ≤ 6*(60*k) := Nat.mul_le_mul_right _ count
  simp only [encode,List.length_append]
  omega

private theorem parser_bind_some {α β : Type} (p : Parser α) (q : α → Parser β)
    {input rest : Bits} {x : α} (got : p input = some (x,rest)) :
    (p >>= q) input = q x rest := by
  change (p input).bind _ = _
  rw [got]
  rfl

@[simp] private theorem parser_pure {α : Type} (x : α) (input : Bits) :
    (pure x : Parser α) input = some (x,input) := rfl

private theorem number_roundtrip (n : Nat) (rest : Bits) :
    number (Codec.encode n ++ rest) = some (n,rest) := by
  change ((Codec.parse (Codec.encode n ++ rest)).bind _) = _
  rw [Codec.parse_encode]
  simp [Option.bind]

private theorem bytes_roundtrip (bits rest : Bits) :
    bytes (pack bits ++ rest) = some (bits,rest) := by
  unfold bytes pack
  rw [List.append_assoc, parser_bind_some _ _ (number_roundtrip _ _)]
  have len : bits.length ≤ (bits ++ rest).length := by simp
  simp [len, List.take_left, List.drop_left]

private theorem optional_roundtrip (p : Option Nat) (rest : Bits) :
    optionalNumber (encodedOptionalNumber p ++ rest) = some (p,rest) := by
  cases p with
  | none => rfl
  | some n =>
    unfold optionalNumber encodedOptionalNumber
    rw [List.cons_append, parser_bind_some _ _ (show bit (true :: (Codec.encode n ++ rest)) =
      some (true, Codec.encode n ++ rest) by rfl)]
    change ((number (Codec.encode n ++ rest)).bind _) = _
    rw [number_roundtrip]
    rfl

private theorem many_roundtrip {α : Type} (p : Parser α) (enc : α → Bits)
    (xs : List α) (rest : Bits)
    (correct : ∀ x ∈ xs, ∀ tail, p (enc x ++ tail) = some (x,tail)) :
    many xs.length p (xs.flatMap enc ++ rest) = some (xs,rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, many, List.flatMap_cons, List.append_assoc]
    rw [parser_bind_some _ _ (correct x (by simp) _)]
    rw [parser_bind_some _ _ (ih (fun b hb => correct b (List.mem_cons_of_mem _ hb)))]
    rfl

private theorem boundary_roundtrip (a : Boundary) (rest : Bits) :
    boundary (encodeBoundary a ++ rest) = some (a,rest) := by
  simp only [boundary, encodeBoundary, List.append_assoc]
  rw [parser_bind_some _ _ (number_roundtrip _ _)]
  rw [parser_bind_some _ _ (bytes_roundtrip _ _)]
  rw [parser_bind_some _ _ (bytes_roundtrip _ _)]
  cases a
  rfl

private theorem held_roundtrip (h : Held) (rest : Bits)
    (limit : h.record.adhesion.length ≤ 3)
    (aligned : h.boundaryDistance.length = h.record.adhesion.length) :
    held (encodeHeld h ++ rest) = some (h,rest) := by
  simp only [held, encodeHeld, List.append_assoc]
  rw [parser_bind_some _ _ (number_roundtrip _ _)]
  rw [parser_bind_some _ _ (number_roundtrip _ _)]
  rw [parser_bind_some _ _ (optional_roundtrip _ _)]
  rw [parser_bind_some _ _ (number_roundtrip _ _)]
  simp only [show ¬ h.record.adhesion.length > 3 by omega, if_false]
  rw [parser_bind_some _ _ (many_roundtrip _ _ _ _ (fun a _ tail => boundary_roundtrip a tail))]
  rw [parser_bind_some _ _ (number_roundtrip _ _)]
  rw [← aligned,
    parser_bind_some _ _ (many_roundtrip _ _ _ _ (fun d _ tail => number_roundtrip d tail))]
  obtain ⟨⟨_,_,_,_⟩,_,_⟩ := h
  rfl

theorem decode_encode (c : Certificate) (limit : c.held.length ≤ 6)
    (wellFormed : ∀ h ∈ c.held, h.record.adhesion.length ≤ 3 ∧
      h.boundaryDistance.length = h.record.adhesion.length) :
    decode (encode c) = some c := by
  have parsed : certificate (encode c ++ []) = some (c,[]) := by
    simp only [certificate, encode, List.append_assoc]
    rw [parser_bind_some _ _ (number_roundtrip _ _)]
    rw [parser_bind_some _ _ (number_roundtrip _ _)]
    simp only [show ¬ c.held.length > 6 by omega, if_false]
    rw [parser_bind_some _ _ (many_roundtrip _ _ _ _ (fun h hh tail =>
      held_roundtrip h tail (wellFormed h hh).1 (wellFormed h hh).2))]
    rw [parser_bind_some _ _ (number_roundtrip _ _)]
    rw [parser_bind_some _ _ (number_roundtrip _ _)]
    rw [parser_bind_some _ _ (bytes_roundtrip _ _)]
    cases c
    rfl
  have h : certificate (encode c) = some (c,[]) := by simpa using parsed
  simp [decode, h, Option.bind]

#print axioms decode_encode
#print axioms encode_length_le

structure Parsed where
  id : Nat
  held : List Held
  home : Record
  root : Record
  homeLabel : Bits

private def sortedIds : List Nat → Bool
  | [] | [_] => true
  | x :: y :: rest => x < y && sortedIds (y :: rest)

theorem sortedIds_of_sorted (xs : List Nat) (ordered : xs.Sorted (· < ·)) :
    sortedIds xs = true := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ys =>
      have h := List.pairwise_cons.mp ordered
      exact Bool.and_eq_true_iff.mpr ⟨by simpa using h.1 y (by simp),ih h.2⟩

def recordShape (r : Record) : Bool :=
  let ids := r.adhesion.map (·.id)
  r.adhesion.length ≤ 3 && decide ids.Nodup && sortedIds ids && !ids.contains r.leader &&
  (if r.depth == 0 then r.parent.isNone && ids.isEmpty
    else r.parent.isSome && !ids.isEmpty)

theorem recordShape_of_fields (r : Record)
    (small : r.adhesion.length ≤ 3)
    (sorted : (r.adhesion.map Boundary.id).Sorted (· < ·))
    (noLeader : r.leader ∉ r.adhesion.map Boundary.id)
    (rootShape : r.depth = 0 → r.parent = none ∧ r.adhesion = [])
    (childShape : r.depth ≠ 0 → r.parent.isSome ∧ r.adhesion ≠ []) :
    recordShape r = true := by
  have nodup := sorted.nodup
  have goodOrder := sortedIds_of_sorted _ sorted
  by_cases root : r.depth = 0
  · obtain ⟨p,a⟩ := rootShape root
    simp [recordShape,root,p,a,sortedIds]
  · obtain ⟨p,a⟩ := childShape root
    simp [recordShape,small,nodup,goodOrder,noLeader,root,p,a]


def prepare (c : Certificate) : Option Parsed := do
  let home ← c.held[c.homeIndex]?
  let root ← c.held[c.rootIndex]?
  let leaders := c.held.map (·.record.leader)
  if leaders.dedup.length != leaders.length then failure else
  if c.held.all (fun h => recordShape h.record) then
    return ⟨c.id, c.held, home.record, root.record, c.homeLabel⟩
  else failure

theorem prepare_of_fields (c : Certificate) (home root : Held)
    (hHome : c.held[c.homeIndex]? = some home)
    (hRoot : c.held[c.rootIndex]? = some root)
    (distinct : (c.held.map (·.record.leader)).dedup.length = c.held.length)
    (valid : ∀ h ∈ c.held, recordShape h.record = true) :
    prepare c = some ⟨c.id,c.held,home.record,root.record,c.homeLabel⟩ := by
  have all := List.all_eq_true.mpr valid
  simpa [prepare,hHome,hRoot,distinct,all,bind,Option.bind]

def parseCertificate (bits : Bits) : Option Parsed := decode bits >>= prepare

theorem parseCertificate_records {bits : Bits} {v : Parsed}
    (parsed : parseCertificate bits = some v) :
    (∃ h ∈ v.held, h.record = v.home) ∧ (∃ h ∈ v.held, h.record = v.root) ∧
      ∀ h ∈ v.held, recordShape h.record = true := by
  cases hd : decode bits with
  | none => simp [parseCertificate, hd] at parsed
  | some c =>
    have prepared : prepare c = some v := by simpa [parseCertificate, hd] using parsed
    cases hh : c.held[c.homeIndex]? with
    | none => simp [prepare, hh, bind, Option.bind] at prepared
    | some home =>
      cases hr : c.held[c.rootIndex]? with
      | none => simp [prepare, hh, hr, bind, Option.bind] at prepared
      | some root =>
        simp only [prepare, hh, hr, bind, Option.bind] at prepared
        split at prepared
        · contradiction
        · split at prepared
          · next allValid =>
            cases prepared
            exact ⟨⟨home, List.mem_of_getElem? hh, rfl⟩, ⟨root, List.mem_of_getElem? hr, rfl⟩,
              List.all_eq_true.mp allValid⟩
          · contradiction

def findBoundary (r : Record) (id : Nat) : Option Boundary :=
  r.adhesion.find? (·.id == id)

def canonical (v : Parsed) (r : Record) : Option Bits := do
  let a := findBoundary r v.id
  if v.home.leader == r.leader then
    if a.any (·.own != v.homeLabel) then none else some v.homeLabel
  else a.map (·.own)

def sameRecord (r s : Record) : Bool := decide (r = s)

def uniqueLabels (pairs : List (Nat × Bits)) : Option (List (Nat × Bits)) :=
  if pairs.all (fun p => pairs.all (fun q => p.1 != q.1 || p.2 == q.2))
  then some pairs.dedup else none

abbrev TorsoVerifier := Nat → Bits → List (Nat × Bits) → Bool

private def rejectsRoot (id : Nat) (v : Parsed) (neighbors : List Parsed)
    (seen : List Record) : Bool :=
  id != v.id || v.root.depth != 0 ||
      !neighbors.all (fun u => sameRecord u.root v.root) ||
      !seen.all (fun r => seen.all (fun s => r.leader != s.leader || sameRecord r s)) ||
      !v.held.all (fun h => h.record.depth != 0 || sameRecord h.record v.root)

def anchorOK (id : Nat) (v : Parsed) (neighbors : List Parsed) (h : Held) : Bool :=
  (h.anchor == 0) == (id == h.record.leader) &&
    if h.anchor == 0 then sameRecord v.home h.record
    else neighbors.any (fun u => u.held.any (fun k =>
      sameRecord k.record h.record && k.anchor + 1 == h.anchor))

def boundaryOK (neighbors : List Parsed) (h : Held) : Bool :=
  h.record.adhesion.zipIdx.all (fun (a, index) =>
    match h.boundaryDistance[index]? with
    | none => false
    | some 0 => neighbors.any (·.id == a.id)
    | some (d+1) => neighbors.any (fun u => u.held.any (fun k =>
      sameRecord k.record h.record && k.boundaryDistance[index]? == some d)))

private def prefixRejects (id : Nat) (v : Parsed) (neighbors : List Parsed)
    (seen : List Record) : Bool :=
  rejectsRoot id v neighbors seen || !v.held.all (anchorOK id v neighbors) ||
    !v.held.all (boundaryOK neighbors)

def visibleRecords (v : Parsed) (neighbors : List Parsed) : List Record :=
  (v :: neighbors).flatMap (fun c => c.held.map (·.record))

def parentOK (id : Nat) (v : Parsed) (seen : List Record) (r : Record) : Bool :=
  (do
    let a ← findBoundary r id
    let p ← seen.find? (fun (p : Record) => r.parent == some p.leader && p.depth + 1 == r.depth)
    let label ← canonical v p
    return label == a.parentLabel).getD false

def coversEdge (id : Nat) (v u : Parsed) : Bool :=
  (u.home.leader == v.home.leader) ||
    (findBoundary v.home u.id).isSome || (findBoundary u.home id).isSome

def simulatedInput (id : Nat) (v : Parsed) (neighbors : List Parsed)
    (boundaryRecords : List Record) (r : Record) : Option (Bits × List (Nat × Bits)) := do
  let own ← canonical v r
  let real := neighbors.filter (fun u =>
    u.home.leader == r.leader || (findBoundary r u.id).isSome)
  let realLabels ← real.mapM (fun (u : Parsed) =>
    (canonical u r).map (fun label => (u.id, label)))
  let parentLabels :=
    if (findBoundary r id).isSome then
      (r.adhesion.filter (·.id != id)).map (fun a => (a.id, a.own))
    else []
  let childLabels := (boundaryRecords.filter (·.parent == some r.leader)).flatMap (fun c =>
    (c.adhesion.filter (·.id != id)).map (fun a => (a.id, a.parentLabel)))
  let view ← uniqueLabels (realLabels ++ parentLabels ++ childLabels)
  if view.any (·.1 == id) then none
  else some (own, view.mergeSort (fun a b => a.1 ≤ b.1))

def torsoOK (torso : TorsoVerifier) (id : Nat) (v : Parsed)
    (neighbors : List Parsed) (boundaryRecords : List Record) (r : Record) : Bool :=
  match simulatedInput id v neighbors boundaryRecords r with
  | none => false
  | some (own, messages) => torso id own messages

theorem torsoOK_has_input {torso : TorsoVerifier} {id : Nat} {v : Parsed}
    {neighbors : List Parsed} {boundaryRecords : List Record} {r : Record}
    (accepted : torsoOK torso id v neighbors boundaryRecords r = true) :
    ∃ own messages, simulatedInput id v neighbors boundaryRecords r = some (own, messages) ∧
      torso id own messages = true := by
  cases h : simulatedInput id v neighbors boundaryRecords r with
  | none => simp [torsoOK, h] at accepted
  | some iv =>
    obtain ⟨own, messages⟩ := iv
    exact ⟨own, messages, rfl, by simpa [torsoOK, h] using accepted⟩

def check (torso : TorsoVerifier) (id : Nat) (v : Parsed) (neighbors : List Parsed) : Bool := Id.run do
  let seen := visibleRecords v neighbors
  let boundaryRecords := seen.filter (fun r => (findBoundary r id).isSome)
  if prefixRejects id v neighbors seen then return false
  if !boundaryRecords.all (parentOK id v seen) then return false
  if !neighbors.all (coversEdge id v) then return false
  return (v.home :: boundaryRecords).all (torsoOK torso id v neighbors boundaryRecords)

theorem check_of_local_rules (torso : TorsoVerifier) (id : Nat) (v : Parsed)
    (neighbors : List Parsed)
    (idMatches : id = v.id)
    (rootDepth : v.root.depth = 0)
    (sameRoot : ∀ u ∈ neighbors, u.root = v.root)
    (sameVisible : ∀ r ∈ visibleRecords v neighbors, ∀ s ∈ visibleRecords v neighbors,
      r.leader = s.leader → r = s)
    (zeroIsRoot : ∀ h ∈ v.held, h.record.depth = 0 → h.record = v.root)
    (anchors : ∀ h ∈ v.held, anchorOK id v neighbors h = true)
    (boundary : ∀ h ∈ v.held, boundaryOK neighbors h = true)
    (parents : ∀ r ∈ visibleRecords v neighbors, (findBoundary r id).isSome →
      parentOK id v (visibleRecords v neighbors) r = true)
    (edges : ∀ u ∈ neighbors, coversEdge id v u = true)
    (torsos : let b := (visibleRecords v neighbors).filter (fun r => (findBoundary r id).isSome)
      ∀ r ∈ v.home :: b, torsoOK torso id v neighbors b r = true) :
    check torso id v neighbors = true := by
  have rootAgree : neighbors.all (fun u => sameRecord u.root v.root) = true := by
    exact List.all_eq_true.mpr (fun u hu => by simp [sameRecord,sameRoot u hu])
  have recordAgree : (visibleRecords v neighbors).all (fun r =>
      (visibleRecords v neighbors).all (fun s => r.leader != s.leader || sameRecord r s)) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro s hs
    by_cases h : r.leader = s.leader
    · simp [sameRecord, sameVisible r hr s hs h]
    · simp [h]
  have zeros : v.held.all (fun h => h.record.depth != 0 || sameRecord h.record v.root) = true := by
    apply List.all_eq_true.mpr
    intro h hh
    by_cases hz : h.record.depth = 0
    · simp [sameRecord,zeroIsRoot h hh hz]
    · simp [hz]
  let b := (visibleRecords v neighbors).filter (fun r => (findBoundary r id).isSome)
  have ps : b.all (parentOK id v (visibleRecords v neighbors)) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨seen,member⟩ := List.mem_filter.mp hr
    exact parents r seen member
  have ts : (v.home :: b).all (torsoOK torso id v neighbors b) = true :=
    List.all_eq_true.mpr torsos
  have pref : prefixRejects id v neighbors (visibleRecords v neighbors) = false := by
    have chain : v.held.all (anchorOK id v neighbors) = true := List.all_eq_true.mpr anchors
    have targets : v.held.all (boundaryOK neighbors) = true := List.all_eq_true.mpr boundary
    have authentic : (id != v.id) = false := by simp [idMatches]
    simp only [prefixRejects,rejectsRoot,authentic,rootDepth, rootAgree,recordAgree,zeros,chain,targets]
    rfl
  have es : neighbors.all (coversEdge id v) = true := List.all_eq_true.mpr edges
  simp only [check, show (visibleRecords v neighbors).filter
    (fun r => (findBoundary r id).isSome) = b from rfl, pref, ps, es, ts,
    Bool.false_eq_true, Bool.not_true, ↓reduceIte, Id.run] <;> rfl


private theorem acceptance_passes_prefix (torso : TorsoVerifier) (id : Nat)
    (v : Parsed) (neighbors : List Parsed)
    (accepted : check torso id v neighbors = true) :
    prefixRejects id v neighbors ((v :: neighbors).flatMap
      (fun c => c.held.map (·.record))) = false := by
  cases h : prefixRejects id v neighbors ((v :: neighbors).flatMap
      (fun c => c.held.map (·.record)))
  · rfl
  · simp only [check, visibleRecords, h, Bool.true_eq_false, ↓reduceIte] at accepted
    exact Bool.noConfusion accepted

private theorem acceptance_passes_root (torso : TorsoVerifier) (id : Nat)
    (v : Parsed) (neighbors : List Parsed)
    (accepted : check torso id v neighbors = true) :
    rejectsRoot id v neighbors ((v :: neighbors).flatMap
      (fun c => c.held.map (·.record))) = false := by
  have h := acceptance_passes_prefix torso id v neighbors accepted
  exact ((Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h).1).1)

theorem accepted_record_checks (torso : TorsoVerifier) (id : Nat)
    (v : Parsed) (neighbors : List Parsed)
    (accepted : check torso id v neighbors = true) (h : Held) (hh : h ∈ v.held) :
    anchorOK id v neighbors h = true ∧ boundaryOK neighbors h = true := by
  have pref := acceptance_passes_prefix torso id v neighbors accepted
  simp only [prefixRejects, Bool.or_eq_false_iff, Bool.not_eq_false'] at pref
  exact ⟨List.all_eq_true.mp pref.1.2 h hh, List.all_eq_true.mp pref.2 h hh⟩

theorem accepted_structure_checks (torso : TorsoVerifier) (id : Nat) (v : Parsed)
    (neighbors : List Parsed) (accepted : check torso id v neighbors = true) :
    (∀ r ∈ visibleRecords v neighbors, (findBoundary r id).isSome →
      parentOK id v (visibleRecords v neighbors) r = true) ∧
    (∀ u ∈ neighbors, coversEdge id v u = true) := by
  let seen := visibleRecords v neighbors
  let boundaryRecords := seen.filter (fun r => (findBoundary r id).isSome)
  have pref : prefixRejects id v neighbors seen = false :=
    acceptance_passes_prefix torso id v neighbors accepted
  have passedParent : boundaryRecords.all (parentOK id v seen) = true := by
    cases hp : boundaryRecords.all (parentOK id v seen)
    · have bad : check torso id v neighbors = false := by
        simp [check, seen, boundaryRecords, pref, hp, Id.run]
      exact (Bool.noConfusion (bad.symm.trans accepted))
    · rfl
  have passedEdge : neighbors.all (coversEdge id v) = true := by
    cases he : neighbors.all (coversEdge id v)
    · have bad : check torso id v neighbors = false := by
        simp [check, seen, boundaryRecords, pref, passedParent, he, Id.run]
      exact (Bool.noConfusion (bad.symm.trans accepted))
    · rfl
  refine ⟨?_, List.all_eq_true.mp passedEdge⟩
  intro r hr hm
  exact List.all_eq_true.mp passedParent r (List.mem_filter.mpr ⟨hr, hm⟩)

theorem accepted_torso_checks (torso : TorsoVerifier) (id : Nat) (v : Parsed)
    (neighbors : List Parsed) (accepted : check torso id v neighbors = true) :
    let boundaryRecords := (visibleRecords v neighbors).filter (fun r => (findBoundary r id).isSome)
    ∀ r ∈ v.home :: boundaryRecords, torsoOK torso id v neighbors boundaryRecords r = true := by
  let seen := visibleRecords v neighbors
  let boundaryRecords := seen.filter (fun r => (findBoundary r id).isSome)
  have pref : prefixRejects id v neighbors seen = false :=
    acceptance_passes_prefix torso id v neighbors accepted
  obtain ⟨parents, edges⟩ := accepted_structure_checks torso id v neighbors accepted
  have hp : boundaryRecords.all (parentOK id v seen) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    obtain ⟨hs, hf⟩ := List.mem_filter.mp hr
    exact parents r hs hf
  have he : neighbors.all (coversEdge id v) = true := List.all_eq_true.mpr edges
  have allOK : (v.home :: boundaryRecords).all
      (torsoOK torso id v neighbors boundaryRecords) = true := by
    simpa [check, seen, boundaryRecords, pref, hp, he, Id.run] using accepted
  exact List.all_eq_true.mp allOK

theorem check_agrees_on_root (torso : TorsoVerifier) (id : Nat)
    (v : Parsed) (neighbors : List Parsed)
    (accepted : check torso id v neighbors = true) :
    v.root.depth = 0 ∧ ∀ u ∈ neighbors, u.root = v.root := by
  have root := acceptance_passes_root torso id v neighbors accepted
  simp only [rejectsRoot, Bool.or_eq_false_iff, bne_eq_false_iff_eq,
    Bool.not_eq_false'] at root
  refine ⟨root.1.1.1.2, ?_⟩
  intro u hu
  have agrees := List.all_eq_true.mp root.1.1.2 u hu
  simpa [sameRecord] using agrees

theorem check_depthZero_is_root (torso : TorsoVerifier) (id : Nat)
    (v : Parsed) (neighbors : List Parsed)
    (accepted : check torso id v neighbors = true) {h : Held}
    (held : h ∈ v.held) (zero : h.record.depth = 0) : h.record = v.root := by
  have root := acceptance_passes_root torso id v neighbors accepted
  simp only [rejectsRoot, Bool.or_eq_false_iff, Bool.not_eq_false'] at root
  simpa [zero, sameRecord] using List.all_eq_true.mp root.2 h held

theorem check_authenticates_identifier (torso : TorsoVerifier) (id : Nat)
    (v : Parsed) (neighbors : List Parsed)
    (accepted : check torso id v neighbors = true) : id = v.id := by
  by_contra h
  have mismatch : (id != v.id) = true := by simpa using h
  have root := acceptance_passes_root torso id v neighbors accepted
  simp [rejectsRoot, mismatch] at root

def verifyList (torso : TorsoVerifier) (id : Nat) (bits : Bits) (messages : List Bits) : Bool :=
  match parseCertificate bits, messages.mapM parseCertificate with
  | some v, some neighbors => check torso id v neighbors
  | _, _ => false

theorem verifyList_on_encoded (torso : TorsoVerifier) (id : Nat)
    (own : Certificate) (neighbors : List Certificate)
    (ownDecodes : decode (encode own) = some own)
    (neighborsDecode : ∀ c ∈ neighbors, decode (encode c) = some c) :
    verifyList torso id (encode own) (neighbors.map encode) =
      match prepare own, neighbors.mapM prepare with
      | some v, some ns => check torso id v ns
      | _, _ => false := by
  have parseOwn : parseCertificate (encode own) = prepare own := by
    simp [parseCertificate, ownDecodes, bind, Option.bind]
  have parseNeighbors : (neighbors.map encode).mapM parseCertificate = neighbors.mapM prepare := by
    induction neighbors with
    | nil => rfl
    | cons c cs ih =>
      have agrees : parseCertificate (encode c) = prepare c := by
        simp [parseCertificate, neighborsDecode c (by simp), bind, Option.bind]
      simp [List.mapM_cons, agrees, ih (fun a ha => neighborsDecode a (List.mem_cons_of_mem _ ha))]
  simp [verifyList, parseOwn, parseNeighbors]

theorem verifyList_accepts_view (torso : TorsoVerifier) (id : Nat)
    (bits : Bits) (messages : List Bits)
    (accepted : verifyList torso id bits messages = true) :
    ∃ v neighbors, parseCertificate bits = some v ∧
      messages.mapM parseCertificate = some neighbors ∧ check torso id v neighbors = true := by
  cases hv : parseCertificate bits with
  | none => simp [verifyList, hv] at accepted
  | some v =>
    cases hu : messages.mapM parseCertificate with
    | none => simp [verifyList, hv, hu] at accepted
    | some neighbors =>
      have checked : check torso id v neighbors = true := by
        simpa [verifyList, hv, hu] using accepted
      exact ⟨v, neighbors, rfl, rfl, checked⟩

theorem verifyList_authenticates (torso : TorsoVerifier) (id : Nat)
    (bits : Bits) (messages : List Bits)
    (accepted : verifyList torso id bits messages = true) :
    ∃ v neighbors, parseCertificate bits = some v ∧
      messages.mapM parseCertificate = some neighbors ∧ v.id = id := by
  obtain ⟨v, neighbors, hv, hn, hcheck⟩ := verifyList_accepts_view _ _ _ _ accepted
  exact ⟨v, neighbors, hv, hn, (check_authenticates_identifier _ _ _ _ hcheck).symm⟩

#print axioms verifyList_authenticates

end K5Audit.Local

namespace K5Audit.Local

/-- Supply the published planar check on a certified preorder numbering. -/
abbrev PlanarVerifier := Nat → Nat → Target.Bits → List (Nat × Target.Bits) → Bool

structure Numbering where
  root : Nat
  parent : Option Nat
  depth : Nat
  size : Nat
  subtree : Nat
  rank : Nat
  planarLabel : Target.Bits

def numbering : Parser Numbering := do
  let root ← number
  let parent ← optionalNumber
  let depth ← number
  let size ← number
  let subtree ← number
  let rank ← number
  return ⟨root, parent, depth, size, subtree, rank, ← bytes⟩

def encodeNumbering (d : Numbering) : Target.Bits :=
  Codec.encode d.root ++ encodedOptionalNumber d.parent ++ Codec.encode d.depth ++
  Codec.encode d.size ++ Codec.encode d.subtree ++ Codec.encode d.rank ++ pack d.planarLabel

theorem numbering_roundtrip (d : Numbering) (rest : Target.Bits) :
    numbering (encodeNumbering d ++ rest) = some (d,rest) := by
  simp only [numbering, encodeNumbering, List.append_assoc]
  rw [parser_bind_some _ _ (number_roundtrip _ _)]
  rw [parser_bind_some _ _ (optional_roundtrip _ _)]
  rw [parser_bind_some _ _ (number_roundtrip _ _)]
  rw [parser_bind_some _ _ (number_roundtrip _ _)]
  rw [parser_bind_some _ _ (number_roundtrip _ _)]
  rw [parser_bind_some _ _ (number_roundtrip _ _)]
  rw [parser_bind_some _ _ (bytes_roundtrip _ _)]
  cases d
  rfl

theorem encodeNumbering_length {k : Nat} (positive : 0 < k) (d : Numbering)
    (root : d.root < 2 ^ k) (parents : ∀ p, d.parent = some p → p < 2 ^ k)
    (dep : d.depth < 2 ^ k) (size : d.size < 2 ^ k) (tree : d.subtree < 2 ^ k)
    (rank : d.rank < 2 ^ k) (label : d.planarLabel.length ≤ k) :
    (false :: encodeNumbering d).length ≤ 24*k := by
  have hr := number_length_le positive root
  have hd := number_length_le positive dep
  have hs := number_length_le positive size
  have ht := number_length_le positive tree
  have hk := number_length_le positive rank
  have hl := label_length_le positive label
  have hp : (encodedOptionalNumber d.parent).length ≤ 3*k+1 := by
    cases eq : d.parent with
    | none => simp [encodedOptionalNumber]
    | some p =>
      have bound := number_length_le positive (parents p eq)
      simp only [encodedOptionalNumber, List.length_cons]
      omega
  simp only [encodeNumbering,List.length_cons,List.length_append]
  omega

def finish (p : Parser α) (input : Target.Bits) : Option α := do
  let (x, rest) ← p input
  if rest.isEmpty then some x else none

theorem decodeNumbering_encode (d : Numbering) :
    finish numbering (encodeNumbering d) = some d := by
  have roundtrip : numbering (encodeNumbering d) = some (d,[]) := by
    simpa using numbering_roundtrip d []
  simp [finish, roundtrip, bind, Option.bind]

def intervalCheck (rank : Nat) (children : List (Nat × Numbering)) : Option Nat :=
  match children with
  | [] => some rank
  | child :: rest =>
    if child.2.rank == rank then intervalCheck (rank + child.2.subtree) rest else none

def decodeNumbered (entry : Nat × Target.Bits) : Option (Nat × Numbering) :=
  match entry.2 with
  | false :: tail => (finish numbering tail).map (fun data => (entry.1, data))
  | _ => none

def numberedChildren (id : Nat) (neighbors : List (Nat × Numbering)) : List (Nat × Numbering) :=
  (neighbors.filter (fun u => u.2.parent == some id)).mergeSort
    (fun a b => a.2.rank ≤ b.2.rank)

def numberingOK (id : Nat) (own : Numbering) (neighbors : List (Nat × Numbering)) : Bool :=
  let parentOK :=
    if id == own.root then own.parent.isNone && own.depth == 0 &&
      own.rank == 1 && own.subtree == own.size
    else own.depth > 0 && neighbors.any (fun (i, p) =>
      own.parent == some i && p.depth + 1 == own.depth)
  parentOK && own.rank > 0 && own.subtree > 0 &&
    own.rank + own.subtree ≤ own.size + 1 &&
    neighbors.all (fun (p : Nat × Numbering) => p.2.root == own.root && p.2.size == own.size) &&
    intervalCheck (own.rank + 1) (numberedChildren id neighbors) == some (own.rank + own.subtree)

def numberedView (neighbors : List (Nat × Numbering)) : List (Nat × Target.Bits) :=
  (neighbors.map (fun p => (p.2.rank, p.2.planarLabel))).mergeSort (fun a b => a.1 ≤ b.1)

private def planarCheck (planar : PlanarVerifier) (id : Nat) (ownBits : Target.Bits)
    (messages : List (Nat × Target.Bits)) : Bool :=
  (do
    let own ← finish numbering ownBits
    let neighbors ← messages.mapM decodeNumbered
    return numberingOK id own neighbors &&
      planar own.size own.rank own.planarLabel (numberedView neighbors)).getD false

theorem planar_checks {planar : PlanarVerifier} {id : Nat} {own : Target.Bits}
    {messages : List (Nat × Target.Bits)}
    (accepted : planarCheck planar id own messages = true) :
    ∃ data neighbors, finish numbering own = some data ∧
      messages.mapM decodeNumbered = some neighbors ∧ numberingOK id data neighbors = true ∧
      planar data.size data.rank data.planarLabel (numberedView neighbors) = true := by
  cases hd : finish numbering own with
  | none => simp [planarCheck, hd, bind, Option.bind] at accepted
  | some d =>
    cases hn : messages.mapM decodeNumbered with
    | none => simp [planarCheck, hd, hn, bind, Option.bind] at accepted
    | some ns =>
      simp [planarCheck, hd, hn, bind, Option.bind] at accepted
      exact ⟨d, ns, rfl, rfl, accepted.1, accepted.2⟩

def wagnerLabel (ids : List Nat) : Target.Bits :=
  true :: ids.flatMap Codec.encode

def wagnerPositions (pos : Nat) : List Nat := [(pos+1)%8, (pos+7)%8, (pos+4)%8]

private def wagnerCheck (id : Nat) (own : Target.Bits)
    (messages : List (Nat × Target.Bits)) : Bool :=
  (do
    let ids ← finish (many 8 number) own
    let some pos := ids.idxOf? id | none
    let positions := wagnerPositions pos
    let neighbors ← positions.mapM (fun i => ids[i]?)
    return ids.dedup.length == 8 && ids.length == 8 && ids.contains id &&
      messages.length == 3 && messages.all (fun (_, b) => b == true :: own) &&
      messages.map Prod.fst == neighbors.mergeSort (· ≤ ·)).getD false

/-- The exceptional mode describes V8 by an ordered list of its eight identifiers. -/
def checkTorso (planar : PlanarVerifier) : TorsoVerifier :=
  fun id own neighbors => match own with
    | false :: tail => neighbors.all (fun p => p.2.head? == some false) &&
      planarCheck planar id tail neighbors
    | true :: tail => wagnerCheck id tail neighbors
    | [] => false

theorem wagner_accepts_template (planar : PlanarVerifier) (ids : List Nat)
    (len : ids.length = 8) (distinct : ids.Nodup) {pos id : Nat}
    (member : ids.idxOf? id = some pos) (neighbors : List Nat)
    (expected : (wagnerPositions pos).mapM (fun i => ids[i]?) = some neighbors)
    (arity : neighbors.length = 3) :
    checkTorso planar id (wagnerLabel ids)
      ((neighbors.mergeSort (· ≤ ·)).map (fun v => (v,wagnerLabel ids))) = true := by
  have parse : many 8 number (ids.flatMap Codec.encode) = some (ids,[]) := by
    have roundtrip := many_roundtrip number Codec.encode ids []
      (fun a _ rest => number_roundtrip a rest)
    simpa [len] using roundtrip
  have found : id ∈ ids := by
    by_contra absent
    have missing := List.idxOf?_eq_none_iff.mpr absent
    rw [member] at missing
    contradiction
  simp [wagnerLabel,checkTorso,wagnerCheck,finish,parse,member,expected,arity,
    List.dedup_eq_self.mpr distinct,len,found,bind,Option.bind,List.map_map,Function.comp_def]

theorem wagnerLabel_length {k : Nat} (positive : 0 < k) (ids : List Nat)
    (size : ids.length = 8) (fits : ∀ id ∈ ids, id < 2^k) :
    (wagnerLabel ids).length ≤ 25*k := by
  have h := flatMap_length_le ids Codec.encode (3*k)
    (fun a mem => number_length_le positive (fits a mem))
  simp only [wagnerLabel,List.length_cons]
  rw [size] at h
  omega

theorem planar_accepts_numbered (planar : PlanarVerifier) (id : Nat) (d : Numbering)
    (view : List (Nat × Numbering))
    (valid : numberingOK id d view = true)
    (accept : planar d.size d.rank d.planarLabel (numberedView view) = true) :
    checkTorso planar id (false :: encodeNumbering d)
      (view.map (fun (r,code) => (r,false :: encodeNumbering code))) = true := by
  have parsed (entries : List (Nat × Numbering)) :
      (entries.map (fun (r,code) => (r,false :: encodeNumbering code))).mapM decodeNumbered =
        some entries := by
    induction entries with
    | nil => rfl
    | cons a tail ih =>
      cases a
      simp [decodeNumbered,decodeNumbering_encode,ih,List.mapM_cons,pure,bind,Option.bind]
  simp [checkTorso,planarCheck,decodeNumbering_encode,parsed,valid,accept,pure,bind,Option.bind]

#print axioms wagner_accepts_template

theorem planar_mode_checks {planar : PlanarVerifier} {id : Nat} {own : Target.Bits}
    {messages : List (Nat × Target.Bits)}
    (accepted : checkTorso planar id (false :: own) messages = true) :
    ∃ data neighbors, finish numbering own = some data ∧
      messages.mapM decodeNumbered = some neighbors ∧ numberingOK id data neighbors = true ∧
      planar data.size data.rank data.planarLabel (numberedView neighbors) = true :=
  planar_checks (Bool.and_eq_true_iff.mp accepted).2

theorem planar_neighbor_mode {planar : PlanarVerifier} {id : Nat} {own : Target.Bits}
    {messages : List (Nat × Target.Bits)}
    (accepted : checkTorso planar id (false :: own) messages = true) :
    ∀ p ∈ messages, p.2.head? = some false := by
  intro p member
  have ok := (Bool.and_eq_true_iff.mp accepted).1
  simpa using List.all_eq_true.mp ok p member

theorem wagner_acceptance {planar : PlanarVerifier} {id : Nat} {own : Target.Bits}
    {messages : List (Nat × Target.Bits)}
    (accepted : checkTorso planar id (true :: own) messages = true) :
    ∃ ids : List Nat, finish (many 8 number) own = some ids ∧
      ids.length = 8 ∧ id ∈ ids ∧ messages.length = 3 ∧
      ∀ p ∈ messages, p.2 = true :: own := by
  cases h : finish (many 8 number) own with
  | none => simp [checkTorso, wagnerCheck, h, bind, Option.bind] at accepted
  | some ids =>
    cases hp : ids.idxOf? id with
    | none => simp [checkTorso, wagnerCheck, h, hp, bind, Option.bind] at accepted
    | some pos =>
      let positions := wagnerPositions pos
      cases hn : positions.mapM (fun i => ids[i]?) with
      | none =>
        simp only [checkTorso, wagnerCheck, h, hp, bind, Option.bind] at accepted
        change Option.getD ((positions.mapM (fun i => ids[i]?)).bind _) false = true at accepted
        simp [hn, Option.bind] at accepted
      | some ns =>
        simp only [checkTorso, wagnerCheck, h, hp, bind, Option.bind] at accepted
        change Option.getD ((positions.mapM (fun i => ids[i]?)).bind _) false = true at accepted
        simp only [hn, Option.bind, Option.getD, pure, Bool.and_eq_true_iff, beq_iff_eq] at accepted
        refine ⟨ids, rfl, accepted.1.1.1.1.2, ?_, accepted.1.1.2, ?_⟩
        · simpa using accepted.1.1.1.2
        · intro p hm
          simpa using List.all_eq_true.mp accepted.1.2 p hm

def verifyWithPlanar (planar : PlanarVerifier) := verifyList (checkTorso planar)

/-- Canonicalize received messages without losing multiplicities. -/
def verifier (planar : PlanarVerifier) : Target.Verifier :=
  fun id own messages => verifyWithPlanar planar id own (messages.sort (· ≤ ·))

private def singletonCertificate : Certificate :=
  ⟨7, [⟨⟨7, 0, none, []⟩, 0, []⟩], 0, 0,
    [false] ++ Codec.encode 7 ++ [false] ++
    ([0, 1, 1, 1, 0] : List Nat).flatMap Codec.encode⟩

-- The callback used here recognizes the one-vertex numbering only.
private def singletonPlanar : PlanarVerifier :=
  fun size rank label neighbors => size == 1 && rank == 1 && label.isEmpty && neighbors.isEmpty

theorem acceptsSingleton :
    verifyWithPlanar singletonPlanar 7 (encode singletonCertificate) [] = true := by native_decide

theorem rejectsWrongIdentifier :
    verifyWithPlanar singletonPlanar 8 (encode singletonCertificate) [] = false := by native_decide

theorem rejectsTrailingBit :
    verifyWithPlanar singletonPlanar 7 (encode singletonCertificate ++ [false]) [] = false := by native_decide

private def parentRecord : Record := ⟨0, 0, none, []⟩

private def childRecord (parentLabel : Target.Bits) : Record :=
  ⟨1, 1, some 0, [⟨0, [true], parentLabel⟩]⟩

private def parentBits : Target.Bits :=
  encode ⟨0, [⟨parentRecord, 0, []⟩], 0, 0, []⟩

private def childBits (parentLabel : Target.Bits) : Target.Bits :=
  encode ⟨1, [⟨parentRecord, 1, []⟩, ⟨childRecord parentLabel, 0, [0]⟩], 1, 0, []⟩

private def expectedViews : TorsoVerifier := fun id own neighbors =>
  if id == 0 && own.isEmpty then neighbors.isEmpty
  else if id == 0 then own == [true] && neighbors == [(1, [])]
  else id == 1 && own.isEmpty && neighbors == [(0, [true])]

theorem acceptsTwoBagExample :
    verifyList expectedViews 0 parentBits [childBits []] = true ∧
    verifyList expectedViews 1 (childBits []) [parentBits] = true := by native_decide

theorem rejectsWrongParentLabel :
    verifyList expectedViews 0 parentBits [childBits [false]] = false := by native_decide

#print axioms check_authenticates_identifier
#print axioms check_agrees_on_root
#print axioms acceptsSingleton
end K5Audit.Local
