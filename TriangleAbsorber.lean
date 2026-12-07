import Mathlib.Data.Finset.Card

/- Partial formalization of the manuscript's Triangle absorber lemma.
   Planarity and the nonmergeable-pair lemma are NOT established here;
   their consequences are explicit inputs to the theorem. -/
namespace K5Audit
namespace Triangle

variable {V : Type*}

-- Walks contained in a finite set; no assumption of simplicity.
inductive WalkIn (E : V → V → Prop) (B : Finset V) (x : V) : V → Prop
  | refl : x ∈ B → WalkIn E B x x
  | tail {y z : V} : WalkIn E B x y → E y z → z ∈ B → WalkIn E B x z

theorem WalkIn.end_mem {E : V → V → Prop} {B : Finset V} {x y : V}
    (h : WalkIn E B x y) : y ∈ B := by
  cases h with
  | refl h => exact h
  | tail _ _ h => exact h

theorem WalkIn.mono {E : V → V → Prop} {A B : Finset V} {x y : V}
    (h : WalkIn E A x y) (hsub : A ⊆ B) : WalkIn E B x y := by
  induction h with
  | refl hx => exact .refl (hsub hx)
  | tail _ he hz ih => exact .tail ih he (hsub hz)

theorem WalkIn.append {E : V → V → Prop} {B : Finset V} {x y z : V}
    (h : WalkIn E B x y) (g : WalkIn E B y z) : WalkIn E B x z := by
  induction g with
  | refl _ => exact h
  | tail _ he hz ih => exact .tail ih he hz

def Connected (E : V → V → Prop) (B : Finset V) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, WalkIn E B x y

-- A component of H-S, full at every vertex of S.
structure FullBridge (H : V → V → Prop) (S B : Finset V) : Prop where
  nonempty : B.Nonempty
  avoids : ∀ x ∈ B, x ∉ S
  connected : Connected H B
  closed : ∀ x ∈ B, ∀ y, y ∉ S → H x y → y ∈ B
  full : ∀ a ∈ S, ∃ b ∈ B, H a b

def Clique (H : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H x y

-- Closure along a walk avoiding the separator.
theorem closed_along_walk {H : V → V → Prop} {S B D : Finset V}
    (hb : FullBridge H S B) (hav : ∀ v ∈ D, v ∉ S)
    {x y : V} (hw : WalkIn H D x y) (hx : x ∈ B) : y ∈ B := by
  induction hw with
  | refl _ => exact hx
  | tail _ he hz ih => exact hb.closed _ ih _ (hav _ hz) he

-- Two disjoint full S' bridges: at least one avoids the old clique S.
theorem choose_avoiding {H : V → V → Prop} {S S' B₁ B₂ : Finset V}
    (hc : Clique H S) (h₁ : FullBridge H S' B₁) (h₂ : FullBridge H S' B₂)
    (hd : ∀ v ∈ B₁, v ∉ B₂) :
    (∀ v ∈ B₁, v ∉ S) ∨ (∀ v ∈ B₂, v ∉ S) := by
  classical
  by_cases ha : ∃ a ∈ B₁, a ∈ S
  · right
    obtain ⟨a, ha₁, haS⟩ := ha
    intro b hb₂ hbS
    have hab : a ≠ b := by
      intro h
      exact hd a ha₁ (h.symm ▸ hb₂)
    have hb₁ : b ∈ B₁ := h₁.closed a ha₁ b (h₂.avoids b hb₂)
      (hc a haS b hbS hab)
    exact hd b hb₁ hb₂
  · left
    intro v hv hs
    exact ha ⟨v,hv,hs⟩

-- The strict descent used in the manuscript, derived from component
-- closure and connectivity, not postulated as an induction hypothesis.
theorem smaller_bridge {H : V → V → Prop} {S S' B D : Finset V}
    (hb : FullBridge H S B) (hd : FullBridge H S' D)
    (avoid : ∀ v ∈ D, v ∉ S) {x : V} (hx : x ∈ B) (hx' : x ∈ S') :
    D ⊆ B ∧ D.card < B.card := by
  obtain ⟨z,hz,hxz⟩ := hd.full x hx'
  have hzB : z ∈ B := hb.closed x hx z (avoid z hz) hxz
  have hsub : D ⊆ B := by
    intro y hy
    exact closed_along_walk hb avoid (hd.connected z hz y hy) hzB
  have hnot : x ∉ D := by
    intro h
    exact hd.avoids x h hx'
  have hss : D ⊂ B := (Finset.ssubset_iff_of_subset hsub).mpr ⟨x, hx, hnot⟩
  exact ⟨hsub, Finset.card_lt_card hss⟩

-- A direct edge, or a detour whose whole interior walk stays in B.
-- A shortest such walk yields a simple path; that conversion is not
-- separately formalized here.
def Replaced (E : V → V → Prop) (B : Finset V) (x y : V) : Prop :=
  E x y ∨ ∃ a ∈ B, ∃ b ∈ B, E x a ∧ WalkIn E B a b ∧ E b y

theorem replaced_walk {E : V → V → Prop} {B : Finset V} {x y : V}
    (hx : x ∈ B) (hy : y ∈ B) (h : Replaced E B x y) : WalkIn E B x y := by
  rcases h with he | ⟨a,ha,b,hb,hxa,hab,hby⟩
  · exact .tail (.refl hx) he hy
  · exact .tail (WalkIn.append (.tail (.refl hx) hxa ha) hab) hby hy

-- The conditions come from Nonmergeable planar pairs and the definition
-- of Gamma. `two` is the output of the planar bridge theorem; `missing`
-- encodes the origin of an edge missing from Gamma at a margin vertex.
theorem triangle_absorber (H E : V → V → Prop) (M : Finset V)
    (childTriangle : Finset V → Prop)
    (symH : ∀ x y, H x y → H y x)
    (symE : ∀ x y, E x y → E y x)
    (clique : ∀ S, childTriangle S → Clique H S)
    (two : ∀ S, childTriangle S → ∃ D₁ D₂ : Finset V,
      FullBridge H S D₁ ∧ FullBridge H S D₂ ∧ (∀ v ∈ D₁, v ∉ D₂))
    (missing : ∀ x ∈ M, ∀ y, H x y → ¬ E x y →
      ∃ S, childTriangle S ∧ x ∈ S ∧ y ∈ S) :
    ∀ S B, childTriangle S → FullBridge H S B → B ⊆ M →
      Connected E B ∧ (∀ a ∈ S, ∃ b ∈ B, E a b) ∧
      (∀ x ∈ B, ∀ y, (y ∈ B ∨ y ∈ S) → H x y → Replaced E B x y) := by
  classical
  let Goal := fun (S B : Finset V) =>
    Connected E B ∧ (∀ a ∈ S, ∃ b ∈ B, E a b) ∧
      (∀ x ∈ B, ∀ y, (y ∈ B ∨ y ∈ S) → H x y → Replaced E B x y)
  have aux : ∀ n : Nat, ∀ S B, B.card ≤ n → childTriangle S →
      FullBridge H S B → B ⊆ M → Goal S B := by
    intro n
    induction n with
    | zero =>
      intro S B hn _ hb _
      have hp := Finset.card_pos.mpr hb.nonempty
      omega
    | succ n ih =>
      intro S B hn hs hb hM
      have replacement : ∀ x ∈ B, ∀ y, (y ∈ B ∨ y ∈ S) → H x y → Replaced E B x y := by
        intro x hx y _ hxy
        by_cases he : E x y
        · exact Or.inl he
        · obtain ⟨S',hs',hx',hy'⟩ := missing x (hM hx) y hxy he
          obtain ⟨D₁,D₂,h₁,h₂,hdis⟩ := two S' hs'
          have hav := choose_avoiding (clique S hs) h₁ h₂ hdis
          have existsD : ∃ D : Finset V, FullBridge H S' D ∧ (∀ v ∈ D, v ∉ S) := by
            rcases hav with h | h
            · exact ⟨D₁,h₁,h⟩
            · exact ⟨D₂,h₂,h⟩
          obtain ⟨D,hd,hav⟩ := existsD
          obtain ⟨hsub,hlt⟩ := smaller_bridge hb hd hav hx hx'
          have small := ih S' D (by omega) hs' hd (fun _ hv => hM (hsub hv))
          have hsmall : Connected E D ∧ (∀ a ∈ S', ∃ b ∈ D, E a b) ∧
              (∀ x ∈ D, ∀ y, (y ∈ D ∨ y ∈ S') → H x y → Replaced E D x y) := small
          obtain ⟨a,ha,hxa⟩ := hsmall.2.1 x hx'
          obtain ⟨b,hbD,hyb⟩ := hsmall.2.1 y hy'
          exact Or.inr ⟨a,hsub ha,b,hsub hbD,hxa,
            (hsmall.1 a ha b hbD).mono hsub,symE y b hyb⟩
      have connected : Connected E B := by
        intro x hx y hy
        have hw := hb.connected x hx y hy
        induction hw with
        | refl h => exact .refl h
        | tail w he hz ihw =>
          have hyB := WalkIn.end_mem w
          exact WalkIn.append (ihw hyB) (replaced_walk hyB hz (replacement _ hyB _ (Or.inl hz) he))
      have full : ∀ a ∈ S, ∃ b ∈ B, E a b := by
        intro a ha
        obtain ⟨b,hbB,hab⟩ := hb.full a ha
        rcases replacement b hbB a (Or.inr ha) (symH a b hab) with he | ⟨u,hu,v,hv,_,_,hva⟩
        · exact ⟨b,hbB,symE b a he⟩
        · exact ⟨v,hv,symE v a hva⟩
      exact ⟨connected,full,replacement⟩
  intro S B hs hb hsub
  exact aux B.card S B (Nat.le_refl _) hs hb hsub

end Triangle
end K5Audit

#print axioms K5Audit.Triangle.smaller_bridge
#print axioms K5Audit.Triangle.triangle_absorber
