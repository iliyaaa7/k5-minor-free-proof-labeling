import K5Core

namespace K5Audit

/-- Each alternative represents one source of (neighbor, label) in R5.
Several alternatives may simultaneously produce the same neighbor. -/
inductive Report {V T L : Type} (G : V → V → Prop) (home : V → T)
    (adh : T → V → Prop) (child : T → T → Prop) (see : V → T → Prop)
    (homeLabel : V → L) (own parentLabel : T → V → L)
    (t : T) (v u : V) : L → Prop where
  | realHome : v ≠ u → G v u → home u = t → Report G home adh child see homeLabel own parentLabel t v u (homeLabel u)
  | realAdh : v ≠ u → G v u → adh t u → Report G home adh child see homeLabel own parentLabel t v u (own t u)
  | parentClique : v ≠ u → adh t v → adh t u → Report G home adh child see homeLabel own parentLabel t v u (own t u)
  | childClique (c : T) : v ≠ u → see v c → child t c → adh c v → adh c u →
      Report G home adh child see homeLabel own parentLabel t v u (parentLabel c u)

/-- If R2 ensures visibility and R3 authenticates each source's label,
the local reports form the graph of the canonical label function on
the torso neighborhood. In particular duplicate reports must agree. -/
theorem exact_labeled_view {V T L : Type} (G : V → V → Prop) (home : V → T)
    (adh : T → V → Prop) (child : T → T → Prop) (see : V → T → Prop)
    (homeLabel : V → L) (own parentLabel canon : T → V → L)
    (vis : ∀ c a, adh c a → see a c)
    (pm : ∀ t c a, child t c → adh c a → Bag home adh t a)
    (hl : ∀ u, homeLabel u = canon (home u) u)
    (ol : ∀ t u, adh t u → own t u = canon t u)
    (pl : ∀ t c u, child t c → adh c u → parentLabel c u = canon t u)
    (t : T) (v u : V) (label : L) (hv : Bag home adh t v) :
    Report G home adh child see homeLabel own parentLabel t v u label ↔
      TorsoAdj G home adh child t v u ∧ label = canon t u := by
  constructor
  · intro h
    cases h with
    | realHome ne g hh => exact ⟨⟨ne,hv,Or.inl hh,Or.inl g⟩, hh ▸ hl u⟩
    | realAdh ne g ha => exact ⟨⟨ne,hv,Or.inr ha,Or.inl g⟩,ol t u ha⟩
    | parentClique ne a b => exact ⟨⟨ne,hv,Or.inr b,Or.inr (Or.inl ⟨a,b⟩)⟩,ol t u b⟩
    | childClique c ne _ hc a b =>
      exact ⟨⟨ne,hv,pm t c u hc b,Or.inr (Or.inr ⟨c,hc,a,b⟩)⟩,pl t c u hc b⟩
  · rintro ⟨⟨ne,_,hu,h⟩,rfl⟩
    rcases h with g | ⟨a,b⟩ | ⟨c,hc,a,b⟩
    · rcases hu with hh | ha
      · subst t
        rw [← hl]
        exact .realHome ne g rfl
      · rw [← ol t u ha]
        exact .realAdh ne g ha
    · rw [← ol t u b]
      exact .parentClique ne a b
    · rw [← pl t c u hc b]
      exact .childClique c ne (vis c v a) hc a b

end K5Audit
#print axioms K5Audit.exact_labeled_view
