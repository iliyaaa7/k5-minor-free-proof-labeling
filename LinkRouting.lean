import TriangleAbsorber

namespace K5Audit.Triangle

variable {V : Type*}
variable {H E : V → V → Prop} {M : Finset V}

/-- Endpoint form of the detour: both endpoints can be on the triangle.
This is the case used in the first paragraph of Lemma 4.5. -/
theorem detour_between_boundary {S B : Finset V} {x y : V}
    (conn : Connected E B) (touch : ∀ a ∈ S, ∃ b ∈ B, E a b)
    (symm : ∀ a b, E a b → E b a) (hx : x ∈ S) (hy : y ∈ S)
    (hBM : B ⊆ M) : Replaced E M x y := by
  obtain ⟨a, ha, hxa⟩ := touch x hx
  obtain ⟨b, hb, hyb⟩ := touch y hy
  exact Or.inr ⟨a, hBM ha, b, hBM hb, hxa,
    (conn a ha b hb).mono hBM, symm y b hyb⟩

/-- The parent adhesion is a clique, so one of the two full bridges
misses it. This derives the margin-bridge input from the planar
two-bridge conclusion and the partition of the bag. Here V is the bag. -/
theorem margin_bridge_of_two {S A : Finset V}
    (cover : ∀ v, v ∉ A → v ∈ M) (cliqueA : Clique H A)
    (two : ∃ D₁ D₂ : Finset V, FullBridge H S D₁ ∧ FullBridge H S D₂ ∧
        (∀ v ∈ D₁, v ∉ D₂)) : ∃ B, FullBridge H S B ∧ B ⊆ M := by
  obtain ⟨D₁,D₂,h₁,h₂,dis⟩ := two
  rcases choose_avoiding cliqueA h₁ h₂ dis with avoid | avoid
  · exact ⟨D₁,h₁,fun _ hv => cover _ (avoid _ hv)⟩
  · exact ⟨D₂,h₂,fun _ hv => cover _ (avoid _ hv)⟩

/-- Given the two full bridges supplied by Lemma 4.3, and the origin
of missing edges, connectivity transfers from the torso to Gamma. -/
theorem link_margin_connected (tri : Finset V → Prop)
    (symH : ∀ x y, H x y → H y x) (symE : ∀ x y, E x y → E y x)
    (clique : ∀ S, tri S → Clique H S)
    (two : ∀ S, tri S → ∃ D₁ D₂ : Finset V,
      FullBridge H S D₁ ∧ FullBridge H S D₂ ∧ (∀ v ∈ D₁, v ∉ D₂))
    (missing : ∀ x ∈ M, ∀ y, H x y → ¬ E x y →
      ∃ S, tri S ∧ x ∈ S ∧ y ∈ S)
    (A : Finset V) (cover : ∀ v, v ∉ A → v ∈ M) (cliqueA : Clique H A)
    (conn : Connected H M) : Connected E M := by
  intro x hx y hy
  have walk := conn x hx y hy
  clear hy
  induction walk with
  | refl hm => exact .refl hm
  | @tail a b w he hz ih =>
    classical
    have hw := w.end_mem
    by_cases edge : E a b
    · exact .tail ih edge hz
    · obtain ⟨S,hs,ha,hb⟩ := missing _ hw _ he edge
      obtain ⟨B,hB,hBM⟩ := margin_bridge_of_two cover cliqueA (two S hs)
      have abs := triangle_absorber H E M tri symH symE clique two missing S B hs hB hBM
      exact ih.append (replaced_walk hw hz
        (detour_between_boundary abs.1 abs.2.1 symE ha hb hBM))

/-- A child link cannot supply its parent link's missing endpoint pair.
Sanity (Lemma 4.1) gives a child adhesion vertex outside the parent
adhesion. Every vertex of a child supplying this exact pair would be
one of the two parent adhesion vertices. -/
theorem parent_pair_missing [DecidableEq V] {A : Finset V} {x y : V} {real : V → V → Prop}
    (hx : x ∈ A) (hy : y ∈ A) (nonreal : ¬ real x y)
    (link : Finset V → Prop)
    (escapes : ∀ C, link C → ∃ z ∈ C, z ∉ A) :
    ¬ (real x y ∨ ∃ C, link C ∧ C = {x, y}) := by
  rintro (hr | ⟨C,hC,rfl⟩)
  · exact nonreal hr
  · obtain ⟨z,hz,out⟩ := escapes _ hC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact out hx
    · exact out hy

end K5Audit.Triangle
#print axioms K5Audit.Triangle.link_margin_connected
