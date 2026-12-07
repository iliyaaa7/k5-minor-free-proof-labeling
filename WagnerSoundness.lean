import GlobalSoundness
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace K5Audit.Local
open Target

/-- A graph supported on at most eight vertices with degree at most three
    cannot contain five pairwise adjacent disjoint branch sets. -/
theorem subcubic_eight_minor_free {n : Nat} (G : SimpleGraph (Fin n))
    (support : Finset (Fin n)) (small : support.card ≤ 8)
    (inside : ∀ ⦃u v⦄, G.Adj u v → u ∈ support ∧ v ∈ support)
    (degree : ∀ u, ∃ N : Finset (Fin n), N.card ≤ 3 ∧ ∀ v, G.Adj u v → v ∈ N) :
    ¬ HasK5Minor G := by
  classical
  rintro ⟨B, nonempty, disjoint, connected, adjacent⟩
  have two : ∀ i, 2 ≤ (B i).card := by
    intro i
    by_contra! smallBranch
    have one : (B i).card = 1 := by
      have p := Finset.card_pos.mpr (nonempty i)
      omega
    obtain ⟨x,hx⟩ := Finset.card_eq_one.mp one
    obtain ⟨N, bound, nmem⟩ := degree x
    have exits : ∀ j : {j : Fin 5 // j ≠ i}, ∃ y ∈ B j.val, y ∈ N := by
      intro j
      obtain ⟨u,hu,y,hy,e⟩ := adjacent i j.val j.property.symm
      have hux : u = x := by simpa [hx] using hu
      subst u
      exact ⟨y,hy,nmem y e⟩
    choose y hy hn using exits
    have inj : Function.Injective (fun j => (⟨y j, hn j⟩ : N)) := by
      intro a b eq
      apply Subtype.ext
      by_contra ne
      have he : y a = y b := congrArg Subtype.val eq
      exact Finset.disjoint_left.mp (disjoint a.val b.val ne) (hy a) (he.symm ▸ hy b)
    have count := Fintype.card_le_of_injective _ inj
    have source : Fintype.card {j : Fin 5 // j ≠ i} = 4 := by
      rw [Fintype.card_subtype_compl]
      simp
    rw [source, Fintype.card_coe] at count
    omega
  have inSupport : ∀ i, B i ⊆ support := by
    intro i x hx
    obtain ⟨y,hy,ne⟩ := Finset.exists_ne_of_one_lt_card (show 1 < (B i).card by have := two i; omega) x
    have walk := connected i y hy x hx
    cases walk with
    | refl _ => exact (ne rfl).elim
    | tail _ edge _ => exact (inside edge).2
  let vertices := (Finset.univ : Finset (Fin 5)).biUnion B
  have verticesInside : vertices ⊆ support := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact inSupport i hi
  have cardEq : vertices.card = ∑ i : Fin 5, (B i).card := by
    apply Finset.card_biUnion
    intro i _ j _ ne
    exact disjoint i j ne
  have min : 10 ≤ ∑ i : Fin 5, (B i).card := by
    calc
      10 = ∑ _ : Fin 5, (2 : Nat) := by decide
      _ ≤ _ := Finset.sum_le_sum (fun i _ => two i)
  have max := Finset.card_le_card verticesInside
  omega


def planarSide {n : Nat} (label : Fin n → Bits) (u : Fin n) : Prop :=
  (label u).head? = some false

private def wagnerSide {n : Nat} (label : Fin n → Bits) (u : Fin n) : Prop :=
  (label u).head? = some true

/-- External soundness contract for the planar certificate and numbering wrapper. -/
def PlanarModeSound (planar : PlanarVerifier) : Prop :=
  ∀ (n : Nat) (H : SimpleGraph (Fin n)) (I : Fin n → Nat),
    Function.Injective I → ∀ (support : Fin n → Prop) (label : Fin n → Bits),
    (∀ ⦃u v⦄, H.Adj u v → support u ∧ support v) →
    (∀ v, support v → planarSide label v) →
    (∀ v, support v → ∃ messages,
      checkTorso planar (I v) (label v) messages = true ∧
      ∀ x l, (x,l) ∈ messages ↔ ∃ u, I u = x ∧ H.Adj v u ∧ l = label u) →
    ¬ HasK5Minor H

theorem torso_sound_of_planar (planar : PlanarVerifier) (planarSound : PlanarModeSound planar) :
    TorsoSound (checkTorso planar) := by
  classical
  intro n H I injective support labels inside accept model
  let L := fun u => support u ∧ planarSide labels u
  let R := fun u => support u ∧ wagnerSide labels u
  have covers (u v : Fin n) (e : H.Adj u v) : (L u ∧ L v) ∨ (R u ∧ R v) := by
    obtain ⟨su,sv⟩ := inside e
    obtain ⟨ms,run,exactly⟩ := accept u su
    have mem := (exactly (I v) (labels v)).mpr ⟨v,rfl,e,rfl⟩
    cases mode : labels u with
    | nil => simp [mode,checkTorso] at run
    | cons first payload =>
      cases first
      · rw [mode] at run
        exact Or.inl ⟨⟨su,by simp [planarSide,mode]⟩,
          ⟨sv,planar_neighbor_mode run _ mem⟩⟩
      · rw [mode] at run
        obtain ⟨_,_,_,_,_,matchLabel⟩ := wagner_acceptance run
        have eq : labels v = true :: payload := matchLabel _ mem
        exact Or.inr ⟨⟨su,by simp [wagnerSide,mode]⟩,
          ⟨sv,by simp [wagnerSide,eq]⟩⟩
  have noOverlap (x : Fin n) (l : L x) (r : R x) : False := by
    have a := l.2
    have b := r.2
    unfold planarSide at a
    unfold wagnerSide at b
    rw [a] at b
    contradiction
  rcases cliqueSum_localizes L R covers (fun x _ h _ _ => (noOverlap x h.1 h.2).elim) model
    with left | right
  · apply planarSound n (Side H L) I injective L labels (@fun _ _ e => e.2)
      (fun _ h => h.2) _ left
    intro v hv
    obtain ⟨ms,run,exactly⟩ := accept v hv.1
    refine ⟨ms,run,fun x l => ?_⟩
    rw [exactly]
    constructor
    · rintro ⟨u,i,e,lab⟩
      rcases covers v u e with yes | no
      · exact ⟨u,i,⟨e,yes⟩,lab⟩
      · exact (noOverlap v hv no.1).elim
    · rintro ⟨u,i,e,lab⟩
      exact ⟨u,i,e.1,lab⟩
  · obtain ⟨B,nonempty,disjoint,connected,joined⟩ := right
    have sameOnEdge {u v : Fin n} (e : (Side H R).Adj u v) : labels v = labels u := by
      obtain ⟨ms,run,exactly⟩ := accept u e.2.1.1
      have mem := (exactly (I v) (labels v)).mpr ⟨v,rfl,e.1,rfl⟩
      have mode := e.2.1.2
      cases h : labels u with
      | nil => simp [wagnerSide,h] at mode
      | cons b tail =>
        have bTrue : b = true := by simpa [wagnerSide,h] using mode
        subst b
        rw [h] at run
        obtain ⟨_,_,_,_,_,matchLabel⟩ := wagner_acceptance run
        exact matchLabel _ mem
    have sameOnWalk {x y : Fin n} {S : Finset (Fin n)} (w : InWalk (Side H R) S x y) :
        labels y = labels x := by
      induction w with
      | refl _ => rfl
      | tail _ e _ ih => exact (sameOnEdge e).trans ih
    obtain ⟨x,hx,y,hy,edge⟩ := joined 0 1 (by decide)
    have rX := edge.2.1
    have allSame (i : Fin 5) (z : Fin n) (hz : z ∈ B i) : labels z = labels x := by
      by_cases hi : i = 0
      · subst i
        exact sameOnWalk (connected 0 x hx z hz)
      · obtain ⟨a,ha,b,hb,e⟩ := joined 0 i (Ne.symm hi)
        exact (sameOnWalk (connected i b hb z hz)).trans
          ((sameOnEdge e).trans (sameOnWalk (connected 0 x hx a ha)))
    let S := fun z => R z ∧ labels z = labels x
    let restricted := Side H S
    have minor : HasK5Minor restricted := by
      refine ⟨B,nonempty,disjoint,?_,?_⟩
      · intro i a ha b hb
        have w := connected i a ha b hb
        clear hb
        induction w with
        | refl ha => exact .refl ha
        | @tail y z walk last hz ih =>
          have hy : y ∈ B i := by
            cases walk with
            | refl hy => exact hy
            | tail _ _ hy => exact hy
          exact .tail ih ⟨last.1,⟨last.2.1,allSame i _ hy⟩,
            ⟨last.2.2,allSame i _ hz⟩⟩ hz
      · intro i j ne
        obtain ⟨a,ha,b,hb,e⟩ := joined i j ne
        exact ⟨a,ha,b,hb,e.1,⟨e.2.1,allSame i a ha⟩,⟨e.2.2,allSame j b hb⟩⟩
    obtain ⟨ms,run,_⟩ := accept x rX.1
    have mode := rX.2
    cases labelX : labels x with
    | nil => simp [wagnerSide,labelX] at mode
    | cons b payload =>
      have bTrue : b = true := by simpa [wagnerSide,labelX] using mode
      subst b
      rw [labelX] at run
      obtain ⟨ids, parsed, len, _, _, _⟩ := wagner_acceptance run
      let small := (Finset.univ : Finset (Fin n)).filter (fun z => I z ∈ ids)
      have smallBound : small.card ≤ 8 := by
        have incl : small.image I ⊆ ids.toFinset := by
          intro k hk
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hk
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp hz).2
        rw [← Finset.card_image_of_injective small injective]
        exact (Finset.card_le_card incl).trans (by simpa [len] using List.toFinset_card_le ids)
      have wagnerAt {z : Fin n} (hz : S z) :
          I z ∈ ids ∧ ∃ ms : List (Nat × Bits), ms.length = 3 ∧
            ∀ v, H.Adj z v → (I v,labels v) ∈ ms := by
        obtain ⟨view,ok,exactly⟩ := accept z hz.1.1
        have lab := hz.2.trans labelX
        rw [lab] at ok
        obtain ⟨other,ho,_,member,lenView,_⟩ := wagner_acceptance ok
        have eq := Option.some.inj (ho.symm.trans parsed)
        exact ⟨eq ▸ member, view, lenView, fun v e =>
          (exactly (I v) (labels v)).mpr ⟨v,rfl,e,rfl⟩⟩
      apply subcubic_eight_minor_free restricted small smallBound _ _ minor
      · intro u v e
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(wagnerAt e.2.1).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,(wagnerAt e.2.2).1⟩⟩
      · intro u
        let N := (Finset.univ : Finset (Fin n)).filter (restricted.Adj u)
        refine ⟨N, ?_, fun v e => Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
        by_cases su : S u
        · obtain ⟨_,view,hv,member⟩ := wagnerAt su
          have incl : N.image I ⊆ (view.map Prod.fst).toFinset := by
            intro k hk
            obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hk
            have rep := member v (Finset.mem_filter.mp hv').2.1
            exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,rep,rfl⟩)
          rw [← Finset.card_image_of_injective N injective]
          exact (Finset.card_le_card incl).trans (by simpa [hv] using List.toFinset_card_le (view.map Prod.fst))
        · have empty : N = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr
            (fun v hv => su (Finset.mem_filter.mp hv).2.2.1)
          simp [empty]

theorem accepted_is_minor_free_of_planar {n : Nat} (planar : PlanarVerifier)
    (planarSound : PlanarModeSound planar) (G : SimpleGraph (Fin n))
    (dec : DecidableRel G.Adj) (I : Fin n → Nat) (injective : Function.Injective I)
    (bits : Fin n → Bits) (accepted : AcceptAll (verifier planar) G dec I bits) :
    ¬ HasK5Minor G :=
  accepted_is_minor_free planar (torso_sound_of_planar planar planarSound) G dec I injective bits accepted

#print axioms accepted_is_minor_free_of_planar
end K5Audit.Local
