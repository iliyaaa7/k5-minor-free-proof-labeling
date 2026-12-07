import SplitRootedBags
import ChordReplacement
import ReplacementCones

namespace K5Audit.Local.WagnerRepair

variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : ForestBags (T := T) G)
    (pivot : T)

/-- The chord repair applied directly to a forest produced by component
splitting. Its output uses rooted bags so that it can be split again. -/
noncomputable def repairForest (emb : Fin 8 ↪ Fin n) (a b : Fin 8)
    (chord : chordEdge a b = true)
    (vertices : ∀ v, D.bag pivot v ↔ v ∈ Set.range emb)
    (adj : ∀ i j, (D.torso pivot).Adj (emb i) (emb j) ↔ deleteEdge a b i j = true) :
    ChordTorso D.toRooted pivot :=
  ChordTorso.ofChord emb a b chord
    (fun v => (D.toRaw.mem_bagFinset pivot v).trans (vertices v))
    (fun i j => by rw [D.toRooted_torso]; exact adj i j)

theorem repair_preserves_cone (C : ChordTorso D.toRooted pivot) (t : T) :
    C.refined.raw.cone (.inl t) = D.cone t :=
  (C.replacement.old_cone_eq t).trans (D.toRooted_cone t)

theorem repair_preserves_contact (C : ChordTorso D.toRooted pivot)
    (contact : ∀ t a, a ∈ D.adhesion t → ∃ v ∈ D.cone t, G.Adj v a)
    (t : T) (a : Fin n) (ha : a ∈ C.refined.adhesion (.inl t)) :
    ∃ v ∈ C.refined.raw.cone (.inl t), G.Adj v a := by
  rw [C.replacement.rooted_adhesion_old t,D.toRaw.toRooted_adhesion t] at ha
  rw [repair_preserves_cone]
  exact contact t a ha

#print axioms repairForest
#print axioms repair_preserves_cone
#print axioms repair_preserves_contact
end K5Audit.Local.WagnerRepair
