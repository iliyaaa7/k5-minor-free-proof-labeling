import RouteRealization
import WagnerPaths

namespace K5Audit.Local
open SimpleGraph

/-- Inputs to the choice of walks. The exceptional torso is specified by
its Wagner embedding and by preservation of every edge other than
possibly the parent-adhesion pair in its routing graph. -/
structure LinkLayout {n : Nat} {T : Type} (G : SimpleGraph (Fin n))
    extends RouteLayout (T := T) G where
  linked_adhesion : ∀ t, linked t = true → adhesion t = {first t,second t}
  unlinked_ends : ∀ t, linked t = false → first t = second t
  margin_connected : ∀ t, ((proxy t).induce {v | home v = t}).Connected
  exceptional : ∀ t, kind t = .wagner → linked t = true →
    ∃ (emb : Fin 8 ↪ Fin n) (x y : Fin 8),
      emb x = first t ∧ emb y = second t ∧ K5Audit.wagnerAdj x y = true ∧
      (∀ i, home (emb i) = t ∨ emb i ∈ adhesion t) ∧
      ∀ u v, K5Audit.wagnerAdj u v = true → s(u,v) ≠ s(x,y) → (proxy t).Adj (emb u) (emb v)

namespace LinkLayout
variable {n : Nat} {T : Type} {G : SimpleGraph (Fin n)} (D : LinkLayout (T := T) G)

theorem within_margin (t : T) (u v : Fin n) (hu : D.home u = t) (hv : D.home v = t) :
    ∃ p : (D.proxy t).Walk u v, ∀ w ∈ p.support, D.home w = t := by
  let S : Set (Fin n) := {w | D.home w = t}
  obtain ⟨p⟩ := (D.margin_connected t) (⟨u,hu⟩ : S) (⟨v,hv⟩ : S)
  let f : (D.proxy t).induce S →g D.proxy t := ⟨Subtype.val,fun h => h⟩
  refine ⟨p.map f,?_⟩
  intro w hw
  rw [Walk.support_map] at hw
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
  exact z.property

private theorem paths (t : T) :
    ∃ p q : (D.proxy t).Walk (D.first t) (D.second t),
      (∀ v ∈ p.support, D.home v = t ∨ v = D.first t ∨ v = D.second t) ∧
      (∀ v ∈ q.support, D.home v = t ∨ v = D.first t ∨ v = D.second t) ∧
      (D.kind t = .wagner → ∀ e ∈ p.edges, e ∉ q.edges) := by
  by_cases link : D.linked t = true
  · have adhesion := D.linked_adhesion t link
    cases kind : D.kind t with
    | planar =>
      obtain ⟨u,hu,left⟩ := D.boundary_contact t (D.first t) (by simp [adhesion])
      obtain ⟨v,hv,right⟩ := D.boundary_contact t (D.second t) (by simp [adhesion])
      obtain ⟨p,hp⟩ := D.within_margin t u v hu hv
      let path := Walk.cons ((D.proxy t).symm left) (p.concat right)
      have inside (w : Fin n) (mem : w ∈ path.support) :
          D.home w = t ∨ w = D.first t ∨ w = D.second t := by
        simp only [path,Walk.support_cons,Walk.support_concat,List.concat_eq_append,
          List.mem_cons,List.mem_append,List.mem_singleton,List.not_mem_nil,or_false] at mem
        rcases mem with h | hm | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (hp w hm)
        · exact Or.inr (Or.inr h)
      exact ⟨path,path,inside,inside,by simp [kind]⟩
    | wagner =>
      obtain ⟨emb,x,y,ex,ey,edge,contains,other⟩ := D.exceptional t kind link
      obtain ⟨p,q,hp,hq,disjoint⟩ := wagner_proxy_walks (D.proxy t) emb edge other
      have inside (w : Fin n) (range : w ∈ Set.range emb) :
          D.home w = t ∨ w = D.first t ∨ w = D.second t := by
        obtain ⟨i,rfl⟩ := range
        rcases contains i with hm | ha
        · exact Or.inl hm
        · exact Or.inr (by simpa [adhesion] using ha)
      exact ⟨p.copy ex ey,q.copy ex ey,
        fun w hw => inside w (hp w (by simpa using hw)),
        fun w hw => inside w (hq w (by simpa using hw)),
        fun _ e h => by simpa using disjoint e (by simpa using h)⟩
  · have equal := D.unlinked_ends t (Bool.eq_false_iff.mpr link)
    let empty := (Walk.nil : (D.proxy t).Walk (D.first t) (D.first t)).copy rfl equal
    have inside (w : Fin n) (mem : w ∈ empty.support) :
        D.home w = t ∨ w = D.first t ∨ w = D.second t :=
      Or.inr (Or.inl (by simpa [empty] using mem))
    exact ⟨empty,empty,inside,inside,by simp [empty]⟩

noncomputable def toRouteSystem : RouteSystem (T := T) G := by
  classical
  choose p q hp hq disjoint using D.paths
  exact { toRouteLayout := D.toRouteLayout
          left := p
          right := q
          left_inside := hp
          right_inside := hq
          split_paths := disjoint
          margin_walk := D.within_margin }

noncomputable def toExpanded : ExpandedDecomposition (T := T) G :=
  D.toRouteSystem.toExpanded

#print axioms toExpanded
end LinkLayout
end K5Audit.Local
