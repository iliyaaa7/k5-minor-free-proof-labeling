import Mathlib.Combinatorics.SimpleGraph.Path

namespace K5Audit

variable {V T : Type}

/-- An input route can travel on a real edge or request a replacement from a
lower-ranked provider. Every visited vertex belongs to the current zone. -/
inductive RoutedWalk (G : SimpleGraph V) (jump : T → V → V → Prop)
    (level : T → Nat) (zone : T → Set V) (t : T) : V → V → Prop
  | nil {x : V} : x ∈ zone t → RoutedWalk G jump level zone t x x
  | real {x y z : V} :
      x ∈ zone t → G.Adj x y → RoutedWalk G jump level zone t y z →
      RoutedWalk G jump level zone t x z
  | virtual {x y z : V} (provider : T) :
      level provider < level t → zone provider ⊆ zone t → jump provider x y →
      RoutedWalk G jump level zone t y z → RoutedWalk G jump level zone t x z

theorem RoutedWalk.expands {G : SimpleGraph V} {jump : T → V → V → Prop}
    {level : T → Nat} {zone : T → Set V}
    (recipe : ∀ t x y, jump t x y → RoutedWalk G jump level zone t x y)
    {t : T} {x y : V} (route : RoutedWalk G jump level zone t x y) :
    ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ zone t := by
  have build : ∀ n (t : T), level t ≤ n → ∀ x y, RoutedWalk G jump level zone t x y →
      ∃ p : G.Walk x y, ∀ v ∈ p.support, v ∈ zone t := by
    intro n
    induction n with
    | zero =>
      intro t ht x y route
      induction route with
      | nil hx => exact ⟨.nil,by simpa using hx⟩
      | real hx e _ ih =>
        obtain ⟨p,hp⟩ := ih
        exact ⟨.cons e p,by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | rest
          · exact hx
          · exact hp v rest⟩
      | virtual provider lower sub edge _ _ => omega
    | succ n ih =>
      intro t ht x y route
      induction route with
      | nil hx => exact ⟨.nil,by simpa using hx⟩
      | real hx e _ tails =>
        obtain ⟨p,hp⟩ := tails
        exact ⟨.cons e p,by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | rest
          · exact hx
          · exact hp v rest⟩
      | @virtual x y z provider lower sub edge _ tails =>
        obtain ⟨p,hp⟩ := ih provider (by omega) x y (recipe provider x y edge)
        obtain ⟨q,hq⟩ := tails
        refine ⟨p.append q, ?_⟩
        intro v hv
        rcases (SimpleGraph.Walk.mem_support_append_iff p q).mp hv with inP | inQ
        · exact sub (hp v inP)
        · exact hq v inQ
  exact build (level t) t (Nat.le_refl _) x y route

theorem RoutedWalk.expands_to_path {G : SimpleGraph V} {jump : T → V → V → Prop}
    {level : T → Nat} {zone : T → Set V}
    (recipe : ∀ t x y, jump t x y → RoutedWalk G jump level zone t x y)
    {t : T} {x y : V} (route : RoutedWalk G jump level zone t x y) :
    ∃ p : G.Walk x y, p.IsPath ∧ ∀ v ∈ p.support, v ∈ zone t := by
  classical
  obtain ⟨p,hp⟩ := route.expands recipe
  exact ⟨p.bypass,p.bypass_isPath,fun v hv => hp v (p.support_bypass_subset hv)⟩

private theorem induce_reachable_of_support (G : SimpleGraph V) (zone : Set V)
    {u v : V} (p : G.Walk u v) (allowed : ∀ w ∈ p.support, w ∈ zone) :
    (G.induce zone).Reachable ⟨u,allowed u p.start_mem_support⟩
      ⟨v,allowed v p.end_mem_support⟩ := by
  induction p with
  | nil => exact ⟨.nil⟩
  | cons edge p ih =>
    obtain ⟨q⟩ := ih (fun w hw => allowed w (List.mem_cons_of_mem _ hw))
    refine ⟨.cons ?_ q⟩
    exact edge

/-- Expanded paths lying in the cone connect the margin. A path to a boundary
vertex may leave the cone at its last step and thereby certifies a contact. -/
theorem carrier_of_expanded_paths (G : SimpleGraph V) (cone margin boundary : Set V)
    (root : V) (rootIn : root ∈ cone)
    (marginPaths : ∀ v ∈ margin, ∃ p : G.Walk root v, ∀ w ∈ p.support, w ∈ cone)
    (boundaryOutside : ∀ a ∈ boundary, a ∉ cone)
    (boundaryPaths : ∀ a ∈ boundary, ∃ p : G.Walk root a,
      ∀ w ∈ p.support, w ≠ a → w ∈ cone) :
    ∃ carrier : Set V, root ∈ carrier ∧ margin ⊆ carrier ∧ carrier ⊆ cone ∧
      (G.induce carrier).Connected ∧
      ∀ a ∈ boundary, ∃ v ∈ carrier, G.Adj a v := by
  classical
  let root' : cone := ⟨root,rootIn⟩
  let H := G.induce cone
  let component := H.connectedComponentMk root'
  let carrier : Set V := Subtype.val '' component.supp
  have membership {v : V} (hv : v ∈ cone) (reach : H.Reachable root' ⟨v,hv⟩) :
      v ∈ carrier := by
    refine ⟨⟨v,hv⟩,?_ ,rfl⟩
    exact (component.mem_supp_iff _).mpr (SimpleGraph.ConnectedComponent.sound reach.symm)
  refine ⟨carrier,membership rootIn (by rfl),?_,?_,?_,?_⟩
  · intro v hm
    obtain ⟨p,hp⟩ := marginPaths v hm
    exact membership (hp v p.end_mem_support) (induce_reachable_of_support G cone p hp)
  · rintro v ⟨u,_,rfl⟩
    exact u.property
  · let f : H.induce component.supp →g G.induce carrier :=
      { toFun := fun u => ⟨u.val.val,⟨u.val,u.property,rfl⟩⟩
        map_rel' := fun edge => edge }
    have onto : Function.Surjective f := by
      rintro ⟨v,u,hu,rfl⟩
      exact ⟨⟨u,hu⟩,rfl⟩
    exact component.connected_induce_supp.map f onto
  · intro a ha
    obtain ⟨p,hp⟩ := boundaryPaths a ha
    have allowed (w : V) (hw : w ∈ p.bypass.reverse.support) (ne : w ≠ a) :
        w ∈ cone := by
      rw [SimpleGraph.Walk.support_reverse,List.mem_reverse] at hw
      exact hp w (p.support_bypass_subset hw) ne
    have distinct : p.bypass.reverse.support.Nodup := by
      rw [SimpleGraph.Walk.support_reverse]
      exact List.nodup_reverse.mpr p.bypass_isPath.support_nodup
    generalize hRev : p.bypass.reverse = rev at allowed distinct
    clear hRev
    cases rev with
    | nil => exact (boundaryOutside _ ha rootIn).elim
    | @cons _ v _ edge rest =>
      have noEndpoint : a ∉ rest.support := (List.nodup_cons.mp distinct).1
      have inside (w : V) (hw : w ∈ rest.support) : w ∈ cone :=
        allowed w (List.mem_cons_of_mem _ hw) (fun eq => noEndpoint (eq ▸ hw))
      have reach := induce_reachable_of_support G cone rest inside
      exact ⟨v,membership (inside v rest.start_mem_support) reach.symm,edge⟩

#print axioms carrier_of_expanded_paths
#print axioms RoutedWalk.expands_to_path
end K5Audit
