import ObstructionAssembly
import K33BookParity

namespace K5Audit.Local

open Target

private theorem map_minor {n m : Nat} {W : Type} {G : SimpleGraph (Fin n)} {J : SimpleGraph W}
    (f : Fin n ↪ Fin m) (h : ContainsMinor G J) : ContainsMinor (G.map f) J := by
  obtain ⟨B,nonempty,disjoint,conn,contact⟩ := h
  have edge {u v} (e : G.Adj u v) : (G.map f).Adj (f u) (f v) := ⟨u,v,e,rfl,rfl⟩
  have walk {S : Finset (Fin n)} {x y : Fin n} (p : InWalk G S x y) :
      InWalk (G.map f) (S.map f) (f x) (f y) := by
    induction p with
    | refl h => exact .refl (Finset.mem_map.mpr ⟨_,h,rfl⟩)
    | tail _ e h ih => exact .tail ih (edge e) (Finset.mem_map.mpr ⟨_,h,rfl⟩)
  refine ⟨fun i => (B i).map f,fun i => (nonempty i).map,?_,?_,?_⟩
  · intro i j ne
    exact (Finset.disjoint_map f).mpr (disjoint i j ne)
  · intro i x hx y hy
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    exact walk (conn i u hu v hv)
  · intro i j adjacent
    obtain ⟨u,hu,v,hv,uv⟩ := contact i j adjacent
    exact ⟨f u,Finset.mem_map.mpr ⟨u,hu,rfl⟩,f v,Finset.mem_map.mpr ⟨v,hv,rfl⟩,edge uv⟩

/-- The finite drawings used in normalization certify absence of both
minor obstructions, with no planarity hypothesis. -/
theorem obstruction_book_planarity :
    WagnerRepair.EightVertexBookPlanarity SupportedObstructionPlanarity := by
  classical
  intro n H S emb edge rank page vertices valid support injective noCross
  let loc (v : Fin n) : Fin (8+n) :=
    if h : ∃ i, emb i = v then ⟨(rank (Classical.choose h)).val,by have := (rank (Classical.choose h)).isLt; omega⟩
    else ⟨8+v.val,by have := v.isLt; omega⟩
  have point (i : Fin 8) : (loc (emb i)).val = (rank i).val := by
    have h : ∃ j, emb j = emb i := ⟨i,rfl⟩
    have same := emb.injective (Classical.choose_spec h)
    simp only [loc,dif_pos h,same]
  have away (v : Fin n) (h : ¬ ∃ i, emb i = v) : (loc v).val = 8+v.val := by
    simp only [loc,dif_neg h]
  have locInj : Function.Injective loc := by
    intro u v same
    have eq := congrArg Fin.val same
    by_cases hu : ∃ i, emb i = u <;> by_cases hv : ∃ i, emb i = v
    · obtain ⟨i,rfl⟩ := hu
      obtain ⟨j,rfl⟩ := hv
      rw [point,point] at eq
      exact congrArg emb (injective (Fin.ext eq))
    · obtain ⟨i,rfl⟩ := hu
      rw [point,away v hv] at eq
      have := (rank i).isLt
      omega
    · obtain ⟨i,rfl⟩ := hv
      rw [away u hu,point] at eq
      have := (rank i).isLt
      omega
    · rw [away u hu,away v hv] at eq
      exact Fin.ext (by omega)
  let f : Fin n ↪ Fin (8+n) := ⟨loc,locInj⟩
  let Q := H.map f
  let P (k : Bool) (i j : Nat) :=
    ∃ a b : Fin 8, rank a < rank b ∧
      (rank a).val = min i j ∧ (rank b).val = max i j ∧
      H.Adj (emb a) (emb b) ∧ page a b = k
  have pages (i j : Fin (8+n)) : Q.Adj i j ↔ P false i.val j.val ∨ P true i.val j.val := by
    constructor
    · rintro ⟨u,v,uv,rfl,rfl⟩
      obtain ⟨a,rfl⟩ := vertices u (support uv).1
      obtain ⟨b,rfl⟩ := vertices v (support uv).2
      have aneb : rank a ≠ rank b := fun h => H.ne_of_adj uv (congrArg emb (injective h))
      change P false (loc (emb a)).val (loc (emb b)).val ∨ P true (loc (emb a)).val (loc (emb b)).val
      rw [point,point]
      have ordered (x y : Fin 8) (xy : rank x < rank y) (e : H.Adj (emb x) (emb y)) :
          P false (rank x).val (rank y).val ∨ P true (rank x).val (rank y).val := by
        have le : (rank x).val ≤ (rank y).val := Nat.le_of_lt xy
        cases h : page x y
        · exact Or.inl ⟨x,y,xy,(min_eq_left le).symm,(max_eq_right le).symm,e,h⟩
        · exact Or.inr ⟨x,y,xy,(min_eq_left le).symm,(max_eq_right le).symm,e,h⟩
      rcases lt_or_gt_of_ne aneb with forward | backward
      · exact ordered a b forward uv
      · simpa only [P,min_comm,max_comm] using ordered b a backward (H.symm uv)
    · intro h
      have reverse (k : Bool) (h : P k i.val j.val) : Q.Adj i j := by
        obtain ⟨a,b,_,left,right,e,_⟩ := h
        change (H.map f).Adj i j
        by_cases order : i.val ≤ j.val
        · refine ⟨emb a,emb b,e,Fin.ext ?_,Fin.ext ?_⟩
          · change (loc (emb a)).val = i.val
            rwa [point, ← min_eq_left order]
          · change (loc (emb b)).val = j.val
            rwa [point, ← max_eq_right order]
        · have rev : j.val ≤ i.val := by omega
          refine ⟨emb b,emb a,H.symm e,Fin.ext ?_,Fin.ext ?_⟩
          · change (loc (emb b)).val = i.val
            rwa [point, ← max_eq_left rev]
          · change (loc (emb a)).val = j.val
            rwa [point, ← min_eq_right rev]
      exact h.elim (reverse false) (reverse true)
  have disjoint (color : Bool) (i j k l : Nat) : ¬ Crossing (P color) i j k l := by
    rintro ⟨ij,jk,kl,⟨a,b,_,ra,rb,ab,ap⟩,⟨c,d,_,rc,rd,cd,cp⟩⟩
    have ik : i ≤ k := by omega
    have jl : j ≤ l := by omega
    rw [min_eq_left ik] at ra
    rw [max_eq_right ik] at rb
    rw [min_eq_left jl] at rc
    rw [max_eq_right jl] at rd
    apply noCross a b c d (valid a b ab) (valid c d cd) _ _ _ (ap.trans cp.symm)
    · change (rank a).val < (rank c).val
      omega
    · change (rank c).val < (rank b).val
      omega
    · change (rank b).val < (rank d).val
      omega
  exact ⟨⟨fun minor => TwoPageParity.twoPageSound _ Q _ _ pages (disjoint false) (disjoint true)
      (map_minor f (J := ⊤) minor),
    fun minor => TwoPageParity.twoPageK33Sound Q _ _ pages (disjoint false) (disjoint true)
      (map_minor f minor)⟩,support⟩

theorem logarithmicK5PLS_of_wagner_source_and_connected_geometry
    (source : WagnerSourceExistence SupportedObstructionPlanarity)
    (core : ConnectedTriangleGlue SupportedObstructionPlanarity)
    (unfolding : ∀ {n : Nat} (H : SimpleGraph (Fin n)) (S : Fin n → Prop),
      SupportedObstructionPlanarity H S → ContourPlanarity H S) : logarithmicK5PLS :=
  logarithmicK5PLS_of_obstruction_model source obstruction_book_planarity core unfolding

#print axioms obstruction_book_planarity
#print axioms logarithmicK5PLS_of_wagner_source_and_connected_geometry
end K5Audit.Local
