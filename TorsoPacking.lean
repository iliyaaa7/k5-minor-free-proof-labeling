import ProxyBridges
import Mathlib.Data.List.FinRange

namespace K5Audit.Local
open Target SimpleGraph

private def wagnerNeighbors (i : Fin 8) : List (Fin 8) :=
  [⟨(i.val+1)%8,by omega⟩,⟨(i.val+7)%8,by omega⟩,⟨(i.val+4)%8,by omega⟩]

private theorem neighbor_mem : ∀ i j, j ∈ wagnerNeighbors i ↔ K5Audit.wagnerAdj i j = true := by
  decide

private theorem neighbors_distinct : ∀ i, (wagnerNeighbors i).Nodup := by decide

private theorem indices (i : Fin 8) : (wagnerNeighbors i).map Fin.val = wagnerPositions i.val := rfl

private theorem find_index {f : Fin 8 → Nat} (inj : Function.Injective f) (i : Fin 8) :
    (List.ofFn f).idxOf? (f i) = some i.val := by
  rw [List.idxOf?,List.findIdx?_eq_some_iff_getElem]
  refine ⟨by simp,by simp only [List.getElem_ofFn,beq_iff_eq,Fin.eta],?_⟩
  intro j h
  simp only [List.getElem_ofFn,beq_iff_eq,not_true_eq_false,beq_eq_false_iff_ne]
  intro equal
  have eq : j = i.val := congrArg Fin.val (inj equal)
  omega

private theorem expected_ids (f : Fin 8 → Nat) (js : List (Fin 8)) :
    (js.map Fin.val).mapM (fun j => (List.ofFn f)[j]?) = some (js.map f) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have value : (List.ofFn f)[j.val]? = some (f j) := by
      rw [List.getElem?_eq_getElem (by simp)]
      simp only [List.getElem_ofFn,Fin.eta]
    simp only [List.map_cons,List.mapM_cons,value,ih,pure,bind,Option.bind]

/-- The Wagner certificate uses one common tuple of eight identifiers.
It accepts every exact sorted input list and obeys the ambient ID budget. -/
theorem wagner_certificate_of_exceptional {n : Nat} {T : Type} {G : SimpleGraph (Fin n)}
    (D : ForestBags (T := T) G) (t : T) (torso : D.Exceptional t)
    (planar : PlanarVerifier) (id : Fin n → Nat) (injective : Function.Injective id)
    (exponent : Nat) (bound : ∀ v, id v ≤ (n+1)^exponent) :
    ∃ code : Bits, code.length ≤ (25 * max 3 (exponent+1)) * (Nat.log2 (n+1) + 1) ∧
      ∀ v, D.bag t v → ∀ ms : List (Nat × Bits), ms.Nodup →
        List.Sorted (fun a b => a.1 ≤ b.1) ms →
        (∀ x l, (x,l) ∈ ms ↔ ∃ u, id u = x ∧ (D.torso t).Adj v u ∧ l = code) →
        checkTorso planar (id v) code ms = true := by
  obtain ⟨emb,bag,adj⟩ := torso
  let f : Fin 8 → Nat := id ∘ emb
  have inj : Function.Injective f := injective.comp emb.injective
  let ids := List.ofFn f
  let code := wagnerLabel ids
  refine ⟨code,?_,?_⟩
  · have budget := graphBudget_bounds exponent 0 n
    have len := wagnerLabel_length (k := graphBudget exponent 0 n) (by
      have := graphBudget_min exponent 0 n
      omega) ids (by simp [ids]) (fun i hi => by
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
        exact (bound (emb j)).trans_lt budget.1)
    simpa [code,graphBudget,Nat.mul_assoc] using len
  · intro v hv ms nodup sorted exactView
    obtain ⟨i,rfl⟩ := (bag v).mp hv
    let ns := (wagnerNeighbors i).map f
    let sortedNs := ns.mergeSort (· ≤ ·)
    have expected : (wagnerPositions i.val).mapM (fun j => ids[j]?) = some ns := by
      rw [← indices]
      exact expected_ids f _
    have arity : ns.length = 3 := by simp [ns,wagnerNeighbors]
    have honest := wagner_accepts_template planar ids (by simp [ids])
      (List.nodup_ofFn_ofInjective inj) (find_index inj i) ns expected arity
    have allCodes (p : Nat × Bits) (mem : p ∈ ms) : p.2 = code :=
      (by obtain ⟨_,_,_,h⟩ := (exactView p.1 p.2).mp (Prod.eta p ▸ mem); exact h)
    have decomposed : (ms.map Prod.fst).map (fun x => (x,code)) = ms := by
      rw [List.map_map]
      calc
        ms.map (fun p : Nat × Bits => (p.1,code)) = ms.map _root_.id := by
          apply List.map_congr_left
          intro p mem
          exact Prod.ext rfl (allCodes p mem).symm
        _ = ms := List.map_id _
    have codesNodup : ((ms.map Prod.fst).map (fun x => (x,code))).Nodup := by rwa [decomposed]
    have mNodup : (ms.map Prod.fst).Nodup := List.Nodup.of_map (fun x => (x,code)) codesNodup
    have nNodup : ns.Nodup := (neighbors_distinct i).map inj
    have mSorted : (ms.map Prod.fst).Sorted (· ≤ ·) := List.pairwise_map.mpr sorted
    have nSorted : sortedNs.Sorted (· ≤ ·) := List.sorted_mergeSort' _ ns
    have sets (x : Nat) : x ∈ ms.map Prod.fst ↔ x ∈ sortedNs := by
      rw [(List.mergeSort_perm ns _).mem_iff]
      constructor
      · intro mem
        obtain ⟨p,pm,eq⟩ := List.mem_map.mp mem
        obtain ⟨u,ux,e,_⟩ := (exactView p.1 p.2).mp (Prod.eta p ▸ pm)
        obtain ⟨j,rfl⟩ := (bag u).mp e.2.2.1
        exact List.mem_map.mpr ⟨j,(neighbor_mem i j).mpr ((adj i j).mp e),ux.trans eq⟩
      · intro mem
        obtain ⟨j,jm,rfl⟩ := List.mem_map.mp mem
        apply List.mem_map.mpr
        exact ⟨(f j,code),(exactView _ _).mpr ⟨emb j,rfl,(adj i j).mpr ((neighbor_mem i j).mp jm),rfl⟩,rfl⟩
    have perm : List.Perm (ms.map Prod.fst) sortedNs :=
      (List.perm_ext_iff_of_nodup mNodup ((List.mergeSort_perm ns _).nodup_iff.mpr nNodup)).mpr sets
    have eq := List.eq_of_perm_of_sorted perm mSorted nSorted
    rw [eq] at decomposed
    rw [← decomposed]
    exact honest

#print axioms wagner_certificate_of_exceptional
end K5Audit.Local
