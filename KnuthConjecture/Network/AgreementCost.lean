import KnuthConjecture.Network.AgreementRules

set_option autoImplicit false

/-! # Two occurrences per variable, up to two exceptions

If a system has only the two constant solutions, a variable
occurring just once can always be eliminated with its constraint.
At equality each such elimination must remove a copy. -/

namespace KnuthNet.Agreement

open KnuthMatrix

variable {i : Nat} {U : List Nat} {C : List Rule}

private theorem other (nd : U.Nodup) (hi : i ∈ U) (len : 2 ≤ U.length) :
    ∃ j ∈ U, j ≠ i := by
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil (U.erase i) (by
    intro e
    have := List.length_erase_of_mem hi
    rw [e,List.length_nil] at this
    omega)
  exact ⟨j,List.erase_subset hj,fun e => nd.not_mem_erase (e ▸ hj)⟩

private theorem split (h : (C.flatMap names).count i = 1) :
    ∃ r T, C.Perm (r :: T) ∧ (names r).count i = 1 ∧ i ∉ T.flatMap names := by
  induction C with
  | nil => simp at h
  | cons r C ih =>
    rw [List.flatMap_cons,List.count_append] at h
    by_cases v : (names r).count i = 0
    · obtain ⟨t,T,pm,c,ne⟩ := ih (by omega)
      exact ⟨t,r :: T,(pm.cons _).trans (List.Perm.swap _ _ _),c,by
        rw [List.flatMap_cons]
        simp [ne,List.count_eq_zero.mp v]⟩
    exact ⟨r,C,.refl _,by omega,List.count_eq_zero.mp (by omega)⟩

private theorem low_degree (h : (C.flatMap names).length < 2 * U.length) (nd : U.Nodup) :
    ∃ i ∈ U, (C.flatMap names).count i ≤ 1 := by
  apply Classical.byContradiction
  intro no
  have two (i) (hi : i ∈ U) : 2 ≤ (C.flatMap names).count i :=
    Nat.le_of_not_gt (fun e => no ⟨i,hi,by omega⟩)
  have := List.length_filter_le (fun i => U.contains i) (C.flatMap names)
  rw [← count_over_subset nd,excess_count _ _ 2 two] at this
  omega

def linked : Rule → Bool
  | .imp .. => false
  | _ => true

theorem Rigid.prices (h : Rigid C U) (nd : U.Nodup) :
    2 * U.length ≤ (C.flatMap names).length + 2 ∧
    (2 * U.length = (C.flatMap names).length + 2 →
      U.length ≤ (C.filter one).length + 1) ∧
    ((C.flatMap names).length < 2 * U.length → U.length ≤ (C.filter linked).length + 1) := by
  induction lenU : U.length using Nat.strongRecOn generalizing U C with
  | ind n ih =>
    subst n
    by_cases len : 2 ≤ U.length
    · by_cases sm : (C.flatMap names).length < 2 * U.length
      · obtain ⟨i,mi,c⟩ := low_degree sm nd
        obtain ⟨j,mj,ne⟩ := other nd mi len
        have no (b : Bool) (hc : Holds C (set (fun _ => b) i (!b))) : False := by
          have := h _ hc i mi j mj
          simp [set,ne] at this
        have pos : 0 < (C.flatMap names).count i := by
          apply List.count_pos_iff.mpr
          exact Classical.byContradiction (fun e => no false ((constant C false).set e _))
        obtain ⟨r,T,pm,k,v⟩ := split (by omega : (C.flatMap names).count i = 1)
        have both {z} (hr : Rule.ok z r) (ht : Holds T z) : Holds C z :=
          fun t m => (List.mem_cons.mp (pm.mem_iff.mp m)).elim (fun e => e.symm ▸ hr) (ht t)
        rcases leaf k with ⟨b,hb⟩ | ⟨solve,cost,eq⟩
        · exact (no b (both hb ((constant T b).set v _))).elim
        have smaller : Rigid T (U.erase i) := by
          intro z hz a ha b hb
          obtain ⟨p,hp⟩ := solve z
          have e := h _ (both hp (hz.set v _)) _ (List.erase_subset ha) _ (List.erase_subset hb)
          simpa [set,show a ≠ i from fun f => nd.not_mem_erase (f ▸ ha),
            show b ≠ i from fun f => nd.not_mem_erase (f ▸ hb)] using e
        have l := List.length_erase_of_mem mi
        obtain ⟨le,tight,more⟩ := ih (U.erase i).length (by omega) smaller (nd.erase _) rfl
        have u := (pm.map (fun r => (names r).length)).sum_nat
        rw [← List.length_flatMap,← List.length_flatMap,List.flatMap_cons,List.length_append] at u
        refine ⟨by omega,?_,?_⟩
        · intro he
          have := tight (by omega)
          have e := (pm.filter one).length_eq
          rw [List.filter_cons,ite_eq_left (eq (by omega)),List.length_cons] at e
          omega
        intro he
        have := more (by omega)
        have lin : linked r = true := by
          cases r with
          | imp i j => exact (Bool.false_ne_true (eq rfl)).elim
          | _ => rfl
        have e := (pm.filter linked).length_eq
        rw [List.filter_cons,ite_eq_left lin,List.length_cons] at e
        omega
      exact ⟨by omega,by omega,by omega⟩
    exact ⟨by omega,by omega,by omega⟩

theorem Rigid.cost (h : Rigid C U) (nd : U.Nodup) :
    2 * U.length ≤ (C.flatMap names).length + 2 ∧
    (2 * U.length = (C.flatMap names).length + 2 →
      U.length ≤ (C.filter one).length + 1) :=
  ⟨(h.prices nd).1,(h.prices nd).2.1⟩

#print axioms Rigid.cost

end KnuthNet.Agreement
