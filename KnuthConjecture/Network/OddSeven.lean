import KnuthConjecture.Network.ParallelRoot
import KnuthConjecture.Network.OddTight

set_option autoImplicit false

/-! # Four independent reads of an odd five-tuple

If the first pair is private, it has to distinguish three rows.
Otherwise choose a repeated primary. At its two values the target
is the complement of majority and of disjunction respectively.
Removing two or more readers leaves at most four gates and allows
at most two changes in an optimal majority circuit. -/

namespace KnuthNet.Restriction.Odd

open KnuthMatrix KnuthChart Edit TableSearch

theorem at_zero (i : Trio) : (!one (false,i)) = maj i := by
  change (!test4 false true false (X i) (Y i) (Z i)) = major (X i) (Y i) (Z i)
  unfold test4
  rw [fourSum.major]
  cases major (X i) (Y i) (Z i) <;> rfl

theorem at_one (i : Trio) : (!one (true,i)) = disj i := by
  change (!test4 false false true (X i) (Y i) (Z i)) = _
  rw [positive]
  obtain ⟨i,j,k⟩ := i
  cases i <;> simp [control,W,A,B,C,X,Y,Z,agree3,disj]
  cases j <;> simp

private theorem repeated_four {D : Domain} {s : Sig} {v : Values} {U : List Nat}
    {G : Program} {o i : Nat} (m : Model D s v U one quad)
    (h : Active D s U G v o) (hi : i ∈ U) (twice : 2 ≤ (refs G o).count i)
    (small : G.length ≤ 6) : False := by
  have sym : Exchangeable one quad := quad_symm _ _
  obtain ⟨t,eq,ans⟩ := sym _ (m.perm.trans ((List.perm_cons_erase hi).map _))
  have e : m.label i ∘ t = W ∧ pull t ((U.erase i).map m.label) = [A,B,C] :=
    List.cons.inj eq
  let x (r : Trio) := t (false,r)
  let y (r : Trio) := t (true,r)
  have ctrl : ∃ u w, ∀ r, m.label i (x r) = u ∧ m.label i (y r) = w :=
    ⟨false,true,fun r => ⟨congrFun e.1 (false,r),congrFun e.1 (true,r)⟩⟩
  have low : Lower (one ∘ x) (pull x ((U.erase i).map m.label)) 4 := by
    change Lower ((one ∘ t) ∘ fun r : Trio => (false,r)) _ _
    have rest : pull x ((U.erase i).map m.label) = trio := by
      have et := congrArg (pull (fun r : Trio => (false,r))) e.2
      simp only [pull,List.map_map,Function.comp_def] at et
      simp only [pull,List.map_map,Function.comp_def,x]
      exact et
    rw [ans,rest]
    exact negative false false (.inl rfl)
  have cost := low.charge m h.chain h.live h.sound h.result h.nd hi .rfl
    ⟨false,fun r => congrFun e.1 (false,r)⟩
  have read (j) (hj : j ∈ U) (ne : j ≠ i) : slices x y (m.label j) ∈ basic := by
    have mem : m.label j ∘ t ∈ pull t ((U.erase i).map m.label) :=
      List.mem_map_of_mem (List.mem_map_of_mem (h.nd.mem_erase_iff.mpr ⟨ne,hj⟩))
    rw [e.2] at mem
    change slices (fun r => (false,r)) (fun r => (true,r)) (m.label j ∘ t) ∈ basic
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with he|he|he
    · rw [he];exact List.mem_cons_self
    · rw [he];exact List.mem_cons_of_mem _ List.mem_cons_self
    rw [he];exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨E,k,len,n,b⟩ := extract m h hi x y ctrl low.changes read
  have nk : k = 4 := by omega
  have shape : ((!·) ∘ (slices x y one).1,(!·) ∘ (slices x y one).2) = threshold := by
    apply Prod.ext
    · funext r
      exact (congrArg (!·) (congrFun ans (false,r))).trans (at_zero r)
    funext r
    exact (congrArg (!·) (congrFun ans (true,r))).trans (at_one r)
  have high := b.map (!·)
  rw [nk,shape] at high
  have := three_changes high
  omega

theorem seven : Lower one quad 7 := by
  have sym : Exchangeable one [W,A,B,C] := quad_symm _ _
  have rows := sym.rows (odd_rows false)
  have ess : Essential one quad := by
    intro x R hp
    cases R with
    | nil => have := hp.length_eq; simp [quad] at this
    | cons y R => exact (rows _ _ _ hp).essential
  have ch : Changes one := (odd_four false).changes
  refine ⟨ch,?_⟩
  intro D s v U G o hc hs hr nd m
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨g,H,r,h,le⟩ := m.start ch ess.missing hc hs hr nd lt (by decide)
  have solo (i) (hi : i ∈ U) (read : i = g.a ∨ i = g.b) : i ∉ refs H r := by
    intro hx
    apply repeated_four m h hi _ (by rw [List.length_cons];omega)
    have := List.count_pos_iff.mpr hx
    rw [refs,List.count_cons,List.count_cons]
    rcases read with rfl|rfl <;> simp <;> omega
  have high : 6 ≤ H.length := m.contract h (solo _ h.chain.1 (.inl rfl))
    (solo _ h.chain.2.1 (.inr rfl)) (fun _ _ _ p => (rows _ _ _ p).join)
  omega

#print axioms seven

end KnuthNet.Restriction.Odd
