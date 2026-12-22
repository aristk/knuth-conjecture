import KnuthConjecture.Network.QuartetSigns

set_option autoImplicit false

/-! # Each one-input restriction with all six names costs four gates -/

namespace KnuthNet.Restriction.Block

open KnuthMatrix KnuthChart

open TableSearch

theorem differs (p b : Bool) :
    table p b (!b,xor p b,false,false) ≠ table p b (!b,xor p b,true,true) := by
  have act (z : Bool) :
      table p b (!b,xor p b,z,z) = decide ((2*signZ (xor p b) + 2*signZ z) % 3 = 0) := by
    rw [table_eq]
    change decide ((signZ b + signZ (!b) + signZ (xor p b) +
      (signZ (xor (xor p b) (xor z z)) + (signZ z + (signZ z + 0)))) % 3 = 0) = _
    rw [Bool.xor_self,Bool.xor_false,signZ_not]
    congr 3
    omega
  rw [act,act]
  cases xor p b <;> decide

theorem data_pin (p b : Bool) :
    Lower (task p false ∘ pin p b) (pull (pin p b) quint) 4 := by
  classical
  have chg : Changes (table p b) := ⟨_,_,differs p b⟩
  refine ⟨chg,?_⟩
  intro D s v U G o ch snd ans nd m
  change Model D s v U (table p b) (W :: A :: slots p b) at m
  obtain ⟨H,r,c,sound,res,live,_,le⟩ := ch.trim_live snd ans
    (m.varies chg)
  obtain ⟨i,hi,read,mem⟩ : ∃ i ∈ U, i ∈ refs H r ∧ m.label i ∈ slots p b := by
    apply Classical.byContradiction
    intro no
    apply differs p b
    have det := m.inputs (V := U.filter (refs H r).contains) (c.change
      (fun i used hu => List.mem_filter.mpr ⟨hu,List.contains_iff_mem.mpr used⟩)
      (fun i h => c.sep (List.mem_filter.mp h).1)) sound res (fun _ q => (List.mem_filter.mp q).1)
    apply det
    intro a ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
    obtain ⟨mj,used⟩ := List.mem_filter.mp hj
    have mm := m.perm.symm.subset (List.mem_map_of_mem mj)
    rcases List.mem_cons.mp mm with e|e
    · rw [e];rfl
    rcases List.mem_cons.mp e with e|e
    · rw [e];rfl
    exact (no ⟨_,mj,List.contains_iff_mem.mp used,e⟩).elim
  obtain ⟨t,fixed,low⟩ := transmit p b mem
  have pm := (List.perm_cons_erase mem).cons A |>.cons W
  have hh := pm.trans (List.perm_middle (a := m.label i) (l₁ := [W,A]))
  have pp := (hh.symm.trans m.perm).trans ((List.perm_cons_erase hi).map _)
  have := low.charge m c live sound res nd hi pp.cons_inv fixed
  have := List.count_pos_iff.mpr read
  omega

def outsidePin (p b : Bool) (x : Quad) : Quint :=
  if p then (b,x) else (b,if b then Restriction.opposite x else x)

theorem control_pin (p b : Bool) :
    Lower (task p false ∘ outsidePin p b) (pull (outsidePin p b) (V :: last p :: data)) 4 := by
  cases p
  · have eq : pos false ∘ outsidePin false b = control true := by
      cases b
      · exact side_zero
      rw [← side_zero]
      have bb : pull (outsidePin false true) (names false) =
          negList (pull (side false) (names false)) := by
        simp [names,last,product,pull,negList,Function.comp_def,data,Q,F,V,H,J,
          side,outsidePin,Restriction.opposite,W,A,B,C,X,Y,Z]
      rw [pos,task,sumTest.pull,sumTest.pull,bb]
      funext t
      rw [Bool.eq_iff_iff]
      simp only [sumTest,negList.sum,decide_eq_true_iff,
        Bool.false_eq_true,ite_false]
      omega
    change Lower (pos false ∘ _) _ _
    rw [eq]
    have low := Control.five_cost.weaken (show 4 ≤ 5 by decide)
    cases b
    · exact low
    have e : pull (outsidePin false true) (V :: last false :: data) =
        negList (Control.fourIn false) := by
      simp [Control.fourIn,Control.group,Control.fourthBit,negList,last,product,pull,
        Function.comp_def,data,V,F,H,J,outsidePin,Restriction.opposite,W,A,B,C,X,Y,Z]
    rw [e]
    exact low.all_neg
  exact control_extra false b

#print axioms data_pin
#print axioms control_pin

end KnuthNet.Restriction.Block
