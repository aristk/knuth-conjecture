import KnuthConjecture.Network.Comparator

set_option autoImplicit false

/-! # The paid input detects simultaneous reversal of the three signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}
variable {U W B T : List Nat} {v u w : Bits} {c : Bool}

namespace Comparator
variable (h : Comparator σ n a q l p i j k U W)
include h

theorem distinct : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ i ∉ W ∧ j ∉ W ∧ k ∉ W := by
  have hn := h.real.nodup_iff.mp h.inst.normal.Renodup
  simp at hn
  exact ⟨hn.1.1,hn.1.2.1,hn.2.1.1,hn.1.2.2,hn.2.1.2,hn.2.2.1⟩

theorem old : W ⊆ σ.Re := by
  intro t ht
  exact h.real.mem_iff.mpr (by simp [ht])

theorem turn :
    ∃ z, Shift σ z ∧ z i = true ∧ z j = true ∧ z k = true ∧ ∀ t ∈ W, z t = false := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩ := h.free
  obtain ⟨ij,ik,jk,ni,nj,nk⟩ := h.distinct
  refine ⟨_,hu.shift.add (hv.shift.add hw.shift),?_,?_,?_,?_⟩
  · simp [xorDir,hu.flip,hv.rest _ hu.real ij,hw.rest _ hu.real ik]
  · simp [xorDir,hv.flip,hu.rest _ hv.real ij.symm,hw.rest _ hv.real jk]
  · simp [xorDir,hw.flip,hu.rest _ hw.real ik.symm,hv.rest _ hw.real jk.symm]
  intro t ht
  have hi := h.old ht
  simp [xorDir,hu.rest t hi (fun e => ni (e ▸ ht)),hv.rest t hi (fun e => nj (e ▸ ht)),
    hw.rest t hi (fun e => nk (e ▸ ht))]

theorem reverse (hz : Shift σ v) (hi : v i = v j) (hj : v i = v k)
    (hu : ∀ t ∈ U, v (a t) = false) (he : l v = false) : v = fun _ => false := by
  have per (w) (hw : σ.Dom w) : target σ w = target σ (xorDir w v) := by
    have hh := dom_translate hw hz
    apply h.run.agree hw hh
    intro t ht
    rcases List.mem_cons.mp (h.inputs.mem_iff.mp ht) with rfl | ht
    · apply h.logic.agree hw hh
      unfold allThree signBit xorDir
      rw [← hi,← hj]
      simp only [← Bool.xor_assoc]
      have eq : ∀ a b c : Bool, (a == b) = (xor a c == xor b c) := by
        intro a b c
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq,Bool.xor_left_inj]
      rw [← eq,← eq]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.paid.agree hw hh (by rw [h.linear.map_xor,he,Bool.xor_false])
    exact (h.read t ht).2.agree hw hh (by simp [coord,xorDir,hu t ht])
  apply Classical.byContradiction
  intro hn
  have := h.index
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil U h.nz
  have := (period_all h.inst (by omega) hz hn per).2 _ (h.inst.normal.realSub _ (h.old (h.read t ht).1))
  simp [hu _ ht] at this

theorem complement :
    ∃ z, Shift σ z ∧ z i = true ∧ z j = true ∧ z k = true ∧
      (∀ t ∈ W, z t = false) ∧ l z = true := by
  obtain ⟨v,hv,vi,vj,vk,rest⟩ := h.turn
  refine ⟨v,hv,vi,vj,vk,rest,?_⟩
  cases ho : l v
  case true => rfl
  have eq := h.reverse hv (vi.trans vj.symm) (vi.trans vk.symm) (fun t ht => rest _ (h.read t ht).1) ho
  rw [eq] at vi
  contradiction

theorem span (hz : Shift σ v) (hi : v i = false) (hj : v j = false) (hk : v k = false)
    (hu : ∀ t ∈ U, v (a t) = false) : v = fun _ => false := by
  cases e : l v
  · exact h.reverse hz (hi.trans hj.symm) (hi.trans hk.symm) hu e
  obtain ⟨z,ht,zi,zj,zk,rest,odd⟩ := h.complement
  have eq := h.reverse (hz.add ht) (by simp [xorDir,hi,hj,zi,zj])
    (by simp [xorDir,hi,hk,zi,zk]) (fun t hm => by simp [xorDir,hu t hm,rest _ (h.read t hm).1])
    (by rw [h.linear.map_xor,e,odd];rfl)
  have := congrFun eq i
  simp [xorDir,hi,zi] at this

theorem length : σ.Fp.length ≤ U.length + 3 := by
  have le := length_of_forms (inst11_of_inst37 h.inst) ([coord i,coord j,coord k] ++
    U.map (fun x => coord (a x))) (by
      intro f hf
      rcases List.mem_append.mp hf with e | e
      · simp at e
        rcases e with rfl | rfl | rfl <;> exact coordinateEvaluation_boolLinear _
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp e
      exact coordinateEvaluation_boolLinear _) (by
      intro v hv he
      apply h.span hv (he (coord i) (by simp)) (he (coord j) (by simp)) (he (coord k) (by simp))
      intro t ht
      exact he _ (List.mem_append_right _ (List.mem_map_of_mem ht)))
  simp only [List.length_append,List.length_map,List.length_cons,List.length_nil] at le
  omega

theorem large : 24 ≤ phi11 σ := by
  have := h.length
  have := h.budget
  have := phi_le (inst11_of_inst37 h.inst)
  have := phi_even11 σ
  omega

#print axioms large
end Comparator
end KnuthNet
