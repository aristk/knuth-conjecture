import KnuthConjecture.Network.DirectLift

set_option autoImplicit false

/-! # A nonempty sublist of distinct characters varies modulo three -/

namespace KnuthChart

open KnuthMatrix KnuthNet

variable {σ : State145} {W : List Nat} {s : Bits} {i j : Nat}

def signed (s x : Bits) (i : Nat) : Int := signZ (xor (s i) (x i))

private theorem orthogonal (hd : ∃ z, Shift σ z ∧ z i ≠ z j) (s : Bits) :
    Cancels σ (fun x => xor (xor (s i) (x i)) (xor (s j) (x j))) := by
  obtain ⟨z,hz,ho⟩ := hd
  apply Cancels.flip hz
  intro x _
  simp only [xorDir]
  rw [← Bool.xor_assoc (s i),← Bool.xor_assoc (s j),xor_exchange _ (z i)]
  rw [Bool.eq_not_of_ne ho]
  simp

private theorem vanish_sum (hs : ∀ j ∈ W, ∃ z, Shift σ z ∧ z i ≠ z j) (s : Bits) :
    ((allMasks σ.Fp.length).map (fun y =>
      signed s (σ.point y) i * (W.map (signed s (σ.point y))).sum)).sum % 3 = 0 := by
  induction W with
  | nil =>
    simp
    induction allMasks σ.Fp.length <;> simp_all
  | cons j W ih =>
    have hh := orthogonal (hs _ List.mem_cons_self) s
    unfold Cancels amplitude at hh
    simp only [signZ_xor] at hh
    have hh' := ih (fun _ ht => hs _ (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons,List.sum_cons,Int.mul_add,sum_map_add_int]
    unfold signed at *
    simp only [signZ_xor] at *
    omega

theorem singleton_vary (hz : ∃ z, Shift σ z ∧ z i = true)
    (hs : ∀ j ∈ W, ∃ z, Shift σ z ∧ z i ≠ z j) (s : Bits) (c : Int) :
    ∃ x, σ.Dom x ∧ ((i :: W).map (signed s x)).sum % 3 ≠ c % 3 := by
  apply Classical.byContradiction
  intro hn
  have vanish := vanish_sum hs s
  have self : Cancels σ (fun x => xor (s i) (x i)) := by
    obtain ⟨z,hz,ho⟩ := hz
    apply Cancels.flip hz
    intro x _
    simp [xorDir,ho]
  have eq := sum_emod145 (allMasks σ.Fp.length)
    (fun y => (1 : Int) + signed s (σ.point y) i * (W.map (signed s (σ.point y))).sum)
    (fun y => c * signed s (σ.point y) i) (by
      intro y _
      have hh : ((i::W).map (signed s (σ.point y))).sum % 3 = c % 3 :=
        Classical.byContradiction fun e => hn ⟨_,⟨y,rfl⟩,e⟩
      simp only [List.map_cons,List.sum_cons] at hh
      rcases signZ_pm (xor (s i) (σ.point y i)) with he | he <;>
        change signed s (σ.point y) i = _ at he <;> rw [he] at hh ⊢ <;> simp only [Int.one_mul,
          Int.mul_one,Int.mul_neg,Int.neg_mul] <;> omega)
  rw [sum_map_add_int,sum_const_one145,length_allMasks145,sum_map_mul_left_int,Int.mul_emod c] at eq
  unfold Cancels amplitude at self
  unfold signed at eq
  rw [self] at eq
  have := two_pow_mod3 σ.Fp.length
  unfold signed at vanish
  simp only [Int.mul_zero,Int.zero_emod] at eq
  rw [Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl] at eq
  omega

theorem signs_vary (hi : Inst37 σ) (hs : W ⊆ σ.Re) (nd : W.Nodup) (hw : W ≠ [])
    (s : Bits) (c : Int) :
    ∃ x, σ.Dom x ∧ (W.map (signed s x)).sum % 3 ≠ c % 3 := by
  obtain ⟨i,W,rfl⟩ := List.exists_cons_of_ne_nil hw
  have hm := hi.normal.realSub _ (hs (List.mem_cons_self (a := i)))
  obtain ⟨p,hp,ho⟩ := (inst11_of_inst37 hi).nonzero _ hm
  apply singleton_vary ⟨_,generator σ hp,ho⟩
  intro j hj
  have hn := hi.normal.realSub _ (hs (List.mem_cons_of_mem _ hj))
  obtain ⟨u,hu,hd⟩ := (inst11_of_inst37 hi).distinct _ hm _ hn
    (fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hj))
  exact ⟨_,generator σ hu,hd⟩

#print axioms signs_vary

end KnuthChart
