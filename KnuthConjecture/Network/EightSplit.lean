import KnuthConjecture.Network.SoloSymmetry

set_option autoImplicit false

/-! # Splitting the signs at an answer-reversing shift -/

namespace KnuthNet.Eight

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {i j k : Nat} {L R : List Nat} {z : Bits}

def scoreOn (σ : State145) (L : List Nat) (x : Bits) : Int := (L.map (term σ x)).sum

def Never (σ : State145) (L : List Nat) : Prop :=
  ∀ x, σ.Dom x → scoreOn σ L x % 3 ≠ 0

def Exchange (σ : State145) (z : Bits) : Prop :=
  ∀ x, σ.Dom x → xor (target σ x) (target σ (xorDir x z)) = true

theorem split (hi : Inst11 σ) (hb : Balanced σ) (anti : Exchange σ z)
    (pm : σ.Re.Perm (L ++ R)) (yes : ∀ i ∈ L, z i = true)
    (no : ∀ i ∈ R, z i = false) : Never σ L ∧ Never σ R := by
  have diff (x) (hx : σ.Dom x) :
      scoreOn σ L x % 3 ≠ 0 ∧ scoreOn σ R x % 3 ≠ 0 := by
    have e : bias σ % 3 = 0 := hb.1
    have neg (i) (m : i ∈ L) : term σ (xorDir x z) i = -term σ x i := by
      simp only [term,signBit,xorDir,yes i m,Bool.xor_true,Bool.xor_not,signZ_not]
    have fix (i) (m : i ∈ R) : term σ (xorDir x z) i = term σ x i := by
      simp [term,signBit,xorDir,no i m]
    have a := target_iff hi x
    have b := target_iff hi (xorDir x z)
    rw [sum_map_perm_int145 _ pm,List.map_append,List.sum_append] at a b
    rw [List.map_congr_left neg,List.map_congr_left fix] at b
    have inv : ∀ T : List Nat, (T.map (fun i => -term σ x i)).sum = -(T.map (term σ x)).sum := by
      intro T
      induction T with
      | nil => simp
      | cons i T ih => simp only [List.map_cons,List.sum_cons,ih];omega
    rw [inv] at b
    unfold scoreOn
    have h := anti _ hx
    cases ex : target σ x <;> simp only [ex,Bool.false_xor,Bool.true_xor,Bool.not_eq_true'] at h <;>
      simp only [h,ex,Bool.false_eq_true,true_iff,false_iff] at a b <;> omega
  exact ⟨fun x hx => (diff x hx).1,fun x hx => (diff x hx).2⟩

theorem pair_bits (hi : Inst11 σ) (u : i ∈ σ.Re) (v : j ∈ σ.Re) (ne : i ≠ j) (p : Bool) :
    ∃ x, σ.Dom x ∧ xor (signBit σ x i) (signBit σ x j) = p := by
  obtain ⟨q,hq,d⟩ := hi.distinct _ (hi.pre.realSub _ u) _ (hi.pre.realSub _ v) ne
  by_cases e : xor (signBit σ σ.x0 i) (signBit σ σ.x0 j) = p
  · exact ⟨_,base _,e⟩
  refine ⟨_,dom_translate (base _) (generator _ hq),?_⟩
  have val (k) : signBit σ (xorDir σ.x0 (σ.dir q)) k =
      xor (signBit σ σ.x0 k) (σ.dir q k) := (Bool.xor_assoc _ _ _).symm
  rw [val,val,xor_exchange,Bool.eq_not_of_ne e,Bool.eq_not_of_ne d]
  simp

private theorem three_same (hi : Inst11 σ) (u : i ∈ σ.Re) (v : j ∈ σ.Re) (w : k ∈ σ.Re)
    (a : i ≠ j) (b : j ≠ k) (c : i ≠ k) :
    ∃ x, σ.Dom x ∧ signBit σ x i = signBit σ x j ∧ signBit σ x j = signBit σ x k := by
  obtain ⟨x,hx,ex⟩ := pair_bits hi u v a false
  obtain ⟨y,hy,ey⟩ := pair_bits hi v w b false
  obtain ⟨t,ht,et⟩ := pair_bits hi u w c false
  by_cases h : signBit σ x j = signBit σ x k
  · exact ⟨x,hx,bxor_false145 ex,h⟩
  by_cases g : signBit σ y i = signBit σ y j
  · exact ⟨y,hy,g,bxor_false145 ey⟩
  by_cases r : signBit σ t i = signBit σ t j
  · exact ⟨t,ht,r,r.symm.trans (bxor_false145 et)⟩
  have comb (l) : signBit σ (xorDir x (xorDir y t)) l =
      xor (signBit σ x l) (xor (signBit σ y l) (signBit σ t l)) := by
    simp only [signBit,xorDir]
    rw [xor_exchange (σ.sign l) (y l) (σ.sign l) (t l),Bool.xor_self,Bool.false_xor,Bool.xor_assoc]
  refine ⟨_,dom_translate hx (difference_direction hy ht),?_,?_⟩
  · rw [comb,comb,bxor_false145 ex,Bool.eq_not_of_ne g,Bool.eq_not_of_ne r]
    simp
  rw [comb,comb,bxor_false145 ey,Bool.eq_not_of_ne h,← bxor_false145 et,Bool.eq_not_of_ne r]
  simp

/-- One, two and three signs are all impossible. A single changing
    sign would be independent. Two can cancel. Three can be made equal
    by adding three assignments with a prescribed pair equal. -/
theorem Never.four (h : Never σ L) (hi : Inst37 σ) (hp : 16 ≤ phi11 σ)
    (anti : Anti σ) (nd : L.Nodup) (hz : Shift σ z)
    (hm : ∀ i, i ∈ L ↔ i ∈ σ.Re ∧ z i = true) : 4 ≤ L.length := by
  have real (j) (m : j ∈ L) := ((hm j).mp m).1
  have ht := inst11_of_inst37 hi
  match L with
  | [] => exact (h _ (base _) rfl).elim
  | [i] =>
    have solo : Solo σ i z := by
      refine ⟨real i (by simp),hz,((hm i).mp (by simp)).2,?_⟩
      intro j hj ne
      exact Bool.eq_false_iff.mpr (fun k => ne (List.mem_singleton.mp ((hm j).mpr ⟨hj,k⟩)))
    exact (solo.no_anti hi hp anti).elim
  | [i,j] =>
    obtain ⟨x,hx,e⟩ := pair_bits ht (real i (by simp)) (real j (by simp)) (by simpa using nd) true
    apply (h x hx _).elim
    have ne : signBit σ x i ≠ signBit σ x j := fun k => by simp [k] at e
    simp [scoreOn,term,Bool.eq_not_of_ne ne,signZ_not]
    omega
  | [i,j,k] =>
    simp [not_or] at nd
    obtain ⟨x,hx,a,b⟩ := three_same ht (real i (by simp)) (real j (by simp)) (real k (by simp))
      nd.1.1 nd.2 nd.1.2
    apply (h x hx _).elim
    simp only [scoreOn,term,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,a,b]
    cases signBit σ x k <;> rfl
  | _ :: _ :: _ :: _ :: _ => simp

end KnuthNet.Eight
