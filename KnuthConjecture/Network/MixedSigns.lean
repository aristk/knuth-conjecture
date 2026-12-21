import KnuthConjecture.Network.MixedTable

set_option autoImplicit false

/-! # The two faces of the comparator cannot both attain their budgets -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open TableSearch

variable {U W B T L : List Nat} {v u w : Bits} {c : Bool} {f : Nat → Nat}

theorem mixed_direction (ho : Oriented τ b c) (hl : BoolLinearForm l)
    (hs : ∀ z, Shift τ z → l z = parityOver L z) :
    ∃ d, ∀ x, τ.Dom x → (mixed τ l d x = true ↔
      ((if c then 1 else 0 : Int) + (τ.Re.map (fun j => signZ (oriented τ b x j))).sum +
        signZ (parityOver L (oriented τ b x))) % 3 = 0) := by
  let d := xor (l τ.x0) (xor b (parityOver L (oriented τ b τ.x0)))
  refine ⟨d,fun x hx => ?_⟩
  have eq : parityOver L (oriented τ b x) = xor b (xor (l x) d) := by
    have e := hs _ (difference_direction (base τ) hx)
    rw [hl.map_xor] at e
    unfold xorDir at e
    rw [parityOver_xor] at e
    unfold d oriented signBit xorDir
    rw [parityOver_xor,parityOver_xor,parityOver_xor,parityOver_xor]
    rw [show l x = xor (l τ.x0) (xor (parityOver L τ.x0) (parityOver L x)) from
      by rw [← e]; simp]
    have rule : ∀ a b c d u v : Bool,
        xor a (xor b d) = xor u (xor (xor v (xor c d)) (xor v (xor u (xor a (xor b c))))) := by decide
    exact rule _ _ _ _ _ _
  have sum (R : List Nat) : (R.map (fun j => signZ (oriented τ b x j))).sum =
      if b then -(R.map (term τ x)).sum else (R.map (term τ x)).sum := by
    cases b
    · simp [oriented];rfl
    induction R with
    | nil => simp
    | cons j R ih =>
      simp only [List.map_cons,List.sum_cons,if_true] at ih ⊢
      rw [ih]
      unfold term oriented
      cases signBit τ x j <;> simp [signZ] <;> omega
  rw [mixed,decide_eq_true_eq,sum,eq]
  unfold Oriented at ho
  cases b <;> cases c <;> cases xor (l x) d <;> simp [signZ] at ho ⊢ <;> omega

theorem mixed_table (ho : Oriented τ b c) (hl : BoolLinearForm l)
    (hs : ∀ z, Shift τ z → l z = parityOver L z) (sub : L ⊆ τ.Re)
    (hp : T.Perm (τ.Re.map f))
    (hr : ∀ i, i < 2048 → ∃ x, τ.Dom x ∧ ∀ j ∈ τ.Re, oriented τ b x j = (f j).testBit i) :
    ∃ d, ∃ e : Samples τ.Dom (mixed τ l d) (goal c (codeXor (L.map f)::T)),
      ∀ j ∈ τ.Re, Shows e (coord j) (f j) := by
  obtain ⟨d,hd⟩ := mixed_direction ho hl hs
  have hh (i : Nat) : ∃ x, τ.Dom x ∧
      (i < 2048 → ∀ j ∈ τ.Re, oriented τ b x j = (f j).testBit i) := by
    by_cases h : i < 2048
    · obtain ⟨x,hx,he⟩ := hr i h
      exact ⟨x,hx,fun _ => he⟩
    exact ⟨_,base τ,fun he => (h he).elim⟩
  let row i := Classical.choose (hh i)
  have he (i) := (Classical.choose_spec (hh i)).1
  have hv (i) (hi : i < 2048) := (Classical.choose_spec (hh i)).2 hi
  refine ⟨d,samples c _ row he (fun i hi => ?_), fun j hj => ⟨xor (τ.sign j) b, ?_⟩⟩
  · rw [hd _ (he i),total,List.map_cons,List.sum_cons,codeXor_bit,sum_map_perm_int145 _ hp,
      List.map_map,List.map_congr_left (show ∀ j ∈ τ.Re,
        signZ (oriented τ b (row i) j) = signZ ((f j).testBit i) from
        fun j hj => congrArg signZ (hv i hi j hj)),
      par_congr (fun t ht => hv i hi t (sub ht))]
    rw [Int.add_assoc,Int.add_comm (signZ _)]
    rfl
  intro i hi
  change row i j = _
  rw [← hv i hi j hj]
  change row i j = xor _ (oriented τ b (row i) j)
  simp [oriented,signBit,xorDir]

namespace ReducedThree
variable (h : ReducedThree σ τ n a q l p i j k U W)
include h

theorem basis :
    ∃ u, τ.Re.Perm (u::U.map a) ∧ Relates τ (u::U.map a) ∧
      FreeOn τ (U.map a) ∧
      ∃ L, L ⊆ U.map a ∧ ∀ z, Shift τ z → l z = parityOver L z := by
  obtain ⟨ex,lu,_⟩ := h.exception
  let B := U.map a
  have sub : B ⊆ τ.Re := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    rw [h.terms]
    exact (h.read _ hx).1
  obtain ⟨R,hr⟩ := split_subset h.clean.normal.Renodup h.nd sub
  have len := hr.length_eq
  rw [ex.length,List.length_append,List.length_map,lu] at len
  obtain ⟨u,eu⟩ := List.length_eq_one_iff.mp (by omega : R.length = 1)
  rw [eu] at hr
  have hp : τ.Re.Perm (u::B) := hr.trans (by simpa only [List.append_nil] using List.perm_middle (a := u) (l₁ := B) (l₂ := []))
  have rel : Relates τ τ.Re := ⟨h.clean.normal.Renodup,fun _ e => e,ex.relation⟩
  have free := (rel.perm hp).basis h.clean hp (by rw [ex.rank];simp [B,lu])
  have span (z) (hz : Shift τ z) (he : ∀ t ∈ B, z t = false) : z = fun _ => false := by
    have eq := (rel.perm hp).direction hz
    change xor (z u) (parityOver B z) = false at eq
    rw [par_zero he,Bool.xor_false] at eq
    apply hz.zero_of_real h.clean
    intro t ht
    rcases List.mem_cons.mp (hp.mem_iff.mp ht) with rfl | ht
    · exact eq
    exact he _ ht
  obtain ⟨L,_,hs,ex⟩ := free.linear h.nd span h.linear
  exact ⟨_,hp,rel.perm hp,free,L,fun _ e => hs _ e,ex⟩
theorem impossible : False := by
  obtain ⟨_,lu,lg⟩ := h.exception
  obtain ⟨z,hp,rel,free,L,sub,hs⟩ := h.basis
  obtain ⟨b,c,ho⟩ := orientation τ
  let r := parityOver (z::U.map a) (oriented τ b τ.x0)
  let T := neg r (codeXor Five.four) :: Five.four
  obtain ⟨f,hf⟩ := Six.label_list rel.nd
    (V := T) (by rw [List.length_cons,List.length_map,lu]; rfl)
  have he : T.Perm (τ.Re.map f) := hf ▸ (hp.map f).symm
  obtain ⟨fz,fe⟩ := List.cons.inj hf
  have all (i) (hi : i < 2048) : ∃ x, τ.Dom x ∧
      ∀ j ∈ τ.Re, oriented τ b x j = (f j).testBit i := by
    obtain ⟨x,hx,eq⟩ := free.oriented b (fun j => (f j).testBit i)
    refine ⟨_,hx,fun j hj => ?_⟩
    rcases List.mem_cons.mp (hp.mem_iff.mp hj) with rfl | hm
    · rw [rel.value b hx,fz,neg_bit _ _ _ hi,← fe,codeXor_bit,par_congr eq]
    exact eq j hm
  have mem (u) (hu : u ∈ U.map a) : f u ∈ Five.four :=
    fe ▸ List.mem_map_of_mem hu
  have real : U.map a ⊆ τ.Re := fun _ e => hp.mem_iff.mpr (List.mem_cons_of_mem _ e)
  have show_inputs {s : Sig} {t : Nat} (e : Samples τ.Dom s t)
      (hs : ∀ j ∈ τ.Re, Shows e (coord j) (f j)) :
      ∀ i ∈ U, ∃ t ∈ Five.four, Shows e (coord (a i)) t := by
    intro i hi
    have hm : a i ∈ U.map a := List.mem_map_of_mem hi
    exact ⟨_,mem _ hm,hs _ (real hm)⟩
  apply Bool.false_ne_true
  refine (Five.incompatible r c).symm.trans ?_
  apply Bool.and_eq_true_iff.mpr
  constructor
  · obtain ⟨e,he⟩ := ho.table (inst11_of_inst37 h.clean) f he all
    apply Five.passes e lu (by decide : 3 ≤ 4) (show_inputs _ he)
    intro _
    have ht := h.remove_three.2
    rw [lg] at ht
    exact ht
  obtain ⟨d,e,ev⟩ := mixed_table ho h.linear hs (List.Subset.trans sub real) he all
  apply List.any_eq_true.mpr
  refine ⟨_,sums.code (U := L) (fun u e => mem u (sub e)),?_⟩
  apply Five.passes e lu (by decide : 4 ≤ 4) (show_inputs _ ev)
  intro varies
  obtain ⟨_,m,hr,hx,fee,reads⟩ := h.fixed false d varies
  have := List.count_pos_iff.mpr h.used.1
  have := List.count_pos_iff.mpr h.used.2
  exact ⟨m,hr,hx,by omega,reads⟩

#print axioms impossible

end ReducedThree
end KnuthNet
