import KnuthConjecture.Network.ComparatorErase
import KnuthConjecture.Network.SmallSums
import KnuthConjecture.Network.MixedTranslate
import KnuthConjecture.Network.LowerNetwork

set_option autoImplicit false

/-! # The two faces of the comparator cannot both attain their budgets -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p k : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open Restriction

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
        xor a (xor b d) = xor u (xor (xor v (xor c d)) (xor v (xor u (xor a (xor b c))))) := by
      intros; simp [Bool.xor_left_comm,Bool.xor_comm]
    exact rule _ _ _ _ _ _
  have sum (R : List Nat) : (R.map (fun j => signZ (oriented τ b x j))).sum =
      if b then -(R.map (term τ x)).sum else (R.map (term τ x)).sum := by
    cases b
    · simp [oriented];rfl
    induction R with
    | nil => simp
    | cons j R ih =>
      simp only [List.map_cons,List.sum_cons,ite_true] at ih ⊢
      rw [ih]
      unfold term oriented
      rw [Bool.true_xor, signZ_not]
      omega
  rw [mixed,decide_eq_true_eq,sum,eq]
  unfold Oriented at ho
  cases b
  · simp only [Bool.false_xor, Bool.false_eq_true, ite_false] at ho ⊢
    omega
  · simp only [Bool.true_xor, signZ_not, ite_true] at ho ⊢
    omega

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

theorem normalize {u : Nat} (hp : τ.Re.Perm (u::U.map a)) :
    ∃ b, Oriented τ b true ∧ parityOver (u::U.map a) (oriented τ b τ.x0) = false := by
  obtain ⟨ex,lu,lg⟩ := h.exception
  obtain ⟨_,m,run,hx,fee,reads⟩ := h.remove_three
  have fit : Fit τ m := by
    refine ⟨inst11_of_inst37 h.clean,run,?_⟩
    intro w hw
    rw [hx] at hw
    have mem : a w ∈ τ.Re := h.terms.symm ▸ (h.read w hw).1
    exact atom_iff.mpr (.inr ⟨_,h.clean.normal.realSub _ mem,reads w hw⟩)
  have rel : Relates τ τ.Re := ⟨h.clean.normal.Renodup,fun _ e => e,ex.relation⟩
  have eq := fit.five_bias h.clean ex.rank ex.length rel
    (by unfold Net.price;rw [hx];omega)
  let b := parityOver τ.Re (signBit τ τ.x0)
  refine ⟨b,?_,?_⟩
  · change bias τ % 3 = signZ b % 3 at eq
    unfold Oriented
    cases hb : b <;> rw [hb] at eq <;> simp [signZ] at eq ⊢ <;> omega
  rw [← par_perm hp]
  unfold oriented
  rw [parityOver_xor τ.Re (fun _ => b)]
  have odd (R : List Nat) (len : R.length = 5) : parityOver R (fun _ => b) = b := by
    match R,len with
    | [_,_,_,_,_], _ => cases b <;> rfl
  rw [odd _ ex.length]
  exact Bool.xor_self _

theorem impossible : False := by
  obtain ⟨ex,lu,lg⟩ := h.exception
  obtain ⟨z,hp,rel,_,L,sub,hs⟩ := h.basis
  obtain ⟨b,ho,par⟩ := h.normalize hp
  obtain ⟨d,hd⟩ := mixed_direction ho h.linear hs
  obtain ⟨r,hr,hz,realize⟩ := dependent (L := quad) h.clean hp rel
    (by rw [List.length_map,lu,ex.rank]) ⟨[],by simp⟩ (by rw [List.length_map,lu];rfl) b
  rw [par,List.length_map,lu] at hz
  have order : (τ.Re.map r).Perm (signedFive false) := by
    have := hp.map r
    rw [List.map_cons,hr,hz] at this
    exact this
  have sub' : L.map r ⊆ quad := by rw [← hr];exact List.map_subset _ sub
  obtain ⟨t,shift,c,ans⟩ := middle.translate sub'
  let row x := Classical.choose (realize (t x))
  have valid (x) : τ.Dom (row x) := (Classical.choose_spec (realize (t x))).1
  have eq (x) (i) (hi : i ∈ τ.Re) : oriented τ b (row x) i = r i (t x) :=
    (Classical.choose_spec (realize (t x))).2 i hi
  have real (i) (hi : i ∈ U.map a) : i ∈ τ.Re :=
    hp.mem_iff.mpr (List.mem_cons_of_mem _ hi)
  let v : Values := fun w i => w (a i)
  have model : Model τ.Dom (mixed τ l d) v U middle quad := by
    refine ⟨row,valid,r ∘ a,by rw [← List.map_map,hr],?_,c,?_⟩
    · intro i hi
      have hm : a i ∈ U.map a := List.mem_map_of_mem hi
      obtain ⟨p,hp⟩ := shift (r (a i)) (hr ▸ List.mem_map_of_mem hm)
      refine ⟨xor (xor b (τ.sign (a i))) p,fun x => ?_⟩
      have same := (eq x _ (real _ hm)).trans (hp x)
      change row x (a i) = xor _ (r (a i) x)
      rw [Bool.xor_assoc _ p,← same]
      simp [oriented,signBit,xorDir,Bool.xor_left_comm]
    intro x
    rw [← ans,← middle.extra sub']
    apply Bool.eq_iff_iff.mpr
    rw [hd _ (valid x),sumTest,decide_eq_true_iff,List.map_cons,List.sum_cons,
      product_map,← sum_map_perm_int145 _ order,List.map_map]
    rw [List.map_congr_left (fun i hi => congrArg signZ (eq x i hi)),
      par_congr (fun i hi => eq x i (real i (sub hi)))]
    simp only [Function.comp_def,Bool.false_xor,↓reduceIte]
    omega
  have nc := model.varies middle.lower.changes
  obtain ⟨_,m,run,hx,fee,reads⟩ := h.fixed false d nc
  have essential : Essential middle quad := essential_of_pairs (by decide)
    (fun _ _ _ p => (middle.exposed _ _ _ p).essential)
  have low := middle.lower.network essential (by omega) (by omega) h.base_lin.inputs model run
    (fun i hi => ⟨i,hx ▸ hi,reads i (hx ▸ hi)⟩)
  have := List.count_pos_iff.mpr h.used.1
  have := List.count_pos_iff.mpr h.used.2
  unfold Net.price at low
  rw [hx] at low
  omega

#print axioms impossible

end ReducedThree
end KnuthNet
