import KnuthConjecture.Network.Characters

set_option autoImplicit false

/-! # Translating the sign sum without separating merged coordinates -/

namespace KnuthChart
open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

abbrev Mode := Int × List Nat

def rootSign (m : Mode) (v : Bits) : Int := m.1 * signZ (parityOver m.2 v)

def expansion (σ : State145) (c : Int) : List Mode :=
  (c * bias σ,[]) :: σ.Re.map (fun i => (c * signZ (σ.sign i),[i]))

def spectrumAt (L : List Mode) (v : Bits) := total rootSign L v

theorem spectrum_append (L W : List Mode) (v : Bits) :
    spectrumAt (L ++ W) v = spectrumAt L v + spectrumAt W v :=
  total.split (.refl _) _

theorem spectrum_expansion (σ : State145) (c : Int) (v : Bits) :
    spectrumAt (expansion σ c) v = c * score σ v := by
  have sm : ∀ i ∈ σ.Re, rootSign (c * signZ (σ.sign i),[i]) v = c * term σ v i := by
    intro i _
    simp [rootSign,term,signBit,xorDir,parityOver,signZ_xor,Int.mul_assoc]
  simp only [spectrumAt,total,expansion,List.map_cons,List.sum_cons,List.map_map,Function.comp_def]
  rw [List.map_congr_left sm,sum_map_mul_left_int,score,Int.mul_add]
  simp [rootSign,parityOver,signZ]

theorem spectrum_shift {D G : Domain} {M : Int} {L : List Mode}
    (hm : M = 3 ∨ M = 9) (ha : ∀ x, D x → ∀ u, G u → D (xorDir x u))
    (hf : ∀ x, D x → spectrumAt L x % M = 0)
    (hw : ∀ i ∈ L, ∀ j ∈ L, (∀ u, G u → parityOver i.2 u = parityOver j.2 u) →
      parityOver i.2 z = parityOver j.2 z)
    (hx : D v) : spectrumAt L (xorDir v z) % M = 0 := by
  have act (i : Mode) (x y : Bits) :
      rootSign i (xorDir x y) = signZ (parityOver i.2 y) * rootSign i x := by
    rw [rootSign,rootSign,(parityOver_boolLinear _).map_xor,signZ_xor]
    simp only [Int.mul_comm,Int.mul_left_comm]
  have result := total.weighted (freq := fun i => parityOver i.2)
    (weight := fun i => signZ (parityOver i.2 z)) hm ha
    (fun i _ x _ y _ => act i x y) hf
    (fun i hi j hj e => congrArg signZ (hw i hi j hj e)) v hx
  simpa only [spectrumAt,total,act] using result

private theorem entry {m : Mode} {c : Int} (h : m ∈ expansion σ c) :
    m.2 = [] ∨ ∃ i ∈ σ.Re, m.2 = [i] := by
  rcases List.mem_cons.mp h with rfl | h
  · exact .inl rfl
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact .inr ⟨_,hi,rfl⟩

theorem fixed_dir (e : ∀ u, Shift τ u → u i = false) : Fixed τ.Dom (coord i) :=
  Fixed.of_eq fun _ hx _ hy => bxor_false145 (e _ (difference_direction hx hy))

theorem same_dir (e : ∀ u, Shift τ u → u i = u j) : Same τ.Dom (coord i) (coord j) :=
  Same.of_diff fun _ hx _ hy => e _ (difference_direction hx hy)

theorem Projects.sum {P : Prop} (h : Projects σ τ z) (ht : X11.Trail P σ τ)
    (hi : Inst11 σ) (hv : τ.Dom v) :
    score σ (xorDir v z) % 3 = score τ (xorDir v z) % 3 := by
  let L := expansion σ 1 ++ expansion τ (-1)
  have he (x) : spectrumAt L x = score σ x - score τ x := by
    rw [spectrum_append,spectrum_expansion,spectrum_expansion]
    omega
  have inst := hi
  have hs := (ht.sub hi).inst
  have ent (m) (hm : m ∈ L) : m.2 = [] ∨ ∃ i ∈ σ.S, m.2 = [i] := by
    rcases List.mem_append.mp hm with hm | hm
    · rcases entry hm with em | ⟨i,hi,em⟩
      · exact .inl em
      exact .inr ⟨_,inst.pre.realSub i hi,em⟩
    rcases entry hm with em | ⟨i,hi,em⟩
    · exact .inl em
    exact .inr ⟨_,ht.subset (hs.pre.realSub i hi),em⟩
  have rel (a) (ha : a ∈ L) (c) (hc : c ∈ L)
      (e : ∀ u, Shift τ u → parityOver a.2 u = parityOver c.2 u) :
      parityOver a.2 z = parityOver c.2 z := by
    rcases ent a ha with ea | ⟨i,hi,ea⟩ <;> rcases ent c hc with ec | ⟨j,hj,ec⟩ <;>
      simp [ea,ec,parityOver] at e ⊢
    · exact h.fixed hs hj (fixed_dir e)
    · exact h.fixed hs hi (fixed_dir e)
    · exact h.same hs hi hj (same_dir e)
  have hz (x) (hx : τ.Dom x) : spectrumAt L x % 3 = 0 := by
    rw [he]
    have := ht.score hi hx
    omega
  have := spectrum_shift (.inl rfl) (fun _ hx _ hu => dom_translate hx hu) hz rel hv
  rw [he] at this
  omega

end KnuthChart
