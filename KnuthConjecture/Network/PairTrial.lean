import KnuthConjecture.Network.TrioDirect

set_option autoImplicit false

/-! # Sensitive assignments with three equal signs -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


/-- At the centre, changing either observed sign together with the unread
sign changes the answer. -/
structure PairTrial (σ : State145) (w i j : Nat) (x : Bits) : Prop where
  dom : σ.Dom x
  same : signBit σ x i = signBit σ x j
  left : ∃ y, σ.Dom y ∧ target σ x ≠ target σ y ∧
    ∀ l ∈ σ.Re, l ≠ w → l ≠ i → x l = y l
  right : ∃ y, σ.Dom y ∧ target σ x ≠ target σ y ∧
    ∀ l ∈ σ.Re, l ≠ w → l ≠ j → x l = y l

theorem PairTrial.swap (h : PairTrial σ w i j x) : PairTrial σ w j i x :=
  ⟨h.dom,h.same.symm,h.right,h.left⟩

theorem trial_bit (hi : Inst37 σ) (hx : σ.Dom x) (hw : w ∈ σ.Re) (hm : i ∈ σ.Re)
    (ne : i ≠ w) (hf : FlipPair σ i w) (he : signBit σ x i = signBit σ x w)
    (nz : (bias σ + (σ.Re.map (term σ x)).sum) % 3 ≠ (-signZ (signBit σ x i)) % 3) :
    ∃ y, σ.Dom y ∧ target σ x ≠ target σ y ∧ ∀ l ∈ σ.Re, l ≠ w → l ≠ i → x l = y l := by
  obtain ⟨z,hz,zi,zw,rest⟩ := hf
  have move : Motion σ (fun _ => false) i w z := ⟨hz,rfl,zi,zw,rest⟩
  exact ⟨_,dom_translate hx hz,fun eq => nz (move.test hi hm hw ne he eq),
    fun l hl nw ni => by simp [xorDir,rest _ hl ni nw]⟩

theorem trials (hi : Inst37 σ) (hx : σ.Dom x) (hw : σ.Re.Perm (w::i::j::W))
    (hf : FlipPair σ i w) (hg : FlipPair σ j w)
    (hp : parityOver [w,i,j] (signBit σ x) = b)
    (nz : (W.map (term σ x)).sum % 3 ≠ (-bias σ - signZ b) % 3) :
    ∃ y, PairTrial σ w i j y ∧ signBit σ y i = b ∧ ∀ l ∈ W, x l = y l := by
  have nd := hw.nodup_iff.mp hi.normal.Renodup
  have nw := List.nodup_append.mp (show ([w,i,j] ++ W).Nodup from nd)
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have wi : w ≠ i := nd.1.1
  have wj : w ≠ j := nd.1.2.1
  have ij : i ≠ j := nd.2.1.1
  have iw := hw.mem_iff.mpr (by simp : i ∈ w::i::j::W)
  have jw := hw.mem_iff.mpr (by simp : j ∈ w::i::j::W)
  have ww := hw.mem_iff.mpr (List.mem_cons_self (a := w))
  obtain ⟨v,hv,vi,vw,vr⟩ := hf.select (xor (signBit σ x i) b)
  obtain ⟨u,hu,uj,uw,ur⟩ := hg.select (xor (signBit σ x j) b)
  let y := xorDir x (xorDir v u)
  have hy : σ.Dom y := dom_translate hx (hv.add hu)
  have same (l) (hl : l ∈ W) : x l = y l := by
    have mem : l ∈ σ.Re := hw.mem_iff.mpr (by simp [hl])
    have hn (p) (hp : p ∈ [w,i,j]) := (nw.2.2 _ hp _ hl).symm
    simp [y,xorDir,vr _ mem (hn i (by simp)) (hn w (by simp)),
      ur _ mem (hn j (by simp)) (hn w (by simp))]
  have yi : signBit σ y i = b := by
    simp [y,signBit,xorDir,vi,ur _ iw ij wi.symm,Bool.xor_left_comm,Bool.xor_comm]
  have yj : signBit σ y j = b := by
    simp [y,signBit,xorDir,uj,vr _ jw ij.symm wj.symm,Bool.xor_left_comm,Bool.xor_comm]
  have yw : signBit σ y w = b := by
    change xor (signBit σ x w) (xor (signBit σ x i) (xor (signBit σ x j) false)) = b at hp
    change xor (σ.sign w) (xor (x w) (xor (v w) (u w))) = _
    rw [← Bool.xor_assoc,vw,uw]
    simpa [signBit,xorDir,Bool.xor_assoc,Bool.xor_comm,Bool.xor_left_comm] using hp
  have total : (bias σ + (σ.Re.map (term σ y)).sum) % 3 ≠ (-signZ b) % 3 := by
    rw [sum_map_perm_int145 _ hw]
    have eq (l) (hl : l ∈ W) : term σ y l = term σ x l :=
      congrArg signZ ((signBit_eq σ l).mpr (same _ hl).symm)
    simp only [List.map_cons,List.sum_cons,List.map_congr_left eq]
    simp only [term,yi,yj,yw] at nz ⊢
    intro ho; apply nz;omega
  exact ⟨y,⟨hy,yi.trans yj.symm,trial_bit hi hy ww iw wi.symm hf (yi.trans yw.symm)
    (by rw [yi];exact total),trial_bit hi hy ww jw wj.symm hg (yj.trans yw.symm)
    (by rw [yj];exact total)⟩,yi,same⟩

end KnuthChart
