import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.BlockedBalance

set_option autoImplicit false

/-! # Two freely chosen signs on either side of a full face -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {i j k v w u p : Nat} {b d π : Bool} {z x y : Bits} {W : List Nat}
    {t : Sig}


def mismatch (σ : State145) (π : Bool) (i : Nat) (x : Bits) : Bool :=
  xor (signBit σ x i) π

def selectPair (d a b : Bool) : Bool := (a == d) && (b == d)

structure ThreeFiber (σ : State145) (t : Sig) (u i j : Nat) (x y : Bits) : Prop where
  left : σ.Dom x
  right : σ.Dom y
  side : t x = t y
  rest : ∀ l ∈ σ.Re, l ∉ [u,i,j] → x l = y l

namespace ThreeFiber
variable (h : ThreeFiber σ t u i j x y)
include h

theorem symm : ThreeFiber σ t u i j y x :=
  ⟨h.right,h.left,h.side.symm,fun _ e off => (h.rest _ e off).symm⟩

theorem trans (k : ThreeFiber σ t u i j y z) : ThreeFiber σ t u i j x z :=
  ⟨h.left,k.right,h.side.trans k.side,fun _ e off => (h.rest _ e off).trans (k.rest _ e off)⟩

theorem swap : ThreeFiber σ t u j i x y :=
  ⟨h.left,h.right,h.side,fun _ e off => h.rest _ e fun hh =>
    off (((List.Perm.swap _ _ []).cons u).mem_iff.mp hh)⟩

end ThreeFiber

def Selected (σ : State145) (π d : Bool) (i j : Nat) (x : Bits) : Bool :=
  selectPair d (mismatch σ π i x) (mismatch σ π j x)

namespace FullFace
variable (h : FullFace σ τ t b)
include h

theorem choose_pair (hd : Direct τ u i j) (hx : σ.Dom x) (π a c : Bool) :
    ∃ y, ThreeFiber σ t u i j x y ∧ mismatch σ π i y = a ∧ mismatch σ π j y = c := by
  obtain ⟨z,hz,zi,_,rz⟩ := hd.left.select (xor (mismatch σ π i x) a)
  obtain ⟨w,hw,wj,_,rw⟩ := hd.right.select (xor (mismatch σ π j x) c)
  have he := hz.add hw
  have hn := hd.mobile.distinct
  have hs := hd.mobile.real
  refine ⟨_,⟨hx,dom_translate hx (he.lift h.sub.dom),?_,?_⟩,?_,?_⟩
  · rw [h.linear.map_xor,h.zero he,Bool.xor_false]
  · intro l hl off
    have mem := h.perm.mem_iff.mp hl
    simp at off
    simp [xorDir,rz _ mem off.2.1 off.1,rw _ mem off.2.2 off.1]
  · simp only [mismatch,signBit,xorDir,zi,rw _ hs.2.1 hn.2.2 hn.1,Bool.xor_false,xor_restore]
  simp only [mismatch,signBit,xorDir,wj,rz _ hs.2.2 hn.2.2.symm hn.2.1,Bool.false_xor,xor_restore]

theorem three_score (hr : Relates τ [u,i,j]) (hw : σ.Re.Perm (u::i::j::W))
    (hx : σ.Dom x) (hs : xor (t x) b = d) :
    target σ x = true ↔ (bias σ + (W.map (term σ x)).sum +
      (if Selected σ (triple τ u i j) d i j x then 0 else -signZ (xor (triple τ u i j) d))) % 3 = 0 := by
  have id (a c e π d : Bool) (he : xor e (xor a c) = xor π d) :
      (signZ e + signZ a + signZ c) % 3 =
      (if selectPair d (xor a π) (xor c π) then 0 else -signZ (xor π d)) % 3 := by
    let k := xor π d
    have fst : e = fourth false k a c := by
      unfold k
      rw [fourth,Bool.false_xor,← he]
      simp
    have sel : selectPair d (xor a π) (xor c π) = Restriction.agree3 k a c := by
      apply Bool.eq_iff_iff.mpr
      simp only [selectPair,Restriction.agree3,Bool.and_eq_true,beq_iff_eq,
        Bool.xor_comm a π,Bool.xor_comm c π, ← xor_move]
      exact ⟨fun ⟨u,v⟩ => ⟨u.symm,u.trans v.symm⟩,fun ⟨u,v⟩ => ⟨u.symm,(u.trans v).symm⟩⟩
    have sum := fourSum.positive k a c
    rw [fourSum,← fst] at sum
    rw [sel]
    change _ = (if Restriction.agree3 k a c then 0 else -signZ k) % 3
    split <;> split at sum <;> first | contradiction | omega
  have ph := h.sign_phase hr (fun _ hl => h.signs _ (hr.real _ hl)) hx
  rw [hs] at ph
  have he := id _ _ _ _ _ ph
  rw [target_iff (inst11_of_inst37 h.inst),sum_map_perm_int145 _ hw]
  change _ = (if Selected σ (triple τ u i j) d i j x then 0 else
    -signZ (xor (triple τ u i j) d)) % 3 at he
  simp only [List.map_cons,List.sum_cons,term]
  rw [Int.add_emod (bias σ + _),← he,← Int.add_emod]
  simp only [Int.add_assoc,Int.add_comm,Int.add_left_comm]

theorem score_along (hr : Relates τ [u,i,j]) (hw : σ.Re.Perm (u::i::j::W))
    (hf : ThreeFiber σ t u i j x y) (hs : xor (t x) b = d) :
    target σ y = true ↔ (bias σ + (W.map (term σ x)).sum +
      (if Selected σ (triple τ u i j) d i j y then 0 else -signZ (xor (triple τ u i j) d))) % 3 = 0 := by
  have nd := List.nodup_append.mp
    (show ([u,i,j] ++ W).Nodup from hw.nodup_iff.mp h.inst.normal.Renodup)
  have he (l) (hl : l ∈ W) : term σ y l = term σ x l := by
    have mem := hw.mem_iff.mpr (show l ∈ u::i::j::W by simp [hl])
    exact congrArg signZ ((signBit_eq σ l).mpr (hf.symm.rest l mem (fun e => nd.2.2 _ e _ hl rfl)))
  rw [h.three_score hr hw hf.right (by rw [← hf.side,hs] : xor (t y) b = d),
    List.map_congr_left he]

theorem answer_three (hr : Relates τ [u,i,j])
    (hf : ThreeFiber σ t u i j x y) (hs : xor (t x) b = d)
    (he : Selected σ (triple τ u i j) d i j x = Selected σ (triple τ u i j) d i j y) :
    target σ x = target σ y := by
  obtain ⟨W,hw⟩ := hr.remainder
  have hp := h.perm.trans hw
  rw [Bool.eq_iff_iff,h.three_score hr hp hf.left hs,h.score_along hr hp hf hs,he]

theorem sensitive_three (hr : Relates τ [u,i,j]) (len : 3 < σ.Re.length) (d : Bool) :
    ∃ x, σ.Dom x ∧ xor (t x) b = d ∧
      ∀ y z, ThreeFiber σ t u i j x y → ThreeFiber σ t u i j x z →
        target σ y = target σ z →
        Selected σ (triple τ u i j) d i j y = Selected σ (triple τ u i j) d i j z := by
  obtain ⟨W,hw⟩ := hr.remainder
  have hp := h.perm.trans hw
  have nd := List.nodup_append.mp
    (show ([u,i,j] ++ W).Nodup from hw.nodup_iff.mp h.clean.normal.Renodup)
  have sub : W ⊆ τ.Re := fun _ e => hw.mem_iff.mpr (by simp [e])
  have ne : W ≠ [] := by intro e;rw [hp.length_eq,e] at len;simp at len
  obtain ⟨z,hz,ez⟩ : ∃ z, Shift σ z ∧ t z = d := by
    cases d
    · exact ⟨_,Shift.origin σ,h.linear.zero⟩
    obtain ⟨x,hx,he⟩ := h.other hr
    refine ⟨_,difference_direction hx (h.sub.dom _ (base τ)),?_⟩
    rw [h.linear.map_xor,he,((h.dom _).mp (base τ)).2]
    cases b <;> rfl
  let c := signZ (xor (triple τ u i j) d)
  obtain ⟨v,hv,nz⟩ := signs_vary h.clean sub nd.2.1 ne (xorDir σ.sign z) (-bias σ - c)
  let x := xorDir v z
  have eq (l) : signed (xorDir σ.sign z) v l = term σ x l := by
    simp [signed,term,signBit,x,xorDir,Bool.xor_comm (z l) (v l)]
  rw [List.map_congr_left (fun i _ => eq i)] at nz
  have hs : xor (t x) b = d := by
    rw [show t x = xor b d by rw [show x = xorDir v z from rfl,h.linear.map_xor,
      ((h.dom _).mp hv).2,ez]]
    cases b <;> cases d <;> rfl
  refine ⟨x,dom_translate (h.sub.dom _ hv) hz,hs,?_⟩
  intro y z hy hz same
  have iff' := Bool.eq_iff_iff.mp same
  rw [h.score_along hr hp hy hs,h.score_along hr hp hz hs] at iff'
  unfold c at nz
  cases ey : Selected σ (triple τ u i j) d i j y <;>
    cases ez : Selected σ (triple τ u i j) d i j z <;> try rfl
  all_goals
    cases ec : xor (triple τ u i j) d <;> simp [ey,ez,ec,signZ] at iff' nz <;> omega

end FullFace
end KnuthChart
