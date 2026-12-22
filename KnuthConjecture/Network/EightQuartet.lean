import KnuthConjecture.Network.EightSplit
import KnuthConjecture.Network.TripleSum
import KnuthConjecture.Network.SignedInputs

set_option autoImplicit false

/-! # A nowhere-zero quartet is twice a majority sign -/

namespace KnuthNet.Eight

open KnuthMatrix KnuthChart KnuthEquality

open Restriction

variable {σ : State145} {u i j k : Nat} {B L : List Nat}

theorem assign (h : FreeOn σ B) (nd : B.Nodup) {vals : List Bool}
    (len : B.length = vals.length) :
    ∃ x, σ.Dom x ∧ B.map (signBit σ x) = vals := by
  obtain ⟨f,hf⟩ := index_list nd len
  obtain ⟨x,hx,e⟩ := h.oriented false f
  refine ⟨x,hx,?_⟩
  rw [← hf]
  exact List.map_congr_left (fun j hj => by simpa [oriented] using e _ hj)

theorem Never.short (h : Never σ L) (nd : B.Nodup) (sub : B ⊆ L)
    (len : L.length = 4) (free : FreeOn σ B) : B.length ≤ 3 := by
  apply Nat.le_of_not_gt
  intro long
  have pm := perm_of_nodup_subset145 _ _ nd sub (by omega)
  obtain ⟨x,hx,e⟩ := assign free nd (vals := [true,true,false,false])
    (by change _ = 4;exact pm.length_eq.trans len)
  apply h _ hx
  rw [scoreOn,sum_map_perm_int145 _ pm.symm,show term σ x = signZ ∘ signBit σ x from rfl,
    ← List.map_map,e]
  rfl

theorem Never.perm (h : Never σ L) (pm : L.Perm B) : Never σ B := by
  intro x hx
  unfold scoreOn
  rw [sum_map_perm_int145 _ pm.symm]
  exact h _ hx

private theorem mixed (h : Never σ [u,i,j,k]) {x : Bits} (hx : σ.Dom x)
    (diff : ¬(signBit σ x i = signBit σ x j ∧ signBit σ x j = signBit σ x k)) :
    signBit σ x u = fourth true (signBit σ x i) (signBit σ x j) (signBit σ x k) := by
  apply Classical.byContradiction
  intro ne
  have eq := Bool.eq_not_of_ne ne
  simp only [fourth,Bool.true_xor,Bool.not_not] at eq
  have pos := fourSum.positive (signBit σ x i) (signBit σ x j) (signBit σ x k)
  rw [ite_eq_right (by simpa [agree3] using diff)] at pos
  simp only [fourSum,fourth,Bool.false_xor,← eq] at pos
  apply h _ hx
  simp only [scoreOn,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,term,pos]
  rfl

private theorem phase (h : Never σ [u,i,j,k]) (free : FreeOn σ [i,j,k])
    (nd : [i,j,k].Nodup) {x : Bits} (hx : σ.Dom x) :
    signBit σ x u = fourth true (signBit σ x i) (signBit σ x j) (signBit σ x k) := by
  by_cases d : signBit σ x i = signBit σ x j ∧ signBit σ x j = signBit σ x k
  · let b := signBit σ x k
    obtain ⟨y,hy,ey⟩ := assign free nd (vals := [!b,b,b]) rfl
    obtain ⟨t,ht,et⟩ := assign free nd (vals := [b,!b,b]) rfl
    simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at ey et
    have vy := mixed h hy (by simp [ey])
    have vt := mixed h ht (by simp [et])
    let z := xorDir x (xorDir y t)
    have hz : σ.Dom z := dom_translate hx (difference_direction hy ht)
    have combo (r) : signBit σ z r =
        xor (signBit σ x r) (xor (signBit σ y r) (signBit σ t r)) := by
      simp only [z,signBit,xorDir]
      rw [xor_exchange (σ.sign r) (y r) (σ.sign r) (t r),Bool.xor_self,Bool.false_xor,Bool.xor_assoc]
    have a : signBit σ x i = b := d.1.trans d.2
    have c : signBit σ x j = b := d.2
    have k' : signBit σ x k = b := rfl
    have vz := mixed h hz (by simp only [combo,ey,et,a,c,k'];cases b <;> decide)
    simp only [combo,vy,vt,ey,et,a,c,k'] at vz
    rw [a,c,k']
    simpa [fourth] using vz
  exact mixed h hx d

theorem Never.major (h : Never σ L) (pm : L.Perm [u,i,j,k])
    (free : FreeOn σ [i,j,k]) (nd : [i,j,k].Nodup) (x : Bits) (hx : σ.Dom x) :
    scoreOn σ L x = 2 * signZ (KnuthChart.major (signBit σ x i)
      (signBit σ x j) (signBit σ x k)) := by
  rw [← fourSum.major,scoreOn,sum_map_perm_int145 _ pm]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero,term,
    phase (h.perm pm) free nd hx,fourSum]

end KnuthNet.Eight
