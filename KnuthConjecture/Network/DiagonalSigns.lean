import KnuthConjecture.Network.CubeParity
import KnuthConjecture.Network.FiveBalance

set_option autoImplicit false

/-! # Identifying two independent signs

On the face where the signs agree, their sum modulo three is the
negative of the remaining sign. The other coordinates remain free.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ : State145} {i j : Nat}

structure Diagonal (σ τ : State145) (i j : Nat) : Prop where
  clean : Inst37 τ
  rank : τ.Fp.length + 1 = σ.Fp.length
  real : τ.Re = σ.Re.erase i
  domain : ∀ x, τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = signBit σ x j
  answer : ∀ x, τ.Dom x → target τ x = target σ x

theorem diagonal (hi : Inst37 σ) (hd : σ.Re.length = σ.Fp.length)
    (lo : 4 ≤ σ.Fp.length) (left : i ∈ σ.Re) (right : j ∈ σ.Re) (ne : i ≠ j) :
    ∃ τ, Diagonal σ τ i j := by
  obtain ⟨z,hz⟩ := independent_solo hi hd left
  have move : xor11 i j z = true := by simp [xor11,hz.flip,hz.rest _ right ne.symm]
  obtain ⟨η,he,hr,dom,hs⟩ := impose (inst11_of_inst37 hi) hz.shift
    (boolLinear_pair114 i j) move (xor (σ.sign i) (σ.sign j))
  let W := σ.Re.erase i
  have hj : j ∈ W := (List.mem_erase_of_ne ne.symm).mpr right
  have rest (t) (ht : t ∈ W) := hi.normal.Renodup.mem_erase_iff.mp ht
  have co : Coordinates η W := by
    apply Coordinates.of_extension hi (hi.normal.Renodup.erase i) List.erase_subset
    · intro u hu zero
      obtain ⟨old,eq⟩ := (hs u).mp hu
      apply old.zero_of_real hi
      intro t ht
      by_cases e : t = i
      · subst t
        exact (bxor_false145 eq).trans (zero _ hj)
      exact zero _ ((List.mem_erase_of_ne e).mpr ht)
    intro u hu
    cases e : xor11 i j u
    · exact ⟨_,(hs u).mpr ⟨hu,e⟩,fun _ _ => rfl⟩
    refine ⟨_,(hs _).mpr ⟨hu.add hz.shift,?_⟩,fun t ht => ?_⟩
    · unfold xor11 at e move
      rw [(boolLinear_pair114 i j).map_xor,e,move];rfl
    simp [xorDir,hz.rest _ (rest t ht).2 (rest t ht).1]
  let s := fun t => if t = j then !σ.sign t else σ.sign t
  obtain ⟨τ,h⟩ := co.present he s (bias σ)
  have size := h.rank
  have len : W.length + 1 = σ.Re.length := by
    unfold W
    rw [List.length_erase_of_mem left]
    omega
  have clean := h.clean (by rw [h.phi];omega)
  have plane (x) : τ.Dom x ↔ σ.Dom x ∧ signBit σ x i = signBit σ x j := by
    rw [h.points,dom]
    simp only [signBit,xorDir]
    have eq (a b c d : Bool) : xor c d = xor a b ↔ xor a c = xor b d := by
      have cancel (p q : Bool) : p = q ↔ xor p q = false :=
        ⟨fun h => h ▸ Bool.xor_self _,bxor_false145⟩
      rw [cancel, cancel (xor a c)]
      simp [Bool.xor_comm,Bool.xor_left_comm]
    rw [eq]
  refine ⟨_,clean,by omega,h.real,plane,fun x hx => ?_⟩
  have same : term σ x i = term σ x j := congrArg signZ ((plane x).mp hx).2
  have neg : term τ x j = -term σ x j := by
    simp [term,signBit,xorDir,h.signs,s,signZ_not]
  have keep (t) (ht : t ∈ W.erase j) : term τ x t = term σ x t := by
    have nd : W.Nodup := hi.normal.Renodup.erase i
    simp [term,signBit,xorDir,h.signs,s,(nd.mem_erase_iff.mp ht).1]
  have order : σ.Re.Perm (i :: j :: W.erase j) :=
    (List.perm_cons_erase left).trans ((List.perm_cons_erase hj).cons _)
  rw [Bool.eq_iff_iff,target_iff h.inst,target_iff (inst11_of_inst37 hi),
    h.real,sum_map_perm_int145 _ (List.perm_cons_erase hj),sum_map_perm_int145 _ order]
  simp only [List.map_cons,List.sum_cons,same,neg,List.map_congr_left keep]
  have := h.constant
  omega

end KnuthChart
