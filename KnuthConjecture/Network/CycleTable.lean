import KnuthConjecture.Network.CycleSignals
import KnuthConjecture.Network.FiveMotion
import KnuthConjecture.Network.ParityPrefix
import KnuthConjecture.Network.SoloPartner
import KnuthConjecture.Network.BlockedFace
import KnuthConjecture.Network.ReadProducts

set_option autoImplicit false

/-! # The external part of a cyclic network on five independent signs

Fixing one of at most three primary positions leaves a single XOR
to supply every linear signal. With four positions an untouched
primary is a leaf of a read-once formula. See Chapter 13, §3.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality KnuthMenu

variable {σ : State145} {n : Net} {a : Nat → Nat}

theorem cube_free (hi : Inst37 σ) (hd : σ.Re.length = σ.Fp.length) : FreeOn σ σ.Re := by
  apply freeOn_of_ann _ hd
  intro t ht orth
  have hc := inst11_of_inst37 hi
  exact full hc hi.noAux _ ht (fun w hw => orth _ ((mem_freq hc w).mp hw))

/-- On one of the two faces of any primary, the remaining four signs
    have nonzero bias. Choose the sign phases as the four ordinary bits. -/
private theorem four_face (hi : Inst37 σ) (hm : σ.Re.length = 5)
    (free : FreeOn σ σ.Re) {i : Nat} (hi' : i ∈ σ.Re) :
    ∃ (e : Bits → Bits) (r : Nat), (∀ x, σ.Dom (e x)) ∧ (4 + r) % 3 ≠ 0 ∧
      Fixed (fun _ => True) (coord i ∘ e) ∧
      (∀ j ∈ σ.Re, ParityPrefix.Available [] (coord j ∘ e)) ∧
      ∀ x, target σ (e x) = MOD 3 r 4 x := by
  obtain ⟨b, ne⟩ : ∃ b, (bias σ + signZ b) % 3 ≠ 0 := by
    by_cases h : (bias σ + 1) % 3 = 0
    · exact ⟨true, by simp only [signZ, ite_true]; omega⟩
    exact ⟨false, h⟩
  let L := σ.Re.erase i
  have len : L.length = 4 := by rw [List.length_erase_of_mem hi', hm]
  obtain ⟨f, hf⟩ := label_range L (hi.normal.Renodup.erase i)
  let bits (x : Bits) (j : Nat) := xor (σ.sign j) (if j = i then b else x (f j))
  let e (x : Bits) := Classical.choose (free (bits x))
  have ok (x) : σ.Dom (e x) ∧ ∀ j ∈ σ.Re, e x j = bits x j :=
    Classical.choose_spec (free (bits x))
  let r := ((-(bias σ + signZ b + 4)) % 3).toNat
  have hr : (r : Int) = (-(bias σ + signZ b + 4)) % 3 := Int.toNat_of_nonneg (by omega)
  have fixed : Fixed (fun _ => True) (coord i ∘ e) :=
    ⟨xor (σ.sign i) b, fun x _ => by simp [coord, (ok x).2 i hi', bits]⟩
  refine ⟨e, r, fun x => (ok x).1, by omega, fixed, ?_, ?_⟩
  · intro j hj
    by_cases eq : j = i
    · subst j
      exact ⟨.const false, trivial, (Fixed.const _ _).same fixed⟩
    exact ⟨.inp (f j), trivial, Same.symm (Same.of_phase (b := σ.sign j)
      (fun x _ => by change e x j = _; rw [(ok x).2 j hj]; simp [bits, eq]; rfl))⟩
  intro x
  have val : (L.map (term σ (e x))) = (L.map f).map (fun j => signZ (x j)) := by
    rw [List.map_map]
    refine List.map_congr_left fun j hj => ?_
    obtain ⟨neq, mem⟩ := hi.normal.Renodup.mem_erase_iff.mp hj
    simp [term, signBit, xorDir, (ok x).2 j mem, bits, neq]
  have first : term σ (e x) i = signZ b := by
    simp [term, signBit, xorDir, (ok x).2 i hi', bits]
  rw [Bool.eq_iff_iff, target_iff (inst11_of_inst37 hi),
    sum_map_perm_int145 _ (List.perm_cons_erase hi'), List.map_cons, List.sum_cons,
    first, val, sum_map_perm_int145 _ hf, len, MOD, decide_eq_true_iff]
  have := range_signs x 4
  omega

theorem Opt.no_three_positions (ho : Opt σ.Dom (target σ) (Input σ) n) (hi : Inst37 σ)
    (hd : σ.Fp.length = 5) (hm : σ.Re.length = 5) (ha : Reads σ n a)
    (hx : n.X.length = 5) (hg : 0 < n.G.length) (small : n.G.length ≤ 5)
    (cost : (places n.X n.R).length ≤ 3) : False := by
  obtain ⟨q, hq, left⟩ : ∃ q ∈ n.X, ((places n.X n.R).filter (fun i => i != q)).length ≤ 2 := by
    by_cases em : places n.X n.R = []
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil n.X (by intro h; simp [h] at hx)
      exact ⟨q, hq, by simp [em]⟩
    obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ em
    have lt : ((places n.X n.R).filter (fun i => i != q)).length < (places n.X n.R).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨q, hq, by simp⟩
    exact ⟨q, (places.mem.mp hq).2, by omega⟩
  obtain ⟨e, r, he, ne, fixed, input, eq⟩ :=
    four_face hi hm (cube_free hi (by omega)) (real_of_mem hi (ha q hq).1)
  have ready (i) (hi' : i ∈ n.X) : ParityPrefix.Available [] (n.port i ∘ e) := by
    obtain ⟨w, hw, same⟩ := input (a i) (real_of_mem hi (ha i hi').1)
    exact ⟨w, hw, same.trans ((ha i hi').2.pull he).symm⟩
  obtain ⟨c, hc, len, forms⟩ :=
    ho.run.parity_prefix he ready q (((ha q hq).2.pull he).fixed fixed)
  obtain ⟨d, hw, gates, out⟩ := ho.run.chain.compile ho.live (List.ne_nil_of_length_pos hg)
    ho.run.sound ho.run.result he hc forms
  have low := kLower_four r d hw (fun x => (out x).trans (eq x))
  rw [knuthK, knuthDelta, ite_eq_right ne] at low
  let p := ((places n.X n.R).filter (fun i => i != q)).length
  change c.length + p + 1 = 2 ^ p at len
  change p ≤ 2 at left
  by_cases one : p ≤ 1
  · have := Nat.pow_le_pow_right (n := 2) (by omega) one
    omega
  have := Nat.pow_le_pow_right (n := 2) (by omega) left
  omega

#print axioms Opt.no_three_positions

end KnuthNet
