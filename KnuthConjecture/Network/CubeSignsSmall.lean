import KnuthConjecture.Network.CubeFace
import KnuthConjecture.Network.CycleTable
import KnuthConjecture.Network.TripleSum

set_option autoImplicit false

/-! # Two points with the same answer

Prescribe signs separately on the fixed and the flipped part of a
translation. Pairs of opposite signs and triples of equal signs both
sum to zero modulo three. Only a singleton has to be left over.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ : State145} {z : Bits}

/-- On independent signs the only length that cannot sum to zero
modulo three is one. -/
theorem cancel_signs : ∀ L : List Nat, L.Nodup →
    ∃ w : Bits, (L.map (fun i => signZ (w i))).sum % 3 = if L.length = 1 then 1 else 0
  | [], _ => ⟨fun _ => false, rfl⟩
  | [_], _ => ⟨fun _ => false, rfl⟩
  | i :: j :: L, nd => by
    by_cases len : L.length = 1
    · obtain ⟨_,rfl⟩ := List.length_eq_one_iff.mp len
      exact ⟨fun _ => false,rfl⟩
    obtain ⟨w, hw⟩ := cancel_signs L nd.tail.tail
    let u : Bits := fun k => if k = i then true else if k = j then false else w k
    have ne : j ≠ i := fun e => (List.nodup_cons.mp nd).1 (e ▸ (show j ∈ j :: L from List.mem_cons_self))
    have same (k) (hk : k ∈ L) : signZ (u k) = signZ (w k) := by
      have ei : k ≠ i := fun e => (List.nodup_cons.mp nd).1 (List.mem_cons_of_mem j (e ▸ hk))
      have ej : k ≠ j := fun e => (List.nodup_cons.mp nd.tail).1 (e ▸ hk)
      simp [u,ei,ej]
    refine ⟨u, ?_⟩
    rw [List.map_cons, List.map_cons,List.sum_cons,List.sum_cons, List.map_congr_left same]
    rw [ite_eq_right len] at hw
    simp [u,ne,signZ] at *
    omega

theorem cube_coincidence (hi : Inst37 σ) (hd : σ.Re.length = σ.Fp.length)
    (hb : Balanced σ) (lo : 3 ≤ σ.Fp.length) (z : Bits) :
    ∃ x, σ.Dom x ∧ target σ x = target σ (xorDir x z) ∧
      (σ.Fp.length % 2 = 0 → parityOver σ.Re z = false → target σ x = true) := by
  let L := σ.Re.filter z
  let R := σ.Re.filter fun i => !z i
  have perm : (L ++ R).Perm σ.Re := List.filter_append_perm z σ.Re
  have len : L.length + R.length = σ.Fp.length := by simpa using perm.length_eq.trans hd
  obtain ⟨u, hu⟩ := cancel_signs L (hi.normal.Renodup.filter _)
  obtain ⟨v, hv⟩ := cancel_signs R (hi.normal.Renodup.filter _)
  obtain ⟨x, hx, hw⟩ := (cube_free hi hd).oriented false
    (fun i => if z i then u i else v i)
  have f (i) (hm : i ∈ σ.Re) : term σ x i = signZ (if z i then u i else v i) :=
    congrArg signZ (by simpa [oriented] using hw i hm)
  have hL (i) (hm : i ∈ L) : term σ x i = signZ (u i) := by
    obtain ⟨h, e⟩ := List.mem_filter.mp hm
    rw [f i h,ite_eq_left e]
  have hR (i) (hm : i ∈ R) : term σ x i = signZ (v i) := by
    obtain ⟨h, e⟩ := List.mem_filter.mp hm
    rw [f i h,ite_eq_right (by simpa using e)]
  have l (i) (hm : i ∈ L) : term σ (xorDir x z) i = -term σ x i := by
    simp [term,signBit,xorDir,(List.mem_filter.mp hm).2,signZ_not]
  have r (i) (hm : i ∈ R) : term σ (xorDir x z) i = term σ x i := by
    have e : z i = false := by simpa using (List.mem_filter.mp hm).2
    simp [term,signBit,xorDir,e]
  have e : bias σ % 3 = 0 := hb.1
  have neg (A : List Nat) : (A.map (fun i => -term σ x i)).sum =
      -(A.map (term σ x)).sum := by
    induction A with
    | nil => simp
    | cons j A ih => simp only [List.map_cons,List.sum_cons,ih]; omega
  refine ⟨x,hx,?_,?_⟩
  · rw [Bool.eq_iff_iff, target_iff (inst11_of_inst37 hi), target_iff (inst11_of_inst37 hi),
      sum_map_perm_int145 _ perm.symm, sum_map_perm_int145 (term σ (xorDir x z)) perm.symm,
      List.map_append,List.map_append,List.sum_append,List.sum_append,List.map_congr_left l,
      List.map_congr_left r,neg,List.map_congr_left hL,List.map_congr_left hR]
    split at hu <;> split at hv <;> omega
  · intro even empty
    rw [parityOver_filter145,decide_eq_false_iff_not] at empty
    change ¬ L.length % 2 = 1 at empty
    rw [target_iff (inst11_of_inst37 hi),sum_map_perm_int145 _ perm.symm,
      List.map_append,List.sum_append,List.map_congr_left hL,List.map_congr_left hR]
    split at hu <;> split at hv <;> omega

theorem cube_no_anti (hi : Inst37 σ) (hd : σ.Re.length = σ.Fp.length)
    (hb : Balanced σ) (lo : 3 ≤ σ.Fp.length) : ¬Anti σ := by
  rintro ⟨v, _, h⟩
  obtain ⟨x, hx, he, _⟩ := cube_coincidence hi hd hb lo v
  have := h x hx
  rw [he, Bool.xor_self] at this
  contradiction

/-- An even translation of an even number of independent signs
has a pair of accepting points and a pair of rejecting points. -/
theorem even_overlap (hi : Inst37 σ) (hd : σ.Re.length = σ.Fp.length)
    (hb : Balanced σ) (lo : 3 ≤ σ.Fp.length) (even : σ.Fp.length % 2 = 0)
    (hz : parityOver σ.Re z = false) (b : Bool) :
    ∃ x, σ.Dom x ∧ target σ x = b ∧ target σ (xorDir x z) = b := by
  obtain ⟨x,hx,he,h⟩ := cube_coincidence hi hd hb lo z
  have yes := h even hz
  have also := he.symm.trans yes
  cases b
  · obtain ⟨i,hm⟩ := List.exists_mem_of_ne_nil σ.Re
      (fun e => by rw [e, List.length_nil] at hd; omega)
    obtain ⟨v,hv⟩ := independent_solo hi hd hm
    refine ⟨_,dom_translate hx hv.shift,Bool.eq_false_iff.mpr (hv.exclusive hi yes),?_⟩
    rw [show xorDir (xorDir x v) z = xorDir (xorDir x z) v from by
      funext j; simp [xorDir,Bool.xor_comm,Bool.xor_left_comm]]
    exact Bool.eq_false_iff.mpr (hv.exclusive hi also)
  exact ⟨_,hx,yes,also⟩

#print axioms even_overlap

end KnuthChart
