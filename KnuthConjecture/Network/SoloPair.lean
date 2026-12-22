import KnuthConjecture.Network.CubeParity

set_option autoImplicit false

/-! # Two free signs detect an unequal translation

Reading the test twice, once for each value of a free sign, determines
the sum of the remaining terms modulo three. Consequently a translation
that preserves the test on such a square must flip both signs or neither.
-/

namespace KnuthChart

open KnuthMatrix KnuthNet.Degree KnuthNet

variable {σ : State145} {i j : Nat} {u v z x y : Bits}

theorem Solo.recover (h : Solo σ i u) (hi : Inst37 σ) (bit : x i = y i)
    (a : target σ x = target σ y) (b : target σ (xorDir x u) = target σ (xorDir y u)) :
    Degree.total σ x % 3 = Degree.total σ y % 3 := by
  have yes (t) : target σ t = true ↔ (bias σ + Degree.total σ t) % 3 = 0 :=
    target_iff (inst11_of_inst37 hi) _
  have ok := (yes x).symm.trans ((iff_of_eq (congrArg (· = true) a)).trans (yes y))
  have ok' := (yes _).symm.trans ((iff_of_eq (congrArg (· = true) b)).trans (yes _))
  have eq : term σ x i = term σ y i := congrArg signZ ((signBit_eq _ _).mpr bit)
  rw [h.total_sub hi,h.total_sub hi,eq] at ok'
  have one : term σ y i = 1 ∨ term σ y i = -1 := by unfold term signZ; split <;> simp
  omega

theorem Solo.split (h : Solo σ i u) (k : Solo σ j v) (hi : Inst37 σ)
    (flip : z i = true) (fix : z j = false) (x : Bits)
    (same : ∀ t ∈ [x,xorDir x u,xorDir x v,xorDir (xorDir x u) v],
      target σ t = target σ (xorDir t z)) : False := by
  have comm (t) : xorDir (xorDir t v) z = xorDir (xorDir t z) v := by
    funext l; simp [xorDir,Bool.xor_comm,Bool.xor_left_comm]
  have congr (t) (e : target σ t = target σ (xorDir t z))
      (f : target σ (xorDir t v) = target σ (xorDir (xorDir t v) z)) :=
    k.recover hi (x := t) (y := xorDir t z) (by simp [xorDir,fix]) e (comm t ▸ f)
  have a := congr x (same _ (by simp)) (same _ (by simp))
  have b := congr (xorDir x u) (same _ (by simp)) (same _ (by simp))
  have c : xorDir (xorDir x u) z = xorDir (xorDir x z) u := by
    funext l; simp [xorDir,Bool.xor_comm,Bool.xor_left_comm]
  have neg : term σ (xorDir x z) i = -term σ x i := by simp [term,signBit,xorDir,flip,signZ_not]
  rw [c,h.total_sub hi,h.total_sub hi,neg] at b
  have one : term σ x i = 1 ∨ term σ x i = -1 := by unfold term signZ; split <;> simp
  omega

#print axioms Solo.split

end KnuthChart
