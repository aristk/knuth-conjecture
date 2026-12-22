import KnuthConjecture.Network.OddSigns
import KnuthConjecture.Network.AfterAux

set_option autoImplicit false

/-! # Four signs and the parity of all five as inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart Restriction

namespace Narrow

variable {σ τ : State145} {n : Net} {a : Nat → Nat} {q u : Nat}

theorem no_parity (h : Narrow σ τ n a) (hq : q ∈ n.X)
    (hd : τ.Fp.length = 5) (hg : n.G.length ≤ 5)
    (hp : τ.Re.Perm (u :: (n.X.erase q).map a))
    (he : ∀ z, Shift τ z → z (a q) = parityOver τ.Re z) : False := by
  let B := (n.X.erase q).map a
  have ht (i) (hi : i ∈ n.X.erase q) : a i ∈ B := List.mem_map.mpr ⟨_,hi,rfl⟩
  have hm (i) (hi : i ∈ n.X.erase q) : a i ∈ τ.Re :=
    hp.mem_iff.mpr (List.mem_cons_of_mem _ (ht i hi))
  have hl : B.length = 4 := by
    have := h.size
    simp only [B,List.length_map,List.length_erase_of_mem hq]
    omega
  have free : FreeOn τ (u :: B) := by
    apply freeOn_of_ann _ (by simp [hd,hl])
    intro v hv hz
    let z := spanShift (chartDirs τ.Fp τ.dir) v
    have hs : Shift τ z := ⟨v, by funext i; simp [z]⟩
    have zero (i) (hi : i ∈ τ.Re) : z i = false :=
      (spanShift_chart37 _ _ _ _).trans (hz _ (List.mem_map.mpr ⟨i,hp.mem_iff.mp hi,rfl⟩))
    apply h.span v hv
    intro w hw
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hw
    rw [← spanShift_chart37]
    by_cases e : i = q
    · subst i; exact (he z hs).trans (par_zero zero)
    exact zero _ (hm _ ((List.mem_erase_of_ne e).mpr hi))
  obtain ⟨b,c,hc⟩ := orientation τ
  obtain ⟨l,heq,real⟩ := odd_basis h.fit.inst hp free hl b
  have pm : (signedFive true).Perm (τ.Re.map l) := heq ▸ (hp.map l).symm
  let D := sectionOdd τ b
  have incl (x) (hx : D x) : τ.Dom x := hx.1
  have read (i) (hi : i ∈ n.X.erase q) : a i ∈ τ.Re ∧ Same D (wire n.v i) (coord (a i)) :=
    ⟨hm i hi, (h.reads _ (List.erase_subset hi)).2.restrict incl⟩
  have fixed : Fixed D (n.port q) := by
    apply ((h.reads q hq).2.restrict incl).fixed
    apply Fixed.of_eq
    intro x hx y hy
    apply bxor_false145
    rw [show xor (coord (a q) x) (coord (a q) y) = xorDir x y (a q) from rfl,
      he _ (difference_direction hx.1 hy.1)]
    have hh := hx.2.trans hy.2.symm
    have lin := parityOver_boolLinear τ.Re
    change parityOver τ.Re (xorDir (fun _ => b) (xorDir τ.sign x)) =
      parityOver τ.Re (xorDir (fun _ => b) (xorDir τ.sign y)) at hh
    rw [lin.map_xor,lin.map_xor,lin.map_xor,lin.map_xor] at hh
    rw [lin.map_xor,show parityOver τ.Re x = parityOver τ.Re y by simpa using hh,Bool.xor_self]
  have tail : B.map l = quad := (List.cons.inj heq).2
  obtain ⟨m⟩ := signed h.fit.inst hc l pm (List.Perm.of_eq tail.symm) read real
  rw [as_five] at m
  have nd := h.fit.run.lin.inputs
  obtain ⟨m'⟩ := m.constant nd hq fixed
  have low : Restriction.Lower (five 4 true c) ((fun _ => false) :: quad) 6 :=
    Restriction.Lower.discard (id : Quad → Quad) ⟨false,fun _ => rfl⟩ (odd_four c)
  have := low.cost h.chain (h.fit.run.sound.restrict incl)
    (h.fit.run.result.restrict incl) nd m'
  omega

#print axioms no_parity

end Narrow
end KnuthNet
