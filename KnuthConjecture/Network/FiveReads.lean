import KnuthConjecture.Network.SignedInputs
import KnuthConjecture.Network.FiveProblem

set_option autoImplicit false

/-! # The gate bound for four primaries among five signs -/

namespace KnuthNet.Restriction

open KnuthMatrix KnuthChart TableSearch

def ordered := [A,B,C,W]

theorem reorder : quad.Perm ordered :=
  List.perm_append_comm (l₁ := [W]) (l₂ := [A,B,C])

theorem fifth_eq {k : Nat} (hk : k = 3 ∨ k = 4) (p c : Bool) :
    sumTest c (product p (ordered.take k) :: ordered) = five k p c := by
  funext t
  rcases hk with rfl | rfl
  · simp [sumTest, five, test4, ordered, product, fourSum, fourth]
    omega
  have shift : product p (ordered.take 4) t = fourth (xor p (W t)) (A t) (B t) (C t) := by
    change xor p (xor (A t) (xor (B t) (xor (C t) (xor (W t) false)))) = _
    rw [Bool.xor_false, fourth, Bool.xor_assoc p, Bool.xor_comm (W t)]
    simp only [Bool.xor_assoc]
  simp only [sumTest, five, test4, List.map_cons, List.sum_cons, shift, fourSum, ite_true]
  simp [ordered]
  omega

theorem four_cost {σ : State145} {a : Nat → Nat} {U L R : List Nat} {G : Program}
    {v : Values} {o u : Nat} {b c : Bool} (hi : Inst37 σ) (hc : Oriented σ b c)
    (act : Active σ.Dom (target σ) U G v o)
    (ha : ∀ i ∈ U, a i ∈ σ.Re ∧ Same σ.Dom (wire v i) (coord (a i)))
    (hp : σ.Re.Perm (u :: U.map a)) (he : (U.map a).Perm (L ++ R))
    (hr : Relates σ (u :: L)) (hd : σ.Fp.length = 4) (hm : σ.Re.length = 5)
    (hl : L.length = 3 ∨ L.length = 4) (hg : G.length ≤ 4) :
    L.length = 4 ∧ parityOver (u :: L) (oriented σ b σ.x0) = false ∧ c = true := by
  have perm := hp.trans (he.cons u)
  have len := perm.length_eq
  rw [List.length_cons] at len
  obtain ⟨l, hL, hu, hs⟩ := dependent (L := ordered) hi perm hr (by omega)
    ⟨R,rfl⟩ (by rw [← show 4 = ordered.length from rfl]; omega) b
  let p := parityOver (u :: L) (oriented σ b σ.x0)
  have h : (product p (ordered.take L.length) :: ordered).Perm (σ.Re.map l) := by
    have := perm.map l
    rw [List.map_cons, hu, hL] at this
    exact this.symm
  have inputs := he.map l
  rw [hL] at inputs
  obtain ⟨m⟩ := signed (inst11_of_inst37 hi) hc l h (reorder.trans inputs.symm) ha hs
  rw [fifth_eq hl] at m
  have no (low : Lower (five L.length p c) quad 5) : False := by
    have := low.cost act.chain act.sound act.result act.nd m
    omega
  rcases hl with h3 | h4
  · exact (no (h3.symm ▸ triple_lower p c)).elim
  refine ⟨h4, Classical.byContradiction fun bad => no ?_⟩
  rw [h4]
  exact product_lower p c bad

#print axioms four_cost

end KnuthNet.Restriction
