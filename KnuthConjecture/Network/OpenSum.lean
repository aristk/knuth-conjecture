import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.PairRest

set_option autoImplicit false

/-! # The eight-unit budget for the side where two signs cancel -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

structure OpenSum (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat)
    (r : Row) (p : Nat) (b : Bool) : Prop extends BranchRow σ n a q i j r p where
  flip : FlipPair σ (a i) (a j)
  rest : ∀ d, ∃ ρ, PairRest σ ρ (a i) (a j) b d
  blocks : ∀ g ∈ n.G, g.conj = true → g.reads q →
    Fixed (fun v => σ.Dom v ∧ xor11 (a i) (a j) v = !b) (n.port g.dst)

theorem PairTrace.open_sum (h : PairTrace σ τ n a q i j r p b m k z f) (ha : AndInput n q) :
    OpenSum σ n a q i j r p b :=
  ⟨h.toBranchRow,h.flip ha,h.cmp.rest h.big h.balanced (h.flip ha),fun _ => h.blocks⟩

namespace OpenSum
variable (h : OpenSum σ n a q i j r p b)
include h

theorem swap : OpenSum σ n a q j i r p b := by
  have eq : xor11 (a j) (a i) = xor11 (a i) (a j) := by funext v;exact Bool.xor_comm _ _
  refine ⟨h.toBranchRow.swap,h.flip.symm,?_,by rw [eq];exact h.blocks⟩
  intro d
  obtain ⟨ρ,hs⟩ := h.rest (xor d (!b))
  refine ⟨_,hs.clean,hs.balanced,hs.perm.trans (.swap _ _ _),hs.rank,hs.price,?_,by rw [eq];exact hs.answer⟩
  intro v
  rw [eq,hs.dom]
  have iff (w x e d : Bool) : xor w x = e ∧ w = xor d e ↔ xor w x = e ∧ x = d := by
    apply and_congr_right
    intro eq
    rw [← eq, Bool.xor_comm w x, xor_move]
    exact Bool.xor_left_inj.trans eq_comm
  exact and_congr_right (fun _ => iff _ _ _ _)

theorem cost (hr : PairRest σ ρ (a i) (a j) b d) (fit : Fit ρ m) :
    n.price ≤ m.price + 8 ∧ (m.price + 8 ≤ n.price → 16 ≤ phi11 ρ) := by
  have := h.big
  have := h.price
  have := hr.price
  have := hr.rank
  by_cases hp : 16 ≤ phi11 ρ
  · have := h.lowerIH.large fit (by omega) (by omega)
    exact ⟨by omega,fun _ => hp⟩
  have := phi_even11 ρ
  have eq : phi11 ρ = 14 := by omega
  have hd : ρ.Fp.length = 4 := by
    have := h.toMainCase.six
    have := h.index
    have := hr.perm.length_eq
    simp only [List.length_cons] at this
    rw [phi11,hr.clean.noAux] at eq
    omega
  have hm : ρ.Re.length = 5 := by rw [phi11,hr.clean.noAux,hd] at eq;omega
  have ne : ¬Relates ρ ρ.Re := by
    intro he
    obtain ⟨w,hw,hf⟩ := balanced_flip fit.inst hr.balanced
    have := he.direction hw
    rw [parityOver_filter145,List.filter_eq_self.mpr hf,hm] at this
    contradiction
  have hs : Strict ρ := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨_,_,_,ht⟩ := (triangle_fourteen hr.clean hd hm ne hn).2
    exact ht.not_isolated (isolated_of_free (balanced_free fit.inst hr.balanced)
      (ht.real _ List.mem_cons_self))
  have := hs m fit
  omega

end OpenSum

theorem BranchRow.open_sum (h : BranchRow σ n a q i j r p) (ha : AndInput n q) :
    ∃ b, OpenSum σ n a q i j r p b := by
  obtain ⟨_,b,hc | hc⟩ := h.exact
  · obtain ⟨_,_,_,_,ht⟩ := h.restrict hc
    exact ⟨b,ht.open_sum ha⟩
  obtain ⟨_,_,_,_,ht⟩ := h.swap.restrict hc
  exact ⟨b,(ht.open_sum ha).swap⟩

#print axioms OpenSum.cost
#print axioms BranchRow.open_sum
end KnuthNet
