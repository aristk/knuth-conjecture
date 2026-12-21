import KnuthConjecture.Network.PairSensitivity

set_option autoImplicit false

/-! # A branching comparison cannot feed two conjunctions -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

namespace TwoCore

variable (h : TwoCore σ n a q i j r p b g T w H L)
include h

theorem private_end (hj : n.d j = 1) : False := by
  obtain ⟨f,o,hc⟩ := h.transmit
  obtain ⟨ρ,hr⟩ := h.rest false
  obtain ⟨k,still⟩ := hc.still hj hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hs⟩ := still.switched
  exact hs.impossible hj

theorem impossible : False := by
  have := h.budget.2.2
  have := List.count_pos_iff.mpr (h.basic.used _ h.left)
  have := List.count_pos_iff.mpr (h.basic.used _ h.right)
  by_cases hj : n.d j = 1
  · exact h.private_end hj
  exact h.flip_pair.private_end (by unfold Net.d at *;omega)

end TwoCore

theorem BranchRow.no_double (h : BranchRow σ n a q i j r p) (ht : TwoReaders n q g T) : False := by
  obtain ⟨b,hs⟩ := h.open_sum ⟨_,ht.gate,ht.conj,ht.arg⟩
  obtain ⟨w,hw⟩ := h.odd_pair ht
  obtain ⟨_,_,hc⟩ := TwoOpen.prune (show TwoOpen σ n a q i j r p b g T w from ⟨hs,hw⟩)
  exact hc.impossible


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem unlabelled : ¬LA k := by
  intro hl
  obtain ⟨_,_,_,ht⟩ := h.two_errors hl
  exact h.no_double ht.toTwoReaders

theorem smaller : Obstructed τ k a := h.eq.obstructed
  (h.below.earlier (by have := h.cmp.rank;omega)) (h.cmp.balanced.mpr h.balanced) h.unlabelled

theorem obstruction : ¬AndPorts k := by
  intro hp
  have rank : τ.Fp.length < σ.Fp.length := by have := h.cmp.rank;omega
  exact h.unlabelled (h.eq.labels_all (h.below.earlier rank) (h.below.symmetry _ h.cmp.clean rank)
    (h.cmp.balanced.mpr h.balanced) hp)

end PairTrace

#print axioms BranchRow.no_double
#print axioms PairTrace.obstruction

end KnuthNet
