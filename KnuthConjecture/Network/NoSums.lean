import KnuthConjecture.Network.RotationCost

set_option autoImplicit false

/-! # Excluding all branching sums of two primary inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

theorem PairTrace.impossible (h : PairTrace σ τ n a q i j r p b m k z f) (pack : Packed n) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hr⟩ := h.rotation pack
  exact hr.impossible

theorem BranchRow.impossible_packed (h : BranchRow σ n a q i j r p) (pack : Packed n) : False := by
  obtain ⟨τ,b,hc | hc⟩ := h.exact
  · obtain ⟨_,_,_,_,ht⟩ := h.restrict hc
    exact ht.impossible pack
  obtain ⟨_,_,_,_,ht⟩ := h.swap.restrict hc
  exact ht.impossible pack

theorem FunctionalPair.impossible (h : FunctionalPair σ n a q i j) : False := by
  obtain ⟨_,_,hr,pack,_⟩ := h.realize
  exact hr.impossible_packed pack

theorem BranchRow.impossible (h : BranchRow σ n a q i j r p) : False :=
  (show FunctionalPair σ n a q i j from
    ⟨h.toMainCase,h.turn.aux,h.branch,h.left,h.right,h.ne,h.signal⟩).impossible

theorem MainCase.no_pair_sum (h : MainCase σ n a) (hq : q ∈ n.Y) (hd : 3 ≤ n.d q)
    (hi : i ∈ n.X) (hj : j ∈ n.X) (ne : i ≠ j) :
    ¬Same σ.Dom (n.port q) (fun v => xor (n.v v i) (n.v v j)) :=
  fun hs => (show FunctionalPair σ n a q i j from ⟨h,hq,hd,hi,hj,ne,hs⟩).impossible

#print axioms MainCase.no_pair_sum
end KnuthNet
