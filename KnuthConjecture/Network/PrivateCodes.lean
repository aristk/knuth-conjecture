import KnuthConjecture.Network.TwoCorrections

set_option autoImplicit false

/-! # Two disjoint pairs cannot each have a shifted input -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {T A B : Box} {w : Bits} {c : Nat} {s : Row}

variable {G H L : Program} {U V : List Nat} {o : Nat}

variable {F J K C E M : Box} {s' e z' y' α β γ : Nat} {v v' : Bits}

def firstCode (s t l r : Bool) : SignalCode :=
  fun d u _ _ q => xor l (xor (d && s) q) && xor r (xor (d && t) u)

def secondCode (s t l r : Bool) : SignalCode :=
  fun d _ i j _ => xor l (xor (d && s) i) && xor r (xor (d && t) j)

private theorem pair_test (s t l r a b u v w : Bool) (hs : s ≠ t) (ha : a ≠ b)
    (open' : Distinguishes true
      (onCube (firstCode s t l r) false true) (onCube (secondCode a b u v) false true))
    (shut : Distinguishes w
      (onCube (firstCode s t l r) true w) (onCube (secondCode a b u v) true w)) : False := by
  revert s t l r a b u v w
  decide +kernel

theorem TestsBoth.no_pairs {s t l r a b u v : Bool} (h : TestsBoth (firstCode s t l r) (secondCode a b u v))
    (hs : s ≠ t) (ha : a ≠ b) : False := by
  obtain ⟨hl,w,hr⟩ := h
  exact pair_test _ _ _ _ _ _ _ _ _ hs ha hl hr


namespace PairTrace
variable (h : PairTrace σ τ n a q i j r p b m k z f)
include h

theorem distinct_bits {s t : Bool} (hs : s = true ↔ Corrected n q r x)
    (ht : t = true ↔ Corrected n q r y) (ne : x ≠ y)
    (one : Corrected n q r x ∨ Corrected n q r y)
    (two : Corrected n q r z') (nx : x ≠ z') (ny : y ≠ z') : s ≠ t := by
  intro eq
  subst t
  have he := one.elim hs.mpr ht.mpr
  have hc : TwoCorrections n q r x y := ⟨hs.mp he,ht.mp he,ne⟩
  exact (hc.only h.toBranchRow two).elim nx.symm ny.symm

theorem not_merged_name (pack : Packed n) (hx : x ∈ k.X) (ha : AndInput k x) : a i ≠ a x := by
  have hi : i ∈ k.X := by rw [h.names];exact (List.mem_erase_of_ne h.ne).mpr h.left
  exact fun e => h.primary_not_merged pack hx ha (h.eq.reads.injective h.eq.opt h.smaller.varies hx hi e.symm)

theorem no_four (pack : Packed n) (hs : PrivateFour τ k a x y z' u A B) : False := by
  have nd := hs.nd
  simp at nd
  obtain ⟨s,t,l,r',se,te,ha⟩ := h.pair_bits pack hs.gate hs.conj hs.mem₁ hs.mem₂
    nd.1.1 hs.gq hs.gr
  obtain ⟨w,d,l',r'',we,de,hb⟩ := h.pair_bits pack hs.other hs.second hs.mem₃ hs.mem₄
    nd.2.2 hs.ti hs.tj
  have ne : a i ∉ [a y,a z',a u,a x] := by
    simp [h.not_merged_name pack hs.mem₁ ⟨_,hs.gate,hs.conj,hs.gq⟩,
      h.not_merged_name pack hs.mem₂ ⟨_,hs.gate,hs.conj,hs.gr⟩,
      h.not_merged_name pack hs.mem₃ ⟨_,hs.other,hs.second,hs.ti⟩,
      h.not_merged_name pack hs.mem₄ ⟨_,hs.other,hs.second,hs.tj⟩]
  have trial : TestsBoth (firstCode s t l r') (secondCode w d l' r'') :=
    h.tests hs.group ne (hs.outputs h.eq) ha hb
  have h1 := h.pair_corrected pack hs.gate hs.conj hs.mem₁ hs.mem₂ nd.1.1 hs.gq hs.gr
  have h2 := h.pair_corrected pack hs.other hs.second hs.mem₃ hs.mem₄ nd.2.2 hs.ti hs.tj
  refine trial.no_pairs ?_ ?_
  · rcases h2 with he | he <;> exact h.distinct_bits se te nd.1.1 h1 he (by grind) (by grind)
  rcases h1 with he | he <;> exact h.distinct_bits we de nd.2.2 h2 he (by grind) (by grind)

end PairTrace

#print axioms PairTrace.no_four
end KnuthNet
