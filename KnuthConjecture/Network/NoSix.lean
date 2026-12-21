import KnuthConjecture.Network.RepeatedPairs

set_option autoImplicit false

/-! # The five-unit bound for fixing a single auxiliary signal -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h

local notation "τ₀" => cut11 σ t p false


theorem twice (pack : Packed n) (hp : PairedAt k A i j) : k.d i = 2 ∧ k.d j = 2 := by
  obtain ⟨ha,ac,hi,hj,ne,ai,aj⟩ := hp
  have sm := h.obstruction pack false
  apply (sm.same_degree ha ac hi hj ne ai aj).resolve_left
  rintro ⟨di,dj⟩
  obtain ⟨_,_,_,hc⟩ := sm.block hi ha ac ai
  obtain ⟨_,_,_,hp⟩ := hc.private_four di hj ne.symm aj dj
  exact h.no_four pack hp

theorem no_duplicate (pack : Packed n) (hp : PairedAt k A i j) (ht : PairedAt k B i j)
    (ne : A ≠ B) : False :=
  ne (h.lone pack hp (h.twice pack hp).1 (h.twice pack hp).2 ht)

theorem no_direct (pack : Packed n) {η : State145} {m' k' : Net} {p' : Nat} {b : Bool}
    {f' : Wiring} {α β v : Nat}
    (hs : Splice τ₀ η k m' k' a i A p' b f' u j l B g α β)
    (hp : PairedAt k A i v) (ey : β = l) : False := by
  have shape := hs.direct_shape hp ey
  obtain ⟨di,dj⟩ := h.twice pack shape.pair
  apply h.no_linear pack shape di dj
  intro C hc eq cc ci cj
  apply h.no_duplicate pack ⟨hc,cc,hs.prim.input,hs.old_left,hs.qi,ci,cj⟩ shape.pair
  intro e
  have := hs.xi
  rw [← eq,e,hs.fix] at this
  contradiction

theorem impossible (pack : Packed n) : False := by
  apply h.paired_gate pack
  intro A ha ac i hi ai j hj aj
  apply Classical.byContradiction
  intro ne
  have hp : PairedAt k A i j := ⟨ha,ac,hi,hj,ne,ai,aj⟩
  obtain ⟨_,_,_,hc⟩ := (h.obstruction pack false).block hi ha ac ai
  obtain ⟨_,_,_,rep⟩ := hc.repeat (h.twice pack hp).1
  obtain ⟨_,j',l,_,_,α,β,sp⟩ := rep.some_splice
  by_cases ey : β = l
  · exact h.no_direct pack sp hp ey
  by_cases ex : α = j'
  · exact h.no_direct pack sp.swap hp ex
  rcases sp.both ex ey with ⟨hs,he⟩ | ⟨hs,he⟩
  · obtain ⟨_,hh⟩ := sp.split hs he
    obtain ⟨_,one,two,ng⟩ := hh.duplicate
    exact h.no_duplicate pack one two ng
  obtain ⟨_,hh⟩ := sp.swap.split hs he
  obtain ⟨_,one,two,ng⟩ := hh.duplicate
  exact h.no_duplicate pack one two ng

end TwinPivot

theorem MainCase.five_bound (h : MainCase σ n a) (pack : Packed n)
    (hs : SupportRows n q I J) (hr : r ∈ I) : saving n q r ≤ 5 := by
  apply Nat.le_of_not_gt
  intro high
  obtain ⟨_,_,hh⟩ := h.six_pivot hs hr high
  obtain ⟨_,_,_,ht⟩ := hh.twin
  exact ht.impossible pack

#print axioms MainCase.five_bound
end KnuthNet
