import KnuthConjecture.Network.SwapInput

set_option autoImplicit false

/-! # The two auxiliary inputs have the same relative phase as the two primaries -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

namespace LiftCore
variable (h : LiftCore σ τ n a m d f u i j x y g e c ρ W H L)
include h

theorem align (hz : σ.Dom z) :
    ∃ w, ρ.Dom w ∧ ∀ t : Sig, (∀ v, σ.Dom v → t v = t (xorDir v x)) →
      (∀ v, σ.Dom v → t v = t (xorDir v y)) → t z = t w := by
  let l := xor (signBit σ z (a j)) (signBit σ z u)
  let r := xor (signBit σ z (a i)) (signBit σ z u)
  let w := xorDir (xorDir z (toggleBit x l)) (toggleBit y r)
  have he : σ.Dom (xorDir z (toggleBit x l)) := dom_translate hz (toggle_shift h.first.shift _)
  have hh : σ.Dom w := dom_translate he (toggle_shift h.second.shift _)
  refine ⟨w,(h.equal.dom _).mpr ⟨hh,?_⟩,?_⟩
  · have eq : signBit σ (xorDir (xorDir z (toggleBit x l)) (toggleBit y r)) =
        xorDir (xorDir (signBit σ z) (toggleBit x l)) (toggleBit y r) := by
      funext a
      simp [signBit,xorDir]
    unfold w
    rw [eq]
    simp only [xorDir,toggleBit,h.first.first,h.first.second,h.second.first,h.second.second,
      h.rest h.swap.input h.ne.symm,h.swap.rest h.input h.ne,l,r]
    cases signBit σ z (a i) <;> cases signBit σ z (a j) <;> cases signBit σ z u <;> decide
  intro t hx hy
  have move {v b} {z : Bits} (hz : σ.Dom z) (ha : ∀ w, σ.Dom w → t w = t (xorDir w v)) :
      t z = t (xorDir z (toggleBit v b)) := by
    cases b
    · rw [show xorDir z (toggleBit v false) = z by funext l; simp [toggleBit,xorDir]]
    rw [show toggleBit v true = v by funext l; simp [toggleBit]]
    exact ha _ hz
  exact (move hz hx).trans (move he hy)

theorem control (pack : Packed n) (hz : σ.Dom z) :
    xor (n.v z e) (n.v z i) = xor (n.v (xorDir z x) e) (n.v (xorDir z x) i) ∧
    xor (n.v z e) (n.v z i) = xor (n.v (xorDir z y) e) (n.v (xorDir z y) i) := by
  constructor
  · rw [Bool.eq_not_of_ne (h.change_aux pack hz),Bool.eq_not_of_ne (h.changed hz)]
    simp
  rw [h.swap.fixed_right _ hz,h.swap.stays hz h.input h.ne]

theorem matched (pack : Packed n) :
    Same σ.Dom (fun z => xor (n.v z e) (n.v z c)) (fun z => xor (n.v z i) (n.v z j)) := by
  obtain ⟨l,hl⟩ := h.reads.phase_sign h.input
  obtain ⟨r,hr⟩ := h.reads.phase_sign h.swap.input
  obtain ⟨s,hs⟩ := h.toLiftPair.swap.fixed h.equal.flip
  obtain ⟨t,ht⟩ := h.fixed h.equal
  refine ⟨xor (xor s t) (xor l r),fun z hz => ?_⟩
  obtain ⟨w,hw,move⟩ := h.align hz
  have ei := move (fun z => xor (n.v z e) (n.v z i)) (fun _ hv => (h.control pack hv).1)
    (fun _ hv => (h.control pack hv).2)
  have cj := move (fun z => xor (n.v z c) (n.v z j)) (fun _ hv => (h.swap.control pack hv).2)
    (fun _ hv => (h.swap.control pack hv).1)
  obtain ⟨hv,ew,ew'⟩ := (h.equal.dom _).mp hw
  dsimp only
  rw [xor_exchange (n.v z e),ei,cj,xor_exchange (n.v w e),show n.v w e = s from hs _ hw,
    show n.v w c = t from ht _ hw,hl _ hv,hr _ hv,ew,ew',xor_exchange l, Bool.xor_self,
    Bool.xor_false]

end LiftCore
end KnuthNet
