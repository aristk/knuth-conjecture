import KnuthConjecture.Network.TrioReachOther

set_option autoImplicit false

/-! # Contradiction from the fictitious common bit -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem no_linear (no : ¬AndInput m u) : False := by
  obtain ⟨μ,z,hi,strict,fee,real,dom,answer⟩ := h.end_cut
  let D := OppositeSide τ (a i) (a j) (a u)
  have ho : ¬Fixed D (target τ) := by
    rintro ⟨b,hb⟩
    exact nonconstant hi (by have := h.high';omega) ⟨b,fun _ hx => (answer _ hx).trans (hb _ (dom _ hx))⟩
  obtain ⟨_,hs⟩ := h.solo
  obtain ⟨M,run,inputs,val,cost⟩ := h.optimal.free_three h.clean h.high' h.labels h.common
    h.ports'.1 h.ports'.2 hs (h.twin no ho) ho h.other_free
  let e (x) := xorDir x z
  have hr := run.sample e dom answer
  have read : Reads μ {M with v := M.v ∘ e} a := by
    intro w hw
    change w ∈ M.X at hw
    have old := inputs ▸ hw
    have wn := h.named (List.mem_of_mem_erase old)
    refine ⟨real _ old,?_⟩
    have same := (h.reads _ wn).2.sample (D := μ.Dom) (e := e) (fun x hx =>
      h.face.sub.dom _ (dom x hx).1)
    have shift : Same μ.Dom (coord (a w) ∘ e) (coord (a w)) :=
      Same.of_phase (b := z (a w)) (fun _ _ => Bool.xor_comm _ _)
    apply Same.trans _ (same.trans shift)
    apply Same.of_eq
    intro x hx
    change M.v (e x) w = n.v (e x) w
    rw [val _ hw _ (dom x hx),h.value_all]
  have low := strict _ (read.fit (inst11_of_inst37 hi) hr)
  change phi11 μ ≤ (M.price : Int) + 5 at low
  have := h.price'
  have := List.length_pos_of_mem h.common
  rw [Net.price,inputs,List.length_erase_of_mem h.common] at low
  unfold Net.price at *
  omega

end TrioProjection

theorem TrioPlane.impossible (h : TrioPlane σ τ n a q i j u r t b)
    (res : TrioResidue σ τ n a q r t b m) : False := by
  obtain ⟨_,_,_,_,_,_,_,pr,no⟩ := h.linear res
  exact pr.no_linear no

end KnuthNet
