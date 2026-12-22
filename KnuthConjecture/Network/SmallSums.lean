import KnuthConjecture.Network.FiveBalance

set_option autoImplicit false

/-! # The bias of a cheap test on five dependent signs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

private theorem odd_five (L : List Nat) (hl : L.length = 5) (b : Bool) :
    parityOver L (fun _ => b) = b := by
  match L,hl with
  | [_,_,_,_,_], _ => cases b <;> rfl

theorem Fit.five_bias (h : Fit σ n) (hi : Inst37 σ) (hd : σ.Fp.length = 4)
    (hm : σ.Re.length = 5) (hr : Relates σ σ.Re) (hv : n.price ≤ 8) :
    bias σ % 3 = signZ (parityOver σ.Re (signBit σ σ.x0)) % 3 := by
  have nc := nonconstant hi (show 0 < phi11 σ by rw [phi11,hi.noAux,hd,hm]; decide)
  obtain ⟨m,ho,hb,le⟩ := h.best nc
  obtain ⟨a,ha⟩ := ho.src.reads
  obtain ⟨_,_,u,hp⟩ := four_reads hi hd hm ho.toOpt hb ha (by omega)
  obtain ⟨b,c,hc⟩ := orientation σ
  have he := hp.length_eq
  rw [List.length_cons] at he
  obtain ⟨_,ep,rfl⟩ := five_relation hi hd hm ho.toOpt hb ha hp (hr.perm hp)
    (by omega) hc (by omega)
  rw [← par_perm hp] at ep
  unfold oriented at ep
  rw [parityOver_xor σ.Re (fun _ => b),odd_five _ hm] at ep
  rw [← bxor_false145 ep]
  cases b <;> simp [Oriented,signZ] at hc ⊢ <;> omega

end KnuthNet
