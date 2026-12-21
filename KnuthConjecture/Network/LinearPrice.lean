import KnuthConjecture.Network.PortSpan

set_option autoImplicit false

/-! # The residual rank and the price of an exact linear restriction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

/-- The extra saving over the drop in potential. -/
def margin (σ τ : State145) (n : Net) (T Z : List Nat) (S : Rows) (Q : List Nat) : Int :=
  n.linearCost - cost T Z S Q - bill σ τ

structure Residual (τ : State145) (F : Int) : Prop where
  inst : Inst11 τ
  gain : 0 ≤ F
  rank : 2 * (τ.Fp.length : Int) + 5 + F ≤ phi11 τ

namespace Residual
variable {F : Int} (h : Residual τ F)
include h

theorem large : 12 ≤ phi11 τ := by
  have := h.rank
  have := h.gain
  have := phi_le h.inst
  have := phi_even11 τ
  omega

theorem small (hp : phi11 τ ≤ 14) :
    Inst37 τ ∧ ((phi11 τ = 12 ∧ τ.Fp.length = 3 ∧ τ.Re.length = 3) ∨
      (phi11 τ = 14 ∧ τ.Fp.length = 4 ∧ τ.Re.length = 5)) ∧ F ≤ 1 := by
  have := h.rank
  have := h.gain
  have := phi_le h.inst
  have := phi_even11 τ
  have := h.large
  have hd := nodup_length_le145 _ _ h.inst.pre.chart.nodup h.inst.pre.pivotsSub
  have hu : aux145 τ = 0 := by unfold phi11 aux145 at *; omega
  refine ⟨inst37_of_inst11 h.inst (h.inst.accepts (by omega)) hu,?_⟩
  unfold phi11 at *
  omega

end Residual

namespace MainCase
variable (h : MainCase σ n a)
include h

theorem rank_after (hs : Sub σ τ) (hm : Move τ.Dom n.v n.X n.Y n.R n.P T Z S Q) :
    2 * (τ.Fp.length : Int) + 5 + margin σ τ n T Z S Q +
      excess (refs n.G n.o) (ids n.G) 1 ≤ phi11 τ := by
  have ht := h.fit.sub hs
  have hh := hm.full_rank_price hs.inst
    (fun _ hi => ht.atoms.affine ht.run.lin ht.run.holds _ (List.mem_append_left _ hi))
    (h.port_span.sub hs.dom)
  have := h.fit.run.ports_price h.basic
  have := h.price
  unfold margin bill
  omega

theorem residual (hs : Sub σ τ) (hm : Move τ.Dom n.v n.X n.Y n.R n.P T Z S Q)
    (hc : bill σ τ + cost T Z S Q ≤ n.linearCost) : Residual τ (margin σ τ n T Z S Q) :=
  ⟨hs.inst,by unfold margin; omega,by have := h.rank_after hs hm; omega⟩

theorem exact_move (hs : Sub σ τ) (hm : Move τ.Dom n.v n.X n.Y n.R n.P T Z S Q)
    (hd : τ.Fp.length < σ.Fp.length) (hp : 14 < phi11 τ)
    (hc : bill σ τ + cost T Z S Q ≤ n.linearCost) :
    bill σ τ + cost T Z S Q = n.linearCost ∧ Inst37 τ ∧
      ∃ m f, Rebuilt τ.Dom (target τ) n m f ∧ m.X = T ∧ bonus f n.G n.o = 0 ∧
        phi11 τ = (m.price : Int) + 6 ∧ Opt τ.Dom (target τ) (Input τ) m := by
  have ht := h.fit.sub hs
  have hv := varies_large hs.inst (by omega)
  obtain ⟨m,f,re,hx,he⟩ := ht.run.move h.basic hv hm
  have fit := ht.rebuilt re
  have due (k) (hk : Fit τ k) : phi11 τ ≤ (k.price : Int) + 6 :=
    (h.lowerIH.bound hk (hs.inst.accepts (by omega)) (by omega) hd).resolve_right (by omega)
  have sep : Separates τ.Dom m := by
    unfold Separates
    rw [re.val,hx]
    exact hm.determines (h.port_span.sub hs.dom)
  have := due _ fit
  have := h.price
  unfold bill at *
  exact ⟨by omega,h.lowerIH.clean_of_separates fit hp hd (by omega) sep,m,f,re,hx,
    by omega,by omega,fit.opt_of_low hv (fun k hk => by have := due k hk; omega)⟩

end MainCase
#print axioms MainCase.exact_move
end KnuthNet
