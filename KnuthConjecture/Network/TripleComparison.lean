import KnuthConjecture.Network.TriplePriceBound

set_option autoImplicit false

/-! # Both restrictions cost exactly four and each loses one sign -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {A B D E U V L M : List Nat} {C K : Rows} {w : Values}
    {α β γ : Int} {d e u : Nat} {s : Row}

structure TripleComparison (σ τ ρ : State145) (n : Net) (a : Nat → Nat) (q i j u : Nat)
    (r : Row) : Prop extends TripleRow σ n a q i j u r where
  first : Toll σ τ 4
  match' : Same τ.Dom (n.port i) (n.port j)
  second : Toll τ ρ 4
  fixed : Fixed ρ.Dom (n.port u)

theorem TripleRow.restrict (h : TripleRow σ n a q i j u r) :
    ∃ τ ρ, TripleComparison σ τ ρ n a q i j u r := by
  obtain ⟨_,_,ht,he,hk,hf⟩ := h.rate
  exact ⟨_,_,h,ht,he,hk,hf⟩

namespace TripleComparison
variable (h : TripleComparison σ τ ρ n a q i j u r)
include h

theorem flip : TripleComparison σ τ ρ n a q j i u r :=
  ⟨h.swap,h.first,h.match'.symm,h.second,h.fixed⟩

theorem same : Same τ.Dom (coord (a i)) (coord (a j)) :=
  ((h.reads _ h.left).2.symm.restrict h.first.sub.dom).trans
    (h.match'.trans ((h.reads _ h.right).2.restrict h.first.sub.dom))

theorem fee : Toll σ ρ 8 := h.first.trans h.second

theorem point : Fixed ρ.Dom (coord (a u)) :=
  ((h.reads _ h.third).2.symm.restrict h.fee.sub.dom).fixed h.fixed

theorem drop : τ.Fp.length < σ.Fp.length := h.first.sub.dim.resolve_left (by
  intro e
  have eq := h.same
  rw [e] at eq
  exact h.ne (eq.name h.fit.inst (h.reads _ h.left).1 (h.reads _ h.right).1))

theorem lower : ρ.Fp.length < σ.Fp.length := h.fee.sub.dim.resolve_left (by
  intro e
  have := h.point
  rw [e] at this
  exact varying_coord h.fit.inst (h.reads _ h.third).1 this)

theorem prices : bill σ τ = 4 ∧ bill τ ρ = 4 := by
  obtain ⟨S,P,step,fee⟩ := h.compare h.first h.match' h.second h.fixed
  have hh := h.family step h.lower
  have hf := h.first.price
  have hs := h.second.price
  by_cases tight : bill σ ρ = 8
  · unfold bill at *
    omega
  have := h.big
  have eq := hh.binding (by unfold bill at *; omega)
  unfold margin at eq
  unfold bill at *
  omega

theorem family' : Family σ ρ (fun _ => false) 0 := by
  obtain ⟨S,P,step,fee⟩ := h.compare h.first h.match' h.second h.fixed
  have hh := h.family step h.lower
  obtain ⟨he,hf⟩ := h.prices
  rwa [show margin σ ρ n _ _ S P = 0 from by unfold margin bill; unfold bill at he hf; omega] at hh

theorem middle : Inst37 τ := by
  have clean := ((h.second.trail.weaken (fun _ : True => h.prices.2)).clean h.first.sub.inst
    h.family'.clean.noAux).1
  have := h.first.price
  apply inst37_of_inst11 h.first.sub.inst (h.first.sub.inst.accepts (by
    have := h.big;unfold bill at *;omega))
  exact clean

theorem missing : a i ∉ τ.S ∨ a j ∉ τ.S := by
  apply Classical.or_iff_not_imp_left.mpr
  intro le hj
  exact h.ne (h.same.name h.first.sub.inst (Classical.byContradiction le) hj)

theorem outside (hp : p ∈ σ.S) (pi : p ≠ a i) (pj : p ≠ a j) : p ∈ τ.S := by
  rcases h.missing with hi | hj
  · exact h.first.one_lost h.fit.inst h.prices.1 (by decide) h.middle.noAux
      (h.reads _ h.left).1 hi hp pi
  exact h.first.one_lost h.fit.inst h.prices.1 (by decide) h.middle.noAux
    (h.reads _ h.right).1 hj hp pj

theorem kept : a u ∈ τ.S :=
  h.outside (h.reads _ h.third).1 h.rotate.ne.symm h.swap.rotate.ne.symm

theorem remains (hp : p ∈ τ.S) (ne : p ≠ a u) : p ∈ ρ.S :=
  h.second.one_lost h.first.sub.inst h.prices.2 (by decide) h.family'.clean.noAux
    h.kept (fun he => varying_coord h.second.sub.inst he h.point) hp ne

theorem rank : ρ.Fp.length + 2 = σ.Fp.length := by
  have := h.first.rank
  have := h.second.rank
  have := h.drop
  have he := h.second.sub.dim.resolve_left (by
    intro e
    have := h.point
    rw [e] at this
    exact varying_coord h.first.sub.inst h.kept this)
  obtain ⟨ha,hb⟩ := h.prices
  unfold KnuthNet.drop at *
  omega

end TripleComparison
end KnuthNet
