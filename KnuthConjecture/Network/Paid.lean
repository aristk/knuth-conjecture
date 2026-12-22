import KnuthConjecture.Network.TurnRow

set_option autoImplicit false

/-! # One extra affine input

The price of an ordinary network already includes one unit for each
input. Charging three for the extra input adds two units to this price.
In restrictions the form may become constant or coincide with a real
coordinate. We keep the same allowance even if it is unused.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {l t : Sig} {i j q : Nat} {a : Nat → Nat}

def Allowed (σ : State145) (l t : Sig) : Prop := Atom σ t ∨ Same σ.Dom t l

structure Grant (σ : State145) (n : Net) (l : Sig) : Prop where
  inst : Inst11 σ
  run : Runs σ.Dom (target σ) n
  linear : BoolLinearForm l
  inputs : ∀ i ∈ n.X, Allowed σ l (n.port i)

def Paid (σ : State145) : Prop :=
  ∀ n l, Grant σ n l → phi11 σ ≤ (n.price : Int) + 8

theorem Same.atom {u : Sig} (h : Same σ.Dom t u) (ha : Atom σ u) : Atom σ t := by
  rcases atom_iff.mp ha with hf | ⟨i,hi,he⟩
  · exact atom_iff.mpr (.inl (h.fixed hf))
  exact atom_iff.mpr (.inr ⟨i,hi,h.trans he⟩)

theorem Allowed.affine (h : Allowed σ l t) (hl : BoolLinearForm l) : Affine σ.Dom t :=
  h.elim affine_atom (fun e => ⟨l,hl,e⟩)

theorem Allowed.sub (h : Allowed σ l t) (hs : Sub σ τ) : Allowed τ l t :=
  h.imp (hs.atoms _) fun e => e.restrict hs.dom

theorem Opt.grant (h : Opt σ.Dom (target σ) (Allowed σ l) n)
    (hi : Inst11 σ) (hl : BoolLinearForm l) : Grant σ n l := by
  refine ⟨hi,h.run,hl,fun i he => ?_⟩
  obtain ⟨t,ht,hs⟩ := h.src.input _ he
  exact ht.imp (Same.atom hs) (Same.trans hs)

namespace Grant

variable (h : Grant σ n l)
include h

theorem sub (hs : Sub σ τ) : Grant τ n l :=
  ⟨hs.inst,(h.run.restrict hs.dom).target (sub_target h.inst hs),h.linear,
    fun _ e => (h.inputs _ e).sub hs⟩

theorem sources : Sources σ.Dom (Allowed σ l) n :=
  ⟨fun _ e => ⟨_,h.inputs _ e,Same.refl _ _⟩⟩

theorem keep (hr : Runs σ.Dom (target σ) m) (hx : m.X ⊆ n.X)
    (hv : ∀ i ∈ m.X, m.port i = n.port i) : Grant σ m l :=
  ⟨h.inst,hr,h.linear,fun i e => by rw [hv i e]; exact h.inputs _ (hx e)⟩

theorem affine (i) (hi : i ∈ n.U) : Affine σ.Dom (n.port i) :=
  h.run.lin.affine h.run.holds (fun _ e => (h.inputs _ e).affine h.linear) i hi

omit h in
theorem clean {σ : State145} (h : Grant σ n l) (ha : σ.Accepting) (hp : 10 ≤ phi11 σ) :
    ∃ τ : State145, Sub σ τ ∧ Inst37 τ ∧ phi11 σ ≤ phi11 τ ∧ Grant τ n l := by
  obtain ⟨τ,hs,hi,hp⟩ : ∃ τ : State145, Sub σ τ ∧ Inst37 τ ∧ phi11 σ ≤ phi11 τ := by
    by_cases hc : ∀ i ∈ σ.S, i ∈ σ.Re
    · have h0 : aux145 σ = 0 := Nat.sub_eq_zero_of_le
        (nodup_length_le145 _ _ h.inst.pre.Snodup hc)
      exact ⟨σ,sub_refl h.inst,inst37_of_inst11 h.inst ha h0,Int.le_refl _⟩
    obtain ⟨i,hi,hr,_⟩ := preferred_aux hc
    obtain ⟨ρ,hk,ha',hq,hd,_⟩ := zero_section h.inst ha hp hi hr
    obtain ⟨τ,ht,ht',hu,_⟩ := (h.sub hk).clean ha' (by omega)
    exact ⟨τ,sub_trans hk ht,ht',by omega⟩
  exact ⟨τ,hs,hi,hp,h.sub hs⟩
termination_by σ.Fp.length
decreasing_by omega

end Grant

theorem Below.paid_bound (h : Below Paid σ) (ht : Grant τ m l) (ha : τ.Accepting)
    (hp : 10 ≤ phi11 τ) (hd : τ.Fp.length < σ.Fp.length) :
    phi11 τ ≤ (m.price : Int) + 8 := by
  obtain ⟨ρ,hs,hi,hp',hm⟩ := ht.clean ha hp
  have := h ρ hi (Nat.lt_of_le_of_lt (sub_rank hs) hd) m l hm
  omega

structure Extra (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (l : Sig) : Prop where
  inst : Inst37 σ
  lower : Lower σ
  below : Below Lower σ
  earlier : Below Paid σ
  bad : (n.price : Int) + 9 ≤ phi11 σ
  opt : Opt σ.Dom (target σ) (Allowed σ l) n
  basic : Basic n
  linear : BoolLinearForm l
  input : q ∈ n.X
  value : Same σ.Dom (n.port q) l
  outside : ¬Atom σ l
  reads : ∀ i ∈ n.X.erase q, a i ∈ σ.Re ∧ Same σ.Dom (n.port i) (coord (a i))

theorem extra_of_bad (hi : Inst37 σ) (hl : Lower σ) (ih : Below Lower σ)
    (ib : Below Paid σ) (hn : ¬Paid σ) :
    ∃ n a q l, Extra σ n a q l ∧ Best σ.Dom (target σ) (Allowed σ l) n := by
  obtain ⟨m,hm⟩ := Classical.not_forall.mp hn
  obtain ⟨l,hm⟩ := Classical.not_forall.mp hm
  obtain ⟨g,bad⟩ := Classical.not_imp.mp hm
  obtain ⟨n,h⟩ := best_exists g.run g.sources
  have fee := h.low m g.run g.sources
  have hv : (n.price : Int) + 9 ≤ phi11 σ := by omega
  have no := nonconstant hi (by omega)
  have gr := h.toOpt.grant g.inst g.linear
  obtain ⟨q,hq,hnq⟩ : ∃ q ∈ n.X, ¬Atom σ (n.port q) := by
    apply Classical.byContradiction
    intro he
    have fit : Fit σ n := ⟨g.inst,h.run,fun i e =>
      Classical.byContradiction fun ht => he ⟨i,e,ht⟩⟩
    rcases hl n fit with hh | ⟨_,hh⟩ <;> omega
  have hq' := (gr.inputs q hq).resolve_left hnq
  have read (i) (e : i ∈ n.X.erase q) : ∃ j ∈ σ.Re, Same σ.Dom (n.port i) (coord j) := by
    obtain ⟨ne,e⟩ := h.run.lin.inputs.mem_erase_iff.mp e
    have at' := (gr.inputs i e).resolve_right (fun hs =>
      ne (h.toOpt.distinct no i e q hq (hs.trans hq'.symm)))
    obtain ⟨j,hj,hj'⟩ := (atom_iff.mp at').resolve_left (h.toOpt.nonconstant no i e)
    exact ⟨j,real_of_mem hi hj,hj'⟩
  classical
  let a i := if e : i ∈ n.X.erase q then Classical.choose (read i e) else 0
  refine ⟨n,a,q,l,⟨hi,hl,ih,ib,hv,h.toOpt,h.basic no,g.linear,hq,hq',
    fun ht => hnq (hq'.atom ht),?_⟩,h⟩
  intro i e
  simp only [a,dite_eq_left e]
  exact Classical.choose_spec (read i e)

#print axioms Below.paid_bound
#print axioms extra_of_bad

end KnuthNet
