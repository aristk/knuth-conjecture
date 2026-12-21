import KnuthConjecture.Network.LiftConflict

set_option autoImplicit false

/-! # Recovering the routing of an exact linear restriction -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

theorem Below.forced_price (h : Below Lower σ) (hi : Inst37 τ)
    (hd : τ.Fp.length < σ.Fp.length) (hno : phi11 τ = 14 → ¬Relates τ τ.Re)
    (hm : Fit τ m) : phi11 τ ≤ (m.price : Int) + 6 := by
  rcases h _ hi hd m hm with he | ⟨ex,_⟩
  · exact he
  exact (hno (ex.phi hi) ⟨hi.normal.Renodup,fun _ e => e,ex.relation⟩).elim

namespace MainCase
variable (h : MainCase σ n a)
include h

theorem on_shadow (hs : Sub σ τ) (hi : Inst37 τ) (hp : 10 < phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (hno : phi11 τ = 14 → ¬Relates τ τ.Re)
    (hr : Runs τ.Dom (target τ) m) (hv : m.v = n.v) (hx : m.X ⊆ n.X)
    (he : (m.price : Int) + 6 ≤ phi11 τ) :
    phi11 τ = (m.price : Int) + 6 ∧ Opt τ.Dom (target τ) (Input τ) m := by
  have fit : Fit τ m := ⟨hs.inst,hr,by
    rw [hv]
    exact (h.fit.sub hs).atoms.subset hx⟩
  have eq := h.lowerIH.forced_price hi hd hno fit
  refine ⟨by omega,fit.opt_of_low (nonconstant hi (by omega)) ?_⟩
  intro t ht
  have := h.lowerIH.forced_price hi hd hno ht
  omega

theorem shadow_labels (hs : Sub σ τ) (hv : m.v = n.v) (hx : m.X ⊆ n.X)
    (ho : Opt τ.Dom (target τ) (Input τ) m) :
    ∃ d, Reads τ m d ∧ ∀ i ∈ m.X, Same τ.Dom (coord (a i)) (coord (d i)) := by
  obtain ⟨d,hd⟩ := ho.src.reads
  refine ⟨_,hd,fun i hi => ((h.reads _ (hx hi)).2.restrict hs.dom).symm.trans ?_⟩
  rw [Net.port,← hv]
  exact (hd _ hi).2

theorem shadow (hs : Sub σ τ) (hi : Inst37 τ) (hp : 10 < phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) (hno : phi11 τ = 14 → ¬Relates τ τ.Re)
    (hm : Move τ.Dom n.v n.X n.Y n.R n.P T Z S Q)
    (he : bill σ τ + cost T Z S Q ≤ n.linearCost) :
    ∃ m d f, Shadow σ τ n a m d f ∧ m.X = T ∧ phi11 τ = (m.price : Int) + 6 ∧
      bonus f n.G n.o = 0 ∧ (∀ i ∈ n.P, f i = none → Fixed τ.Dom (n.port i)) ∧
      ∀ z, Shift τ z → ClearAt σ τ n f z := by
  have nc := nonconstant hi (by omega)
  obtain ⟨W,J,L,hj,hn,hc,cost'⟩ := hm.finalize
  obtain ⟨f,o,hf,run,price⟩ := (h.fit.sub hs).run.rebuild_move h.basic nc hj hn
  have := h.price
  unfold bill at he
  obtain ⟨eq,opt⟩ := h.on_shadow hs hi hp hd hno run rfl hm.inputs (by omega)
  obtain ⟨d,hr,hl⟩ := h.shadow_labels (m := n.rebuilt T W J f o) hs rfl hm.inputs opt
  have zero : bonus f n.G n.o = 0 := by omega
  have arr : Arrives f n.P (T ++ W) := fun i hi j hj' =>
    hj.lin.ports j (hf.input ▸ List.mem_filterMap.mpr ⟨_,hi,hj'⟩)
  refine ⟨_,_,_,⟨h,hs.dom,hi,hp,opt,hr,rfl,hm.inputs,hl,rfl,hf.output,hf.action,arr,?_,?_⟩,
    rfl,eq,zero,fun _ e => (hf.marked hc e).mp,?_⟩
  · intro l hh j ee
    have := hf.faithful l hh
    rw [ee] at this
    exact this
  · intro g hg ef
    have := bonus.branch (mem_ids.mpr ⟨_,hg,rfl⟩) ef n.o
    omega
  intro z hz
  refine ⟨hz,?_,?_⟩
  · intro l hh ef
    have fix := (hf.marked hc hh).mp ef
    exact (h.fit.atoms.affine h.fit.run.lin h.fit.run.holds _ (h.fit.run.lin.ports l hh)).steady
      (hz.lift hs.dom) (hs.dom _ (base τ)) (fix.eq (base τ) (dom_translate (base τ) hz))
  intro g hg eb
  have := bonus.block hg eb n.o
  omega

end MainCase
#print axioms MainCase.shadow
end KnuthNet
