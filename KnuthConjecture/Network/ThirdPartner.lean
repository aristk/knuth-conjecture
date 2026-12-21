import KnuthConjecture.Network.FreeThird

set_option autoImplicit false

/-! # The private argument must meet the blocked result -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {c : Nat} {s : Row} {T : Box}

namespace SumPartner
variable (h : SumPartner σ n a q i j r p b g c)
include h

theorem meets (hi : n.d i = 2) (hj : n.d j = 1) :
    ∃ T ∈ n.G, T.reads i ∧ T.reads g.dst := by
  apply Classical.byContradiction
  intro no
  obtain ⟨m,ex,nr⟩ := h.expose hi hj
  let D := Opp σ (a i) (a j) b
  let z := m.freeze c c
  have nc := nonconstant h.inst (by have := h.big;omega)
  have diff := h.opt.different nc
  have ci := h.ci
  have cq := h.cq
  have qi := (h.opt.run.lin.sep h.left h.turn.aux).symm
  have ix : i ∈ m.X := by rw [ex.inputs];exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h.ne).mpr h.left)
  have cx : c ∈ m.X := by rw [ex.inputs];exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h.cj).mpr h.input)
  have qx : q ∈ m.X := by rw [ex.inputs];exact List.mem_cons_self
  have dc : m.d c = 1 := (ex.other c h.input ci h.cj).trans h.once
  have run : Runs D (target σ) z := (ex.run.restrict (fun _ e => e.1)).pin cx dc
    (ex.gates.symm ▸ h.gate) h.conj h.partner (by rw [Net.port,ex.values];exact h.fixed)
  have fixed : Fixed D (z.port q) := by
    unfold z
    rw [Net.freeze_eq _ cq.symm cq.symm,Net.port,ex.values]
    exact h.fixed_q
  have same (t) (ht : t ≠ c) : z.port t = n.port t := by
    unfold z
    rw [Net.freeze_eq _ ht ht,Net.port,ex.values]
    rfl
  have free : FreeAt D (target σ) z.v (z.X.erase i) i := by
    intro x hx
    obtain ⟨y,hy,eq,nei,agree,rest⟩ := h.change x hx
    refine ⟨y,hy,eq,?_,?_⟩
    · intro w hw
      obtain ⟨wi,wx⟩ := run.lin.inputs.mem_erase_iff.mp hw
      by_cases wc : w = c
      · simp [wc,z,Net.freeze]
      change z.port w x = z.port w y
      rw [same _ wc]
      change w ∈ m.X at wx
      rw [ex.inputs] at wx
      rcases List.mem_cons.mp wx with rfl | wx
      · exact agree
      obtain ⟨wj,wx⟩ := h.opt.run.lin.inputs.mem_erase_iff.mp wx
      exact rest _ wx wi wj
    · change z.port i x ≠ z.port i y
      rw [same _ ci.symm]
      exact nei
  have ap : Apart [g.dst,q,i] n.G := by
    intro t ht ta tb
    have nd := diff _ ht
    have ng := h.opt.no_shared h.gate ht h.arg (by simp [h.budget.2])
    have ni := h.no_meet ht
    have nn (a : t.reads i) (b : t.reads g.dst) := no ⟨_,ht,a,b⟩
    simp at ta tb
    rcases ta with e | e | e <;> rcases tb with d | d | d <;>
      first | exact nd (e.trans d.symm) | exact ng (.inl e.symm) (.inr d.symm)
            | exact ng (.inr d.symm) (.inl e.symm) | exact ni (.inl e.symm) (.inr d.symm)
            | exact ni (.inr d.symm) (.inl e.symm) | exact nn (.inl e.symm) (.inr d.symm)
            | exact nn (.inr d.symm) (.inl e.symm)
  have gate : z.G = n.G := ex.gates
  have one : z.d i = 1 := by change m.d i = 1;have := ex.partner;omega
  obtain ⟨k,kr,kx,kv,fee⟩ := run.free_third ⟨ex.basic.normal,ex.basic.used,ex.basic.live⟩ h.varies ix one qx qi fixed free cx dc ci cq
    ⟨false,fun _ _ => by simp [z,Net.port,Net.freeze,wire]⟩ (gate.symm ▸ h.gate) h.partner h.arg
    nr (gate.symm ▸ ap) (gate.symm ▸ diff)
  have facts (t) (ht : t ∈ k.X) : t ∈ n.X ∧ t ≠ i ∧ t ≠ j ∧ t ≠ c := by
    obtain ⟨tc,tx⟩ := ((run.lin.inputs.erase i).erase q).mem_erase_iff.mp (kx ht)
    obtain ⟨tq,tx⟩ := (run.lin.inputs.erase i).mem_erase_iff.mp tx
    obtain ⟨ti,tx⟩ := run.lin.inputs.mem_erase_iff.mp tx
    change t ∈ m.X at tx
    rw [ex.inputs] at tx
    obtain ⟨tj,tx⟩ := h.fit.run.lin.inputs.mem_erase_iff.mp ((List.mem_cons.mp tx).resolve_left tq)
    exact ⟨tx,ti,tj,tc⟩
  have := (h.due kr (fun t ht => ⟨(facts _ ht).1,(facts _ ht).2.1,(facts _ ht).2.2.1⟩)
    (fun t ht v e => (kv _ ht _ e).trans (congrFun (same _ (facts _ ht).2.2.2) v))).1
  change k.price + m.d q + 6 ≤ m.price at fee
  have := ex.price
  have := ex.degree
  have := h.branch
  omega

end SumPartner

#print axioms SumPartner.meets
end KnuthNet
