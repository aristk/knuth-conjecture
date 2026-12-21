import KnuthConjecture.Network.ThirdPartner

set_option autoImplicit false

/-! # The three-input switch is dispensable -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

variable {c : Nat} {s : Row} {T : Box}

/-- When the comparison is open the gate copies the private input. -/
theorem OpenSum.transmits (h : OpenSum σ n a q i j r p b) (hg : g ∈ n.G) (ha : g.conj = true)
    (hq : g.reads q) (hc : g.reads c) (ne : c ≠ q) :
    Same (fun v => σ.Dom v ∧ xor11 (a i) (a j) v = b) (n.port g.dst) (n.port c) := by
  let D v := σ.Dom v ∧ xor11 (a i) (a j) v = b
  have op : Op σ.Dom true (n.port q) (n.port c) (n.port g.dst) := by
    have := h.fit.run.sound _ hg
    rw [Box.ok,ha] at this
    rcases Box.inputs hq hc ne.symm with ⟨eq,eq'⟩ | ⟨eq,eq'⟩ <;> rw [eq,eq'] at this
    · exact this
    exact this.swap
  have fixed : Fixed D (n.port q) :=
    (h.output.restrict fun _ e => e.1).fixed ⟨b,fun _ e => e.2⟩
  apply ((op.restrict fun _ e => e.1).fixed_left fixed).resolve_left
  rintro ⟨u,hu⟩
  obtain ⟨t,ht⟩ := (h.blocks g hg ha hq)
  have nc := nonconstant h.inst (by have := h.big;omega)
  by_cases e : t = u
  · apply h.opt.essential nc hg
    refine .inl ⟨u,fun x hx => ?_⟩
    by_cases eq : xor11 (a i) (a j) x = b
    · exact hu _ ⟨hx,eq⟩
    exact (ht _ ⟨hx,Bool.eq_not_of_ne eq⟩).trans e
  apply h.opt.no_copy nc hg (List.mem_append_right _ h.turn.aux)
  apply Same.trans _ h.output.symm
  refine Same.of_phase (b := xor u b) (fun x hx => ?_)
  by_cases eq : xor11 (a i) (a j) x = b
  · simp [eq,hu _ ⟨hx,eq⟩]
  simp [Bool.eq_not_of_ne eq,ht _ ⟨hx,Bool.eq_not_of_ne eq⟩,Bool.eq_not_of_ne e]


namespace SumPartner
variable (h : SumPartner σ n a q i j r p b g c)
include h
theorem select :
    ∃ (e : Bits → Bits) (d : Bool), ∀ v, σ.Dom v → σ.Dom (e v) ∧ target σ v = target σ (e v) ∧
      (∀ t ∈ n.X, t ≠ i → t ≠ j → n.v v t = n.v (e v) t) ∧ n.v v q = n.v (e v) q ∧
      xor (n.v (e v) i) (n.v (e v) g.dst) = xor (n.v v i) (xor d (n.v v c)) := by
  obtain ⟨d,hd⟩ := (h.transmits h.gate h.conj h.arg h.partner h.cq).phase
  have ex (v : Bits) : ∃ w, σ.Dom v → σ.Dom w ∧ target σ v = target σ w ∧
      (∀ t ∈ n.X, t ≠ i → t ≠ j → n.v v t = n.v w t) ∧ n.v v q = n.v w q ∧
      xor (n.v w i) (n.v w g.dst) = xor (n.v v i) (xor d (n.v v c)) := by
    by_cases hv : σ.Dom v
    · by_cases eq : n.v v g.dst = xor d (n.v v c)
      · exact ⟨_,fun _ => ⟨hv,rfl,fun _ _ _ _ => rfl,rfl,by rw [eq]⟩⟩
      have hv' : Opp σ (a i) (a j) b v :=
        ⟨hv,Bool.eq_not_of_ne fun e => eq (hd _ ⟨hv,e⟩)⟩
      obtain ⟨w,hw,ans,ne,qw,rest⟩ := h.change _ hv'
      have gg : n.v w g.dst = n.v v g.dst := h.fixed.eq hw hv'
      refine ⟨w,fun _ => ⟨hw.1,ans,rest,qw,?_⟩⟩
      rw [gg,Bool.eq_not_of_ne eq,Bool.eq_not_of_ne ne.symm]
      simp
    exact ⟨v,fun e => (hv e).elim⟩
  exact ⟨fun v => Classical.choose (ex v),d,fun v => Classical.choose_spec (ex v)⟩

end SumPartner
end KnuthNet
