import KnuthConjecture.Network.ControlPass

set_option autoImplicit false

/-! # Six signs with a relation on four of them -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat} {q : Nat} {A V : List Nat}
    {v : Values} {b c : Bool}
variable {i j : Nat} {g : Box}

open TableSearch

theorem Run.measured {α : Type} {L : List (α → Bool)} {f : α → Bool} {d : Nat}
    (r : Run σ n a n.v n.G n.o) (m : Model σ.Dom (target σ) n.v n.X f L)
    (low : d ≤ n.G.length) : L.length + d ≤ n.price := by
  have l := m.perm.length_eq
  rw [List.length_map] at l
  rw [l,Net.price,← r.len]
  omega

theorem Frame.four (h : Frame σ n a q A V) (w : Ordinary σ n a)
    (orient : Oriented σ b c) (size : A.length = 3) :
    13 ≤ n.price ∨ 12 ≤ n.price ∧ Balanced σ := by
  obtain ⟨p,m⟩ := h.quartet w.run.read orient size
  have cost : (if c then 13 else 12) ≤ n.price := by
    rcases m with ⟨m,out⟩|full
    · cases p
      · cases c
        · exact w.run.cost m (Block.seven_or_more false)
        exact w.run.cost m Block.positive_free
      cases c <;> exact w.run.measured m (w.negative_five m out orient)
    obtain ⟨m⟩ := full
    cases p
    · cases c <;> exact w.run.cost m (Block.positive_full _)
    cases c <;> exact w.run.measured m (Block.negative_full m w.run.toActive)
  cases c
  · exact .inr ⟨cost,h.even (by rw [size]) orient⟩
  exact .inl cost

theorem Ordinary.bounds (w : Ordinary σ n a) :
    13 ≤ n.price ∨ 12 ≤ n.price ∧ (¬TriangleFree σ ∨ Balanced σ) := by
  have vary := nonconstant w.inst (by rw [w.phi];decide)
  have size := (w.opt.fit (inst11_of_inst37 w.inst)).two_inputs w.inst (by rw [w.phi];decide)
  have span := w.reads.span w.opt.run w.inst (by omega) (.inl w.index)
  obtain ⟨q,A,V,h⟩ := frame w.inst w.dim w.card w.reads span (w.reads.nd w.opt vary)
  obtain ⟨b,c,orient⟩ := orientation σ
  have lo := h.rel.three_le w.inst (by simp)
  have up := h.card
  rw [List.length_cons] at lo
  by_cases t : A.length = 2
  · refine .inr ⟨h.triangle t w.opt w.basic w.reads,.inl ?_⟩
    intro ht
    have := h.rel.four_le w.inst ht (by simp)
    rw [List.length_cons] at this
    omega
  suffices 13 ≤ n.price ∨ 12 ≤ n.price ∧ Balanced σ from
    this.imp_right (fun k => ⟨k.1,.inr k.2⟩)
  by_cases k : A.length = 3
  · exact h.four w orient k
  by_cases l : A.length = 4
  · exact .inl (h.five w.run orient l)
  exact h.six w.run orient (by omega)

#print axioms Ordinary.bounds

end KnuthNet.Six
