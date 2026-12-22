import KnuthConjecture.Network.SixOrdinary
import KnuthConjecture.Network.DisplayFour

set_option autoImplicit false

/-! # Only XORs read the primaries of a cheaper circuit on a negative quartet -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

variable {σ : State145} {n : Net} {a : Nat → Nat} {q : Nat} {A V : List Nat}
    {v : Values} {b c : Bool}
variable {i j : Nat} {g : Box}

open TableSearch

open Block

variable (h : Ordinary σ n a)
include h

theorem Ordinary.external (m : Model σ.Dom (target σ) n.v n.X (Block.neg c) quint)
    (out : Outside (n := n) a m) (hi : i ∈ n.X)
    (control : m.label i = Q ∨ m.label i = Block.V)
    (one : (refs n.G n.o).count i = 1) (direct : AndInput n i) :
    8 ≤ n.G.length := by
  obtain ⟨g,hg,hand,ri⟩ := direct
  obtain ⟨j,rj,ne⟩ : ∃ j, g.reads j ∧ j ≠ i := by
    rcases ri with rfl|rfl
    · exact ⟨g.b,.inr rfl,(h.run.different g hg).symm⟩
    exact ⟨g.a,.inl rfl,h.run.different g hg⟩
  obtain ⟨z,hz⟩ := out i hi control
  obtain ⟨mem,lonely⟩ := h.opt.solo_partner h.inst h.basic h.reads (by rw [h.phi];decide)
    (by rw [h.dim,h.card];decide) hz hi (by rw [← h.count hi,one]) hg ri rj ne hand
  obtain ⟨r,e⟩ := (symm true c).one_control m control
  have bound (b) : Restriction.Lower (Block.neg c ∘ fixed b) (pull (fixed b) (Block.V :: data)) 5 := control_base c b
  exact Lower.partner bound r h.run.toActive hi (by rw [e])
    (by rw [e];intros;rfl) hg hand ri rj ne.symm one mem lonely

theorem Ordinary.negative_five (m : Model σ.Dom (target σ) n.v n.X (Block.neg c) quint)
    (out : Outside (n := n) a m) (orient : Oriented σ b c) :
    4 + fee c ≤ n.G.length := by
  apply Nat.le_of_not_gt
  intro small
  apply Nat.not_le_of_lt small
  apply h.price_without_and _ orient
  intro i hi ad
  have ctr (ctrl : m.label i = Q ∨ m.label i = Block.V) : False := by
    have once := control_once m h.run.toActive hi ctrl small
    have cost := h.external m out hi ctrl once ad
    cases c <;> simp [fee] at small <;> omega
  have mem : m.label i ∈ Q :: Block.V :: data := m.perm.mem_iff.mpr (List.mem_map_of_mem hi)
  rcases List.mem_cons.mp mem with e|mem
  · exact ctr (.inl e)
  rcases List.mem_cons.mp mem with e|mem
  · exact ctr (.inr e)
  obtain ⟨g,hg,hand,hr⟩ := ad
  have act := h.run.toActive
  cases eq : n.G with
  | nil => rw [eq] at hg;contradiction
  | cons t G =>
    rw [eq] at act small hg
    exact Bool.false_ne_true ((data_xor m act hi mem small hg hr).symm.trans hand)

#print axioms Ordinary.negative_five

end KnuthNet.Six
