import KnuthConjecture.Network.PrimarySaving
import KnuthConjecture.Network.QuartetPin
import KnuthConjecture.Network.ControlPass
import KnuthConjecture.Network.BothPrivate

set_option autoImplicit false

/-! # All six names cannot be present in a six-gate circuit with AND ports -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

open TableSearch Restriction.Block

variable {σ : State145} {n : Net} {a : Nat → Nat} {i j : Nat} {g : Box} {G : Program}
    {p : Bool} (h : Ordinary σ n a)
include h

theorem Ordinary.starts_xor (ha : AndPorts n) (eq : n.G = g :: G) : g.conj = false := by
  have act := h.run.toActive
  rw [eq] at act
  apply Bool.eq_false_iff.mpr
  intro hand
  rw [AndPorts,eq] at ha
  have ne := act.different _ List.mem_cons_self
  exact ne ((ha _ List.mem_cons_self hand _ act.chain.1 (.inl rfl)).2 _
    act.chain.2.1 (.inr rfl)).symm

theorem Ordinary.direct (ha : AndPorts n) (hi : i ∈ n.X)
    (hg : g ∈ n.G) (hand : g.conj = true) (ri : g.reads i) :
    (refs n.G n.o).count i = 1 ∧ ∃ j ∈ ids n.G, g.reads j ∧ i ≠ j := by
  obtain ⟨eq,diff⟩ := ha g hg hand i hi ri
  refine ⟨(h.count hi).trans eq,?_⟩
  obtain ⟨j,rj,ne⟩ : ∃ j, g.reads j ∧ i ≠ j := by
    rcases ri with rfl|rfl
    · exact ⟨g.b,.inr rfl,h.run.different g hg⟩
    exact ⟨g.a,.inl rfl,(h.run.different g hg).symm⟩
  have mem := h.run.chain.cover _ (rj.ref hg n.o)
  exact ⟨j,(List.mem_append.mp mem).resolve_left (fun hj => ne (diff j hj rj).symm),rj,ne⟩

theorem Ordinary.full_quartet (ha : AndPorts n)
    (m : Model σ.Dom (target σ) n.v n.X (task p false) (names p))
    (size : n.G.length ≤ 6) : False := by
  have act := h.run.toActive
  have len := m.perm.length_eq
  rw [List.length_map,show (names p).length = 6 from rfl] at len
  have rep : 0 < excess n.L n.X 1 := by
    apply Nat.pos_of_ne_zero
    intro e
    have only (i) (hi : i ∈ n.X) : (refs n.G n.o).count i = 1 := by
      have lo := List.count_pos_iff.mpr (act.used _ hi)
      have hi' : n.d i ≤ 1 + excess n.L n.X 1 := excess_at hi
      rw [h.count hi] at lo ⊢
      omega
    cases eq : n.G with
    | nil =>
      have := nodup_length_le145 _ _ act.nd act.used
      simp [eq,refs] at this
      omega
    | cons g G =>
      rw [eq] at act only size
      exact all_private m act only (by simp at size ⊢;omega) (.inr (h.starts_xor ha eq))
  have no (i) (hi : i ∈ n.X) (ad : AndInput n i) : False := by
    obtain ⟨g,hg,hand,ri⟩ := ad
    obtain ⟨one,j,hj,rj,ne⟩ := h.direct ha hi hg hand ri
    have single : (refs n.G n.o).count j ≤ 1 := by
      have := h.opt.run.beta h.basic
      have := h.gates
      have := excess_at (P := refs n.G n.o) (d := 1) hj
      omega
    have ctr (ctrl : m.label i = Q ∨ m.label i = Block.V) : False := by
      obtain ⟨r,e⟩ := (all_symm p false).one_control m ctrl
      have := Lower.partner (control_pin p) r act hi (by rw [e])
        (by rw [e];intros;unfold outsidePin;split <;> rfl) hg hand ri rj ne one hj single
      omega
    have mem : m.label i ∈ Q :: Block.V :: last p :: data :=
      m.perm.mem_iff.mpr (List.mem_map_of_mem hi)
    rcases List.mem_cons.mp mem with e|mem
    · exact ctr (.inl e)
    rcases List.mem_cons.mp mem with e|mem
    · exact ctr (.inr e)
    obtain ⟨r,e,_⟩ := (all_symm p false).single m mem
    have := Lower.partner (data_pin p) r act hi
      (by rw [e];exact List.perm_middle (a := last p) (l₁ := [Q,Block.V]))
      (by rw [e];exact pin_last p) hg hand ri rj ne one hj single
    omega
  have := h.forced no
  omega

#print axioms Ordinary.full_quartet

end KnuthNet.Six
