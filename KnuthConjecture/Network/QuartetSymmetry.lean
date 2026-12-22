import KnuthConjecture.Network.MajorityFinal

set_option autoImplicit false

/-! # Tight ordinary circuits for a quartet have a nonzero symmetry -/

namespace KnuthNet.Six

open KnuthMatrix KnuthChart KnuthEquality Restriction

open TableSearch Restriction.Block

variable {σ : State145} {n : Net} {a : Nat → Nat} {i j : Nat} {g : Box} {G : Program}
    {p : Bool} (h : Ordinary σ n a)
include h

theorem Ordinary.negative_symmetry (ha : AndPorts n)
    (m : Model σ.Dom (target σ) n.v n.X (Block.neg false) quint)
    (out : Outside (n := n) a m) (len : n.G.length ≤ 7) : Symmetry σ n a := by
  apply Classical.byContradiction
  intro rigid
  have inside (j) (hj : j ∈ n.X) (ad : AndInput n j) : m.label j ∈ data := by
    have once : (refs n.G n.o).count j = 1 := by
      obtain ⟨g,hg,and,r⟩ := ad
      exact (h.direct ha hj hg and r).1
    have no (ctrl : m.label j = Q ∨ m.label j = V) : False := by
      have := h.external m out hj ctrl once ad
      omega
    have mem : m.label j ∈ Q :: V :: data := m.perm.mem_iff.mpr (List.mem_map_of_mem hj)
    rcases List.mem_cons.mp mem with e|mem
    · exact (no (.inl e)).elim
    exact (List.mem_cons.mp mem).resolve_left (fun e => no (.inr e))
  obtain ⟨i,hi,ad⟩ : ∃ i ∈ n.X, AndInput n i := by
    apply Classical.byContradiction
    intro no
    have := h.rigid_price (fun j hj f => no ⟨j,hj,f⟩) rigid
    omega
  have ei := inside _ hi ad
  obtain ⟨N,hn,and,read⟩ := ad
  have only (j) (hj : j ∈ n.X) (ad : AndInput n j) : j = i := by
    apply Classical.byContradiction
    intro ne
    have ej := inside _ hj ad
    obtain ⟨g,hg,hand,rj⟩ := ad
    have diff : N ≠ g := by
      rintro rfl
      exact ne ((ha _ hn and _ hi read).2 _ hj rj)
    rcases before_or hn hg diff with e|e
    · have := h.two_data ha m hi hj ei ej (Ne.symm ne) hn and read hg hand rj e
      omega
    have := h.two_data ha m hj hi ej ei ne hg hand rj hn and read e
    omega
  obtain ⟨r,er,_⟩ := (symm true false).single m ei
  obtain ⟨cnt,layout⟩ := h.layout only rigid len
  exact Majority.Setup.impossible (n := n) (r := r) (i := i) (N := N)
    ⟨h.run.toActive,hi,er,hn,and,read,(h.direct ha hi hn and read).1,cnt,layout⟩

theorem Ordinary.quartet_symmetry {q A V} (ha : AndPorts n)
    (frame : Frame σ n a q A V) (size : A.length = 3)
    (balanced : Balanced σ) (low : n.price ≤ 12) : Symmetry σ n a := by
  have orient : Oriented σ false false := balanced.1
  obtain ⟨p,m⟩ := frame.quartet h.run.read orient size
  have := h.gates
  unfold Net.price at low
  rcases m with ⟨m,out⟩|full
  · have l := m.perm.length_eq
    rw [List.length_map,show quint.length = 5 from rfl] at l
    cases p
    · have act := h.run.toActive
      cases eq : n.G with
      | nil =>
        have := nodup_length_le145 _ _ act.nd act.used
        simp [eq,refs] at this
        omega
      | cons g G =>
        rw [eq] at act
        exact (Block.first m act (by rw [eq,List.length_cons] at this;omega) (.inr (h.starts_xor ha eq))).elim
    exact h.negative_symmetry ha m out (by omega)
  obtain ⟨m⟩ := full
  have l := m.perm.length_eq
  rw [List.length_map,show (names p).length = 6 from rfl] at l
  exact (h.full_quartet ha m (by omega)).elim

#print axioms Ordinary.quartet_symmetry

end KnuthNet.Six
