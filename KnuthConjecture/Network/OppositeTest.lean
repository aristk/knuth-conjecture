import KnuthConjecture.Network.JointPort

set_option autoImplicit false

/-! # A signed translation test on the other side of a linear port -/

namespace KnuthChart

open KnuthMatrix KnuthNet KnuthEquality

variable {σ τ ρ : State145} {z : Bits} {b : Bool}

theorem balanced_of_translation (hi : Inst37 σ) (hp : 16 < phi11 σ)
    (hk : σ.Re.length + 2 ≤ 2 * σ.Fp.length) (hz : Shift σ z) (hn : z ≠ fun _ => false)
    (he : ∀ x, σ.Dom x → xor (target σ x) (target σ (xorDir x z)) = b) : Balanced σ := by
  cases b
  · obtain ⟨v,hv',hf,hm⟩ := chart_shift hz
    obtain ⟨p,hp,hz'⟩ := hz.nonzero (inst11_of_inst37 hi) hn
    have ne : v ≠ zerosM145 σ.Fp.length := by
      intro hh
      rw [← hf p,hh,dotB_zerosM_right145] at hz'
      contradiction
    apply critical_of_period hi hk hv' ne
    intro y hy
    rw [← point_spec, ← point_spec, hm _ hy, bxor_false145 (he (σ.point y) ⟨y,rfl⟩)]
  exact Anti.balanced ⟨z,hz,he⟩ hi hp

end KnuthChart

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n m k : Net} {a : Nat → Nat} {W : List Nat} {u q s i : Nat}
  {f : Wiring} {g : Box}

theorem Projected.symmetry (h : Projected τ n m k a q f) (hs : Symmetry τ k a) :
    Symmetry τ m a := by
  apply hs.transfer h.opt.run h.eq.fit.run _ h.eq.reads
  · exact ⟨by rw [h.gates],fun _ _ _ => by simp [Net.port,h.value]⟩
  intro i hi
  have read := h.eq.reads i (h.inputs.symm ▸ hi)
  rw [Net.port,h.value] at read
  exact read

namespace ReadTriangle

variable (h : ReadTriangle σ n a W u q s)
include h

theorem and_of_symmetry (hs : Merged σ τ W u (a q) (a s))
    (he : Outside σ ρ W u (a q) (a s)) (ha : Balanced τ)
    (p : Projected τ n m k a q f) (hy : Symmetry τ k a) : AndInput n q := by
  apply Classical.byContradiction
  intro hn
  have hp := h.big
  have hv := he.price
  have hr := h.fit.run.restrict he.cut.sub
  have hr' := p.trace.twin hr (h.opt.different (nonconstant h.inst (by omega))) p.zero
    (h.reads.fixed_on h.left he.cut) hn
  have run := hr'.target (Same.of_eq he.answer)
  obtain ⟨z,hz,ne,w,hw,read⟩ := p.symmetry hy
  have hρ : Shift ρ z := he.cut.shift.mpr (hs.cut.shift.mp hz)
  have hk : ρ.Re.length + 2 ≤ 2 * ρ.Fp.length := by
    have hh := h.index4
    rw [h.perm.length_eq] at hh
    rw [he.real]
    have := he.rank
    simp only [List.length_cons] at *
    omega
  apply he.not_balanced hs ha
  apply balanced_of_translation he.clean (by omega) hk hρ ne (b := w m.o)
  intro x hx
  apply hw.result run hx (dom_translate hx hρ)
  intro l hl
  have hm := (mem_omit.mp (p.trace.inputs ▸ hl)).1
  rw [p.trace.val,read _ hl]
  exact h.reads.delta (hs.cut.shift.mp hz).1 (he.cut.sub _ hx) _ hm

end ReadTriangle

#print axioms ReadTriangle.and_of_symmetry

end KnuthNet
