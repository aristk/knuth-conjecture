import KnuthConjecture.Network.BranchCount
import KnuthConjecture.Network.PrivatePair
import KnuthConjecture.Network.SevenSigns

set_option autoImplicit false

/-! # The lower bound at index four

There are at most two uses beyond a tree. A repeated input consumes
one of them. The rank bound leaves only rank six, where a translation
would have to exchange acceptance and rejection. Each section on the
repeated input accepts at most ten out of its thirty-two points.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ : State145} {n : Net} {a : Nat → Nat} {q : Nat}

theorem Violation.no_anti_six (h : Violation σ n a) (hp : phi11 σ = 20)
    (hf : σ.Fp.length = 6) (hq : q ∈ n.X) (hd : 2 ≤ n.d q) : ¬Anti σ := by
  obtain ⟨p, prim⟩ := h.primary hq
  have he := h.bad
  have hc := inst11_of_inst37 h.inst
  have side (b) : Few (cut11 σ (input11 (a q)) p b) 10 := by
    let τ := cut11 σ (input11 (a q)) p b
    obtain ⟨_, hz, hk⟩ := primary_forms h.inst h.triangleFree prim.real prim.pivot prim.odd b
    have ht : Inst11 τ := cut_inst11 hc _ prim.pivot b
    have hl : phi11 τ = 16 := hk.trans (by omega)
    have hi := inst37_of_inst11 ht (ht.accepts (by omega)) hz
    have hr : τ.Fp.length + 1 = σ.Fp.length := cut_dim11 _ prim.pivot b
    have hm : τ.Re.length = 7 := by
      have hh := hl
      rw [phi11, hz] at hh
      omega
    obtain ⟨m, _, hv, _, _, _, hv', _⟩ := prim.exact_section h.below h.large (by omega) b
    change phi11 τ = (m.price : Int) + 6 at hv'
    exact (seven_equality hi (by omega) hm hv (by omega)).2
  exact (Few.glue hc (coordinateEvaluation_boolLinear _) prim.pivot prim.odd
    (side false) (side true)).no_anti hc (by rw [hf]; decide)

theorem Violation.ordinary (h : Violation σ n a) (he : n.surplus ≤ 3) :
    ∃ m, Violation σ m a ∧ m.Y = [] ∧ m.R = [] := by
  obtain ⟨m, ho, hb, hx, hy, hr, hp, hw, _⟩ := h.opt.ordinary h.basic
    (h.opt.no_pair (nonconstant h.inst (by have := h.large; omega)) h.basic.normal) he
  refine ⟨m, ⟨h.inst, ho, hb, ?_, h.large, hp.symm ▸ h.bad, h.below⟩, hy, hr⟩
  intro i hi
  rw [hx] at hi
  rw [hw _ hi]
  exact h.reads _ hi

/-- A violation at large potential needs index at least five. -/
theorem Violation.index_five (h : Violation σ n a) : σ.Re.length + 5 ≤ 2 * σ.Fp.length := by
  apply Nat.le_of_not_gt
  intro hn
  have hk := h.index
  have hl := h.large
  have pe : phi11 σ = 2 * (σ.Fp.length : Int) + 8 := by
    rw [phi11, h.inst.noAux]
    omega
  have he : n.surplus ≤ 2 := by
    have := h.bad
    have := h.span.length
    have := h.opt.run.surplus h.basic
    omega
  obtain ⟨m, hm, hy, hr⟩ := h.ordinary (by omega)
  have hv := hm.bad
  have hf := hm.span.length
  have hh := hm.opt.run.beta hm.basic
  have hg : m.gates = m.G.length := by simp [Net.gates, hr]
  have hw : m.price = m.gates + m.X.length := rfl
  obtain ⟨q, hq, hd⟩ := hm.repeat_or_excess.resolve_right (by omega)
  have he' : 1 ≤ excess m.L m.X 1 := by
    have := excess_at (P := m.L) (d := 1) hq
    unfold Net.d at hd
    omega
  have hc := hm.opt.run.occurrences hm.basic hy hr
  rcases hm.reads.branch_rank hm.opt.run hm.inst (by omega) (by omega) hy
    (hm.partner hy) (by omega) with h | h | ⟨h, ha⟩
  · omega
  · omega
  exact hm.no_anti_six (by omega) (by omega) hq hd ha

#print axioms Violation.index_five

end KnuthNet
