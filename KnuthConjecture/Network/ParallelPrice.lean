import KnuthConjecture.Network.ParallelMove

set_option autoImplicit false

/-! # The budget on the base chart and its coherent translates -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {F : Int} {W : List Nat}

theorem Slides.run (h : Slides σ τ t F) (hr : Inst11 ρ)
    (points : ∀ x, ρ.Dom x ↔ τ.Dom x)
    (hz : Shift σ z) (ht : t z = false) (hp : 10 < phi11 ρ)
    (test : ∀ x, τ.Dom x → target ρ x = translated σ z x) :
    ∃ m, Runs ρ.Dom (target ρ) m ∧ Atoms τ m.v m.X ∧
      Separating τ m.v m.X ∧ (m.price : Int) + 6 + F ≤ phi11 τ := by
  have he : ∀ x, ρ.Dom x → τ.Dom x := fun _ => (points _).mp
  have same := Same.of_eq (D := ρ.Dom) fun x hx => test x (he x hx)
  have no : ¬Fixed τ.Dom (translated σ z) :=
    fun hf => varies_large hr hp (same.fixed (hf.restrict he))
  obtain ⟨m,run,ha,hs,hc⟩ := h.replay z hz ht no
  exact ⟨m,(run.restrict he).target same,ha,hs,hc⟩


namespace Family

variable (h : Family σ τ t F)
include h

theorem sub : Sub σ τ := h.trail.sub (inst11_of_inst37 h.inst)

theorem base_fit :
    ∃ n, Fit τ n ∧ Separates τ.Dom n ∧ (n.price : Int) + 6 + F ≤ phi11 τ := by
  have hp := h.residual.large
  obtain ⟨n,run,ha,hs,hc⟩ := h.run h.sub.inst (fun _ => Iff.rfl) (Shift.origin σ)
    h.linear.zero (by omega) (by
      intro x hx
      have := (restriction_of_sub (inst11_of_inst37 h.inst) h.sub x hx).2
      rw [translated,show xorDir x (fun _ => false) = x by funext; simp [xorDir]]
      exact this)
  exact ⟨n,⟨h.sub.inst,run,ha⟩,hs,hc⟩

theorem clean : Inst37 τ := by
  by_cases hp : phi11 τ ≤ 14
  · exact (h.residual.small hp).1
  obtain ⟨n,hn,hs,hc⟩ := h.base_fit
  have := h.residual.gain
  have := h.below.lower.large hn (by omega) h.rank
  exact h.below.lower.clean_of_separates hn (by omega) h.rank (by omega) hs

theorem inputs (hf : Frozen σ τ W) (hz : Shift σ z) (ht : t z = false)
    (hc : Coherent σ τ z) (hr : Presents τ ρ τ.Re (xorDir τ.sign z) (movedBias σ τ W z)) :
    ∃ n, Fit ρ n ∧ (n.price : Int) + 6 + F ≤ phi11 ρ := by
  have he : phi11 ρ = phi11 τ := by rw [hr.phi,phi11,h.clean.noAux];omega
  have hp := h.residual.large
  have hg (x) (hx : τ.Dom x) : target ρ x = translated σ z x := by
    apply Bool.eq_iff_iff.mpr
    rw [hr.test,translated,target_iff (inst11_of_inst37 h.inst)]
    have eq := hf.score_eq h.inst h.trail hc hx
    have eg : (fun i => signZ (xor (xorDir τ.sign z i) (x i))) = term τ (xorDir x z) := by
      funext i
      simp [term,signBit,xorDir,Bool.xor_comm,Bool.xor_left_comm]
    rw [eg]
    exact (congrArg (· = (0 : Int)) eq.symm).to_iff
  obtain ⟨m,run,ha,_,fee⟩ := h.run hr.inst hr.points hz ht (by omega) hg
  refine ⟨m,⟨hr.inst,run,fun i hi => ?_⟩,by omega⟩
  have sub (x) := (hr.points x).mp
  rcases atom_iff.mp (ha i hi) with e | ⟨j,hj,hj'⟩
  · exact atom_iff.mpr (.inl (e.restrict sub))
  exact atom_iff.mpr (.inr ⟨j,hr.names ▸ real_of_mem h.clean hj,hj'.restrict sub⟩)

theorem binding (hn : phi11 τ = 14 → ¬Relates τ τ.Re) : F = 0 := by
  obtain ⟨n,hn',_,hc⟩ := h.base_fit
  have := h.residual.gain
  rcases h.below.lower _ h.clean h.rank n hn' with bound | ⟨e,_⟩
  · omega
  exact (hn (e.phi h.clean) ⟨h.clean.normal.Renodup,fun _ e => e,e.relation⟩).elim

theorem phases (e : F = 0) : Phases σ τ :=
  phases_of_price (h.trail.weaken (fun _ => e)) (inst11_of_inst37 h.inst) h.clean.noAux

end Family
end KnuthNet
