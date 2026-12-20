import KnuthConjecture.Network.AndMoment

set_option autoImplicit false

/-! # Varying one primary contribution in the middle of the program -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {J : Program} {u v m w g k b x : Box} {i j : Nat}
  {σ : State145} {n : Net} {a : Nat → Nat} {z : Bits}

structure InputChange (σ : State145) (n : Net) (J : Program) (m g : Box) (z : Bits) : Prop where
  shift : Shift σ z
  initial : Moves σ z (n.port m.dst) false
  one : Moves σ z (n.port (pin n g)) true
  rest : ∀ k ∈ J, k.dst ≠ g.dst → Moves σ z (n.port (pin n k)) false

structure LastChange (σ : State145) (n : Net) (J : Program) (m b g : Box) (z : Bits) :
    Prop extends InputChange σ n J m g z where
  changes : Moves σ z (n.port g.dst) true
  other : ∀ k, FinalXor J b k → k.dst ≠ g.dst → Moves σ z (n.port k.dst) false
  direct : ∀ k ∈ J, k.conj = true → Moves σ z (n.port k.dst) false

namespace Fan

variable (h : Fan σ n a u v m w J b)
include h

theorem flip (hg : g ∈ J) : ∃ z, InputChange σ n J m g z := by
  let d (k : Box) := unitDir g.dst k.dst
  obtain ⟨z,hz,he⟩ := h.prescribe d
  have move (i) (hi : i ∈ n.X) : Moves σ z (n.port i) (z (a i)) := by
    intro x hx
    exact ((h.reads _ hi).2.diff hx (dom_translate hx hz)).trans (by simp [coord,xorDir])
  have pinMove (k) (hk : k ∈ J) : Moves σ z (n.port (pin n k)) (d k) := by
    have hh := he k (h.sub hk) (h.middle _ hk).1
    have ht := touches_iff.mp (h.middle _ hk).1
    have hb := mt bottom_iff.mpr (Bool.eq_false_iff.mp (h.middle _ hk).2)
    rw [← hh]
    unfold pin
    split
    · rename_i ha
      have hn : k.b ∉ n.X := fun e => hb ⟨ha,e⟩
      simpa [contribution,primaryPart,ha,hn,coord] using move _ ha
    rename_i ha
    have hh := ht.resolve_left ha
    simpa [contribution,primaryPart,ha,hh,coord] using move _ hh
  have stay (k) (hk : k ∈ n.G) (ht : bottom n.X k = true) : Moves σ z (n.port k.dst) false := by
    have hn : k.dst ≠ g.dst := fun e => Bool.false_ne_true
      ((h.middle _ hg).2.symm.trans ((h.chain.same_gate hk (h.sub hg) e) ▸ ht))
    obtain ⟨ha,hb⟩ := bottom_iff.mp ht
    have hh := he k hk (touches_iff.mpr (.inl ha))
    have hc := h.fit.run.sound _ hk
    unfold Box.ok at hc
    rw [h.bottom_xor hk ht] at hc
    have hs := ((move _ ha).mix (move _ hb)).same hz (g := n.port k.dst) hc
    simp [contribution,primaryPart,ha,hb,coord,d,unitDir,hn] at hh
    rwa [hh,Bool.xor_self] at hs
  have hu := stay _ h.mem.1 h.firstPair
  have hv := stay _ h.mem.2.1 h.nextPair
  refine ⟨z,hz,?_,by simpa [d,unitDir] using pinMove _ hg,
    fun k hk hn => by simpa [d,unitDir,hn] using pinMove k hk⟩
  have hm := h.fit.run.sound _ h.mem.2.2.1
  unfold Box.ok at hm
  rcases h.combine with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb] at hm
  · exact hu.op hv hz hm
  exact hv.op hu hz hm

theorem andSignal (hg : g ∈ J) (hc : g.conj = true) :
    Op σ.Dom true (n.port (pin n g)) (n.port b.dst) (n.port g.dst) := by
  have he := (h.signal hg).2.2.2
  rwa [hc,h.partnerB hg hc] at he

theorem xorSignal (hg : FinalXor J b g) :
    Same σ.Dom (n.port g.dst) (mix (n.port (pin n g)) (n.port (prev n g))) := by
  have he := (h.signal hg.1).2.2.2
  rw [hg.2.1] at he
  exact he

theorem branchSignal (hb : b ∈ J) :
    Same σ.Dom (n.port b.dst) (mix (n.port (pin n b)) (n.port m.dst)) := by
  obtain ⟨_,hc,he⟩ := h.origin.resolve_left (h.notM hb)
  have ht := (h.signal hb).2.2.2
  rw [hc,he] at ht
  exact ht

theorem fixedBranch (hc : InputChange σ n J m g z) (hn : g.dst ≠ b.dst) :
    Moves σ z (n.port b.dst) false := by
  rcases h.origin with he | ⟨hb,_⟩
  · rw [he];exact hc.initial
  exact ((hc.rest b hb hn.symm).mix hc.initial).same hc.shift (h.branchSignal hb)

theorem final_ne (hg : FinalXor J b g) (hx : x ∈ J) (hc : x.conj = true) :
    x.dst ≠ g.dst := fun e => Bool.false_ne_true (hg.2.1.symm.trans
      ((h.chain.same_gate (h.sub hx) (h.sub hg.1) e) ▸ hc))

theorem toggle (hg : FinalXor J b g) : ∃ z, LastChange σ n J m b g z := by
  obtain ⟨z,hc⟩ := h.flip hg.1
  have hb := h.fixedBranch hc hg.2.2
  have fixed (k) (hk : k ∈ J) (he : k.conj = true) : Moves σ z (n.port k.dst) false :=
    (hc.rest k hk (h.final_ne hg hk he)).op hb hc.shift (h.andSignal hk he)
  have parent (k) (hk : FinalXor J b k) : Moves σ z (n.port (prev n k)) false := by
    rcases h.parent hk with he | ⟨x,hx,he,eq⟩
    · rw [he];exact hb
    rw [eq];exact fixed _ hx he
  exact ⟨z,hc,(hc.one.mix (parent _ hg)).same hc.shift (h.xorSignal hg),
    fun k hk hn => ((hc.rest k hk.1 hn).mix (parent k hk)).same hc.shift (h.xorSignal hk),fixed⟩

theorem pin_cancel (hg : g ∈ J) : Cancels σ (n.port (pin n g)) := by
  obtain ⟨_,hc⟩ := h.flip hg
  exact hc.one.cancel hc.shift

theorem branch_cancel (hb : b ∈ J) : Cancels σ (n.port b.dst) := by
  obtain ⟨_,hc⟩ := h.flip hb
  exact ((hc.one.mix hc.initial).same hc.shift (h.branchSignal hb)).cancel hc.shift

theorem pin_branch (hg : g ∈ J) (hc : g.conj = true) : Cancels σ (mix (n.port (pin n g)) (n.port b.dst)) := by
  obtain ⟨_,he⟩ := h.flip hg
  exact (he.one.mix (h.fixedBranch he (h.off hg hc))).cancel he.shift

theorem direct_bias (hb : b ∈ J) (hg : g ∈ J) (hc : g.conj = true) : ¬Cancels σ (n.port g.dst) :=
  (h.andSignal hg hc).uniform (h.pin_cancel hg) (h.branch_cancel hb) (h.pin_branch hg hc)

#print axioms toggle
#print axioms direct_bias

end Fan
end KnuthNet
