import KnuthConjecture.Network.LinkedSigns

set_option autoImplicit false

/-! # A linked triangle cannot already have a common AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {n m k : Net} {a : Nat → Nat} {W : List Nat} {u q s i : Nat}
  {f : Wiring} {g : Box} {b : Bool}

theorem Reads.fixed_on (ha : Reads σ n a) (hq : q ∈ n.X)
    (hs : SignCut σ τ (a q) b) : Fixed τ.Dom (n.port q) := by
  apply ((ha q hq).2.restrict hs.sub).fixed
  refine ⟨τ.x0 (a q),fun x hx => (signBit_eq σ (a q)).mp ?_⟩
  exact ((hs _).mp hx).2.trans ((hs _).mp (base τ)).2.symm

theorem Reads.opposite (ha : Reads σ n a) (hq : q ∈ n.X)
    (hs : SignCut σ τ (a q) b) (he : SignCut σ ρ (a q) (!b))
    (hr : Runs σ.Dom (target σ) n) (hg : g ∈ n.G) (hc : g.conj = true)
    (hi : g.reads q) (hn : ¬Fixed τ.Dom (n.port g.dst)) : Fixed ρ.Dom (n.port g.dst) := by
  obtain ⟨v,hv⟩ := Box.blocked_value (hr.sound _ hg) hc hi
  obtain ⟨d,hd⟩ := ha.fixed_on hq hs
  have ne : d ≠ v := fun e => hn (hv.restrict (fun _ hx => ⟨hs.sub _ hx,(hd _ hx).trans e⟩))
  apply hv.restrict
  intro x hx
  have diff : n.v x q ≠ d := by
    intro eq
    have e := (ha _ hq).2.symm.agree (he.sub _ hx) (hs.sub _ (base τ))
      (eq.trans (hd _ (base τ)).symm)
    have hh := (signBit_eq σ (a q)).mpr (show x (a q) = τ.x0 (a q) from e)
    rw [((he _).mp hx).2,((hs _).mp (base τ)).2] at hh
    simp at hh
  exact ⟨he.sub _ hx,(Bool.eq_not_of_ne diff).trans (Bool.eq_not_of_ne ne.symm).symm⟩

namespace ReadTriangle

variable (h : ReadTriangle σ n a W u q s)
include h

theorem balanced_after (hs : Merged σ τ W u (a q) (a s))
    (ib : Below BalanceStep σ) (ip : Below PortStep σ) (hn : ¬HasDirect σ) : Balanced τ := by
  obtain ⟨_,_,_,p⟩ := h.project hs
  exact (ib _ hs.clean (by have := hs.rank; omega) _ a p.eq).balanced hs.clean
    (h.free_after hs ip hn)

theorem exterior (hs : Merged σ τ W u (a q) (a s))
    (ib : Below BalanceStep σ) (ip : Below PortStep σ) (hn : ¬HasDirect σ) :
    ∃ ρ, Outside σ ρ W u (a q) (a s) := by
  obtain ⟨η,ht⟩ := h.swap.merge
  exact hs.outside (by have := h.big; omega) hn
    (hs.pair ht (h.balanced_after hs ib ip hn) (h.swap.balanced_after ht ib ip hn))

theorem forced (hs : Merged σ τ W u (a q) (a s)) (he : Outside σ ρ W u (a q) (a s))
    (hg : g ∈ n.G) (hc : g.conj = true) (hr : g.reads q) : Fixed ρ.Dom (n.port g.dst) := by
  obtain ⟨_,_,_,p⟩ := h.project hs
  apply h.reads.opposite h.left hs.cut he.cut h.fit.run hg hc hr
  apply p.trace.no_fix h.fit.run.chain _ p.zero (List.mem_append_left _ h.left) hg hr (by simp)
  intro k hk hm hn
  exact h.opt.different (nonconstant h.inst (by have := h.big; omega)) k hk
    ((List.mem_singleton.mp hm).trans (List.mem_singleton.mp hn).symm)

theorem outside_mem (i) (hi : i ∈ n.X) (hq : i ≠ q) (hs : i ≠ s) : a i ∈ W :=
  (List.mem_cons.mp (h.rest i hi hq)).resolve_left fun e => hs
    (h.reads.injective h.opt (nonconstant h.inst (by have := h.big; omega)) hi h.right e)

theorem no_joint (hs : Merged σ τ W u (a q) (a s)) (he : Outside σ ρ W u (a q) (a s))
    (hg : g ∈ n.G) (hc : g.conj = true) (hr : g.reads q) (ht : g.reads s) : False := by
  have hp := h.big
  have hv := he.price
  have hf := h.forced hs he hg hc hr
  have run := (h.fit.run.restrict he.cut.sub).target (Same.of_eq he.answer)
  obtain ⟨G,o,ch,sound,ans,len,drop⟩ := run.chain.drop_lone run.sound h.basic.live
    (fun e => nonconstant he.clean (by omega) (run.result.fixed e)) hg hf
  let m := {n with G := G, o := o}
  have hm : Runs ρ.Dom (target ρ) m :=
    ⟨run.lin.program_ports _ _,run.holds,run.wide,ch,sound,run.result.trans ans⟩
  have unused (i) (hi : i ∈ n.X) (hd : n.d i = 1) (hr : g.reads i) : i ∉ m.L := by
    intro hn
    obtain ⟨hn',_⟩ := Net.private_reader hi hd hg hr
    rw [n.degree (List.mem_append_left _ hi)] at hd
    exact (drop _ hr (by omega)).1 (mem_ports.mp ((List.mem_append.mp hn).resolve_left hn')).1
  let t := {m with X := m.X.erase q}
  have run' : Runs ρ.Dom (target ρ) t := by
    exact hm.erase_input h.left (unused _ h.left h.once hr)
  have st : s ∈ t.X := (List.mem_erase_of_ne h.ne).mpr h.right
  have ns : s ∉ t.L := by
    intro e
    apply unused _ h.right h.swap.once ht
    rcases List.mem_append.mp e with e | e
    · exact List.mem_append_left _ e
    have ee := mem_ports.mp e
    exact List.mem_append_right _ (mem_ports.mpr ⟨ee.1,(List.erase_sublist.append_right _).subset ee.2⟩)
  obtain ⟨l,rl,xl,vl,gl⟩ := run'.unused st ns
  have read : Reads ρ l a := by
    intro i hi
    obtain ⟨ne,hi⟩ := run'.lin.inputs.mem_erase_iff.mp (xl ▸ hi)
    obtain ⟨ne',hi⟩ := hm.lin.inputs.mem_erase_iff.mp hi
    refine ⟨he.clean.normal.realSub _ (by rw [he.real]; exact h.outside_mem _ hi ne' ne),?_⟩
    rw [Net.port,vl]
    exact (h.reads _ hi).2.restrict he.cut.sub
  have := h.lowerIH.large (read.fit (inst11_of_inst37 he.clean) rl)
    (by omega) (by have := he.rank; omega)
  have := h.price
  simp only [Net.price,xl,List.length_erase_of_mem st,t,List.length_erase_of_mem h.left,
    Net.gates,m] at *
  omega

end ReadTriangle

#print axioms ReadTriangle.no_joint

end KnuthNet
