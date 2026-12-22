import KnuthConjecture.Network.Selector

set_option autoImplicit false

/-! # The control bit is a private XOR input -/

namespace KnuthNet.Selector

open KnuthMatrix KnuthChart KnuthEquality

variable {σ ρ : State145} {n m t : Net} {a : Nat → Nat} {q k : Nat} {f : Wiring}
  (h : Selector σ ρ n a q k)
include h

theorem project : ∃ m t f, Projected ρ n m t a k f := by
  have pos : 0 < n.d k := List.count_pos_iff.mpr (h.basic.used _ h.aux)
  exact h.below.lower.project h.rankIH h.aux h.basic
    ((h.run.restrict h.sub).target (Same.of_eq h.answer)) h.clean h.big h.rank
    (by have := h.cost; omega) h.fixed h.reads

theorem once : n.d k = 1 := by
  obtain ⟨m,t,f,p⟩ := h.project
  have pos : 0 < n.d k := List.count_pos_iff.mpr (h.basic.used _ h.aux)
  have := p.opt.low t p.eq.fit.run p.eq.opt.src
  have := p.eq.opt.low m p.opt.run p.opt.src
  have := p.eq.price
  have := h.cost
  have price := p.trace.price
  simp at price
  omega

theorem linear : ¬AndInput n k := by
  rintro ⟨g,hg,hc,hr⟩
  obtain ⟨b,hb⟩ := Box.blocked_value (h.run.sound _ hg) hc hr
  obtain ⟨d,hd⟩ := h.fixed
  obtain ⟨e,sub,ans,val⟩ := h.choose (fun _ => xor b d)
  let m := {n with v := n.v ∘ e}
  have run : Runs ρ.Dom (target ρ) m := h.run.sample e sub ans
  have fixed (x) (hx : ρ.Dom x) : n.v (e x) k = b := by
    rw [val x hx k h.aux,ite_eq_left (.inr rfl),show n.v x k = d from hd _ hx]
    simp
  have reads (i) (hi : i ∈ m.X) (ne : i ≠ k) :
      a i ∈ ρ.Re ∧ Same ρ.Dom (m.port i) (coord (a i)) := by
    obtain ⟨hm,hs⟩ := h.reads i hi ne
    refine ⟨hm,Same.trans ?_ hs⟩
    exact Same.of_phase (b := if i = q then xor b d else false) (fun x hx => by
      change n.v (e x) i = xor _ (n.v x i)
      rw [val _ hx _ hi]
      by_cases hiq : i = q <;> simp [hiq,ne])
  have pos : 0 < n.d k := List.count_pos_iff.mpr (h.basic.used _ h.aux)
  have price : (m.price : Int) + 6 ≤ phi11 ρ + m.d k + 1 := by
    have := h.cost
    change (n.price : Int) + 6 ≤ phi11 ρ + n.d k + 1
    omega
  obtain ⟨t,z,f,p⟩ := h.below.lower.project h.rankIH (n := m) h.aux
    ⟨h.basic.normal,h.basic.used,h.basic.live⟩ run h.clean h.big h.rank price ⟨b,fixed⟩ reads
  have apart : Apart [k] m.G := fun r hm ha hb =>
    h.diff r hm ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm)
  apply p.trace.no_fix run.chain apart p.zero (List.mem_append_left _ h.aux) hg hr (by simp)
  obtain ⟨c,he⟩ := hb
  exact ⟨c,fun x hx => he _ ⟨sub _ hx,fixed _ hx⟩⟩

theorem and_ports : AndPorts n := by
  intro g hg hc i hi hr
  have ne (t) (ht : g.reads t) : t ≠ k := fun e => h.linear ⟨_,hg,hc,e ▸ ht⟩
  obtain ⟨hd,hs⟩ := h.ports _ hg hc _ hi (ne _ hr) hr
  exact ⟨hd,fun j hj he => hs _ hj (ne _ he) he⟩

theorem asym (p : Projected ρ n m t a k f) : ¬Symmetry ρ t a := by
  intro hs
  obtain ⟨z,hz,ne,w,hw,read⟩ := p.symmetry hs
  have inputs (x) (hx : ρ.Dom x) (i) (hi : i ∈ m.X) :
      xor (m.v x i) (m.v (xorDir x z) i) = w i := by
    rw [p.trace.val,read _ hi]
    obtain ⟨hi',hn⟩ := mem_omit.mp (p.trace.inputs ▸ hi)
    exact ((h.reads i hi' (by simpa using hn)).2.diff hx (dom_translate hx hz)).trans
      (by simp [coord,xorDir])
  exact h.resists z hz ne fun _ hg hc =>
    p.unchanged h.run.chain h.diff hw hz inputs _ (base ρ) _ hg hc
      (fun e => h.linear ⟨_,hg,hc,e⟩)

#print axioms linear
#print axioms asym

end KnuthNet.Selector
