import KnuthConjecture.Network.SignedInputs
import KnuthConjecture.Network.BlockedFace

set_option autoImplicit false

/-! # An active ordinary program at low surplus -/

namespace KnuthNet

open KnuthMatrix KnuthChart TableSearch KnuthEquality

variable {n : Net} {s : Sig} {D : Domain} {A : Sig → Prop}

/-- At low excess the ordinary representation retains all input names.
    Recover the first gate and the remaining program as a single active chain. -/
theorem Opt.active (h : Opt D s A n) (hb : Basic n) (ht : ¬Fixed D s)
    (he : n.surplus ≤ 3) (hl : 2 ≤ n.X.length) :
    ∃ (g : Box) (G : Program) (v : Values) (o : Nat), Active D s n.X (g :: G) v o ∧
      (g :: G).length = n.gates ∧ ∀ i ∈ n.X, wire v i = n.port i := by
  obtain ⟨m, ho, _, hx, hy, hr, hp, hv, _⟩ := h.ordinary hb (h.no_pair ht hb.normal) he
  have hc : Chain n.X m.G m.o := by simpa [Net.U, hx, hy] using ho.run.chain
  have hg : m.G.length = n.gates := by simpa [Net.price, Net.gates, hr, hx] using hp
  have := h.run.inputs_le hb
  have hu : ∀ i ∈ n.X, i ∈ refs m.G m.o := by
    intro i hi
    have hu := ho.used i (hx.symm ▸ hi)
    simpa [Net.L, hr, Net.P, mem_ports, Net.U, hx, hy, hi] using hu
  obtain ⟨g, G, hh⟩ : ∃ g G, m.G = g :: G := by
    cases eq : m.G with
    | nil => rw [eq, List.length_nil] at hg; omega
    | cons g G => exact ⟨_, _, rfl⟩
  refine ⟨g, G, m.v, m.o, ?_⟩
  rw [← hh]
  exact ⟨⟨hc, ho.run.sound, ho.run.result, ho.live, hu, h.run.lin.inputs, ho.different ht⟩, hg, hv⟩

end KnuthNet
