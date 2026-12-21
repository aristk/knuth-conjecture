import KnuthConjecture.Network.SixComplement

set_option autoImplicit false

/-! # The transmitting phase of an exact triangle, including potential fourteen -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

/-- A projected equality. At fourteen the contract requires the
    four-dimensional case that is outside the exceptional relation. -/
structure FaceNet (σ : State145) (n : Net) (a : Nat → Nat) : Prop where
  inst : Inst37 σ
  price : phi11 σ = (n.price : Int) + 6
  opt : Opt σ.Dom (target σ) (Input σ) n
  basic : Basic n
  reads : Reads σ n a
  below : Below RankClaims σ
  range : 18 ≤ phi11 σ ∨ (σ.Fp.length = 4 ∧ σ.Re.length = 5 ∧ ¬Relates σ σ.Re)

namespace FaceNet
variable (h : FaceNet σ n a)
include h

theorem fit : Fit σ n := h.opt.fit (inst11_of_inst37 h.inst)

theorem low : 14 ≤ phi11 σ ∧ phi11 σ ≠ 16 := by
  rcases h.range with he | ⟨hd,hm,_⟩
  · omega
  rw [phi11,h.inst.noAux,hd,hm]; decide

theorem varies : ¬Fixed σ.Dom (target σ) := nonconstant h.inst (by have := h.low; omega)

theorem once (hi : i ∈ n.X) (hd : Direct σ u (a i) (a j)) (hu : u ∉ n.X.map a) :
    n.d i = 1 ∧ ∀ g ∈ n.G, g.reads i →
      ¬Fixed (fun v => σ.Dom v ∧ signBit σ v (a i) = triple σ u (a i) (a j)) (n.port g.dst) := by
  have hp := h.low
  obtain ⟨W,hw⟩ := hd.rel.remainder
  obtain ⟨τ,hs⟩ := hd.slice h.inst (by omega) hw (triple σ u (a i) (a j))
  have ht := hs.price
  have hr := hs.rank
  have run := (h.opt.run.restrict hs.view.sub).target
    (Same.of_eq (fun _ hx => hs.answer h.inst hd.rel hw hx))
  have fixed : Fixed τ.Dom (n.port i) := by
    apply ((h.reads i hi).2.restrict hs.view.sub).fixed
    refine ⟨xor (σ.sign (a i)) (triple σ u (a i) (a j)),fun v hv => ?_⟩
    rw [← ((hs.dom _).mp hv).2]
    simp [coord,signBit,xorDir]
  obtain ⟨m,f,proj⟩ := run.trace_inputs h.basic.live (nonconstant hs.clean (by omega))
    (M := [i]) (by simp [hi]) (by simp) (by simpa) (fun _ hm => (single_width h.basic i _ hm).1)
  have read : Reads τ m a := by
    intro l hl
    rw [proj.inputs] at hl
    obtain ⟨hl,ne⟩ := mem_omit.mp hl
    have hh := hw.mem_iff.mp (real_of_mem h.inst (h.reads _ hl).1)
    have he : a l ≠ a i := fun e => ne (List.mem_singleton.mpr (h.reads.injective h.opt h.varies hl hi e))
    refine ⟨hs.clean.normal.realSub _ ?_,?_⟩
    · rw [hs.real]
      exact (List.mem_cons.mp ((List.mem_cons.mp hh).resolve_left (fun e => hu
        (List.mem_map.mpr ⟨_,hl,e⟩)))).resolve_left he
    rw [Net.port,proj.val]
    exact (h.reads _ hl).2.restrict hs.view.sub
  have price := proj.price
  simp at price
  have fit := read.fit (inst11_of_inst37 hs.clean) proj.run
  have := h.price
  have : 0 < n.d i := List.count_pos_iff.mpr (h.basic.used _ hi)
  have := (h.below.lower τ hs.clean (by omega) m fit).resolve_right fun he => by
    have := he.1.phi hs.clean; omega
  refine ⟨by omega,?_⟩
  intro g hg he hf
  have ha : Apart [i] n.G := by
    intro k hk hm hn
    exact h.opt.different h.varies _ hk
      ((List.mem_singleton.mp hm).trans (List.mem_singleton.mp hn).symm)
  exact proj.no_fix h.fit.run.chain ha (by omega) (List.mem_append_left _ hi) hg he
    List.mem_cons_self (hf.restrict (fun _ hx => (hs.dom _).mp hx))

end FaceNet

end KnuthNet
