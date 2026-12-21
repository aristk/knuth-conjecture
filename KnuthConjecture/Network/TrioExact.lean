import KnuthConjecture.Network.TrioCut

set_option autoImplicit false

/-! # The small-rank exception and the eight-unit bound -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace TrioCut
variable (h : TrioCut σ τ ρ n a q i j u r t b)
include h

theorem kept : a i ∈ ρ.Re := (h.real_all _).mpr ⟨h.member,h.ne,h.rotate.ne⟩

theorem old (hl : w ∈ ρ.Re) : w ∈ σ.Re := h.face.old _ ((h.real_all _).mp hl).1

theorem lower : 14 ≤ phi11 ρ := by have := h.fee;have := h.big;omega

theorem smaller : ρ.Fp.length < σ.Fp.length := by have := h.rank;omega

theorem shift (hz : Shift σ z) (eq : z (a i) = z (a j)) (off : z (a u) = false) :
    Shift ρ z := by
  apply h.cut.shift.mpr
  refine ⟨h.face.on_plane hz ?_,off⟩
  have hh := h.dir hz
  simpa [eq,off] using hh.symm

theorem ordinary (hf : FlipPair σ (a i) (a j)) : ¬Relates ρ ρ.Re := by
  intro rel
  obtain ⟨z,hz,zi,zj,off⟩ := hf
  have hk := h.shift hz (zi.trans zj.symm) (off _ h.rotate.swap.real
    h.rotate.ne.symm h.swap.rotate.ne.symm)
  exact Bool.false_ne_true ((par_left rel.nd h.kept (rel.direction hk) (fun l hl ne =>
    off _ (h.old hl) ne ((h.real_all _).mp hl).2.1)).symm.trans zi)

theorem low (hf : phi11 σ = 22 → FlipPair σ (a i) (a j))
    (fit : Fit ρ m) : phi11 ρ ≤ (m.price : Int) + 6 := by
  rcases h.lowerIH _ h.clean h.smaller _ fit with ok | ⟨ex,_⟩
  · exact ok
  have := ex.phi h.clean
  exact (h.ordinary (hf (by have := h.fee;omega))
    ⟨h.clean.normal.Renodup,fun _ e => e,ex.relation⟩).elim

theorem exact (hf : phi11 σ = 22 → FlipPair σ (a i) (a j))
    (run : Runs ρ.Dom (target ρ) m) (read : Reads ρ m a) (pay : m.price + 8 ≤ n.price) :
    m.price + 8 = n.price ∧ Opt ρ.Dom (target ρ) (Input ρ) m ∧
    Aligned ρ ∧ Ports ρ m a ∧ (TriangleFree ρ → 16 ≤ phi11 ρ) := by
  have fit := read.fit (inst11_of_inst37 h.clean) run
  have := h.fee
  have := h.lower
  have := h.price
  have := h.low hf fit
  have he : phi11 ρ = (m.price : Int) + 6 := by omega
  have opt := fit.opt_of_low (nonconstant h.clean (by omega))
    (fun k hk => by have := h.low hf hk;omega)
  have good : 16 ≤ phi11 ρ ∨ (¬TriangleFree ρ ∧ ρ.Fp.length = 4 ∧
      ρ.Re.length = 5 ∧ ¬Relates ρ ρ.Re) := by
    by_cases large : 16 ≤ phi11 ρ
    · exact .inl large
    have := phi_even11 ρ
    have eq : phi11 ρ = 14 := by omega
    have small : phi11 σ = 22 := by omega
    have := h.six
    have := h.index
    have := h.rank
    have no := h.ordinary (hf small)
    rw [phi11,h.inst.noAux] at small
    rw [phi11,h.clean.noAux] at eq
    have hr : ρ.Fp.length = 4 := by omega
    have hm : ρ.Re.length = 5 := by omega
    obtain ⟨_,u,v,w,rel⟩ := triangle_fourteen h.clean hr hm no
      (fun lt => by have := lt _ fit;omega)
    exact .inr ⟨rel.not_free,hr,hm,no⟩
  obtain ⟨ha,hp⟩ := h.below.on_optimal h.clean (by omega) h.smaller opt read he good
  exact ⟨by omega,opt,ha,hp,fun ht => good.resolve_right (fun e => e.1 ht)⟩

end TrioCut
end KnuthNet
