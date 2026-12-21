import KnuthConjecture.Network.TrioFree

set_option autoImplicit false

/-! # Consequences of balance for all three choices of the fixed sign -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem balanced : Balanced ρ := h.aligned.balanced h.clean h.free'

theorem high' : 16 ≤ phi11 ρ := h.high h.free'

theorem big' : 24 ≤ phi11 σ := by have := h.high';have := h.fee;omega

theorem block : BlockingSign σ (a u) (triple τ (a i) (a j) (a u)) := by
  obtain ⟨z,hz,all⟩ := balanced_flip (inst11_of_inst37 h.clean) h.balanced
  obtain ⟨ht,zu⟩ := h.cut.shift.mp hz
  refine ⟨h.rotate.swap.real,h.constant.symm.trans h.balanced.1,_,ht.lift h.face.sub.dom,zu,?_⟩
  intro l hl ne
  by_cases eq : l = a j
  · rw [eq,← h.same.shift hz]
    exact all _ h.kept
  exact all _ ((h.real_all _).mpr ⟨h.face.perm.mem_iff.mp hl,eq,ne⟩)

end TrioProjection

namespace TrioPlane
variable (h : TrioPlane σ τ n a q i j u r t b)
include h

theorem first (res : TrioResidue σ τ n a q r t b m)
    (hf : phi11 σ = 22 → FlipPair σ (a i) (a j)) :
    ∃ ρ k l f, TrioProjection σ τ ρ n a q i j u r t b m k l f ∨
      TrioProjection σ τ ρ n a q j i u r t b m k l f := by
  obtain ⟨ρ,hh|hh⟩ := h.choose
  · obtain ⟨_,_,_,hp⟩ := hh.project res hf
    exact ⟨_,_,_,_,.inl hp⟩
  obtain ⟨_,_,_,hp⟩ := hh.project res (fun e => (hf e).symm)
  exact ⟨_,_,_,_,.inr hp⟩

theorem big' (res : TrioResidue σ τ n a q r t b m) : 24 ≤ phi11 σ := by
  by_cases eq : phi11 σ = 22
  · have hl : σ.Re.length ≤ σ.Fp.length + 1 := by
      have := h.index
      rw [phi11,h.inst.noAux] at eq
      omega
    have test {x y z} (ht : TrioPlane σ τ n a q x y z r t b) (hf : FlipPair σ (a x) (a y)) :
        24 ≤ phi11 σ := by
      obtain ⟨_,_,_,_,pr|pr⟩ := ht.first res (fun _ => hf) <;> exact pr.big'
    rcases flip_of_three h.inst hl (show [a i,a j,a u].Nodup by
      simp [h.ne,h.rotate.ne,h.swap.rotate.ne]) (by simp [h.real,h.swap.real,h.rotate.swap.real])
      with h1 | h2 | h3
    · exact test h h1
    · exact test h.rotate h2
    exact test h.swap.rotate h3
  have := h.big
  have := phi_even11 σ
  omega

theorem all (res : TrioResidue σ τ n a q r t b m) :
    ∃ ρ k l f, TrioProjection σ τ ρ n a q i j u r t b m k l f ∨
      TrioProjection σ τ ρ n a q j i u r t b m k l f :=
  h.first res (by have := h.big' res;omega)

theorem forced (res : TrioResidue σ τ n a q r t b m) :
    m.d u = 1 ∧ ∃ c, BlockingSign σ (a u) c := by
  obtain ⟨_,_,_,_,pr|pr⟩ := h.all res <;> exact ⟨pr.once,_,pr.block⟩

theorem flip (res : TrioResidue σ τ n a q r t b m) : FlipPair σ (a i) (a j) := by
  obtain ⟨_,_,hi⟩ := h.swap.rotate.forced res
  obtain ⟨_,_,hj⟩ := h.rotate.forced res
  exact hi.pair hj h.ne

end TrioPlane

namespace TrioProjection
variable (h : TrioProjection σ τ ρ n a q i j u r t b m k l f)
include h

theorem solo : ∃ z, Solo ρ (a i) z := by
  obtain ⟨z,hz,zi,zj,rest⟩ := h.toTrioPlane.flip h.res
  exact ⟨_,h.kept,h.shift hz (zi.trans zj.symm) (rest _ h.rotate.swap.real h.rotate.ne.symm
    h.swap.rotate.ne.symm),zi,fun p hp ne => rest _ (h.old hp) ne ((h.real_all _).mp hp).2.1⟩

end TrioProjection
end KnuthNet
