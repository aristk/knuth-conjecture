import KnuthConjecture.Network.SetRow

set_option autoImplicit false

/-! # From an affine identity to a branching ternary equation -/

namespace KnuthNet

open KnuthMatrix KnuthChart

variable {σ τ ρ : State145} {n m : Net} {a : Nat → Nat} {q i j p : Nat}
    {l t : Sig} {b d : Bool} {g : Box} {I J R : Rows} {r : Row}

open KnuthEquality RowPair
variable {k z : Net} {f : Wiring} {u x y : Nat} {W : List Nat}

/-- A branching auxiliary whose value happens to be the sum of two
    primary signals. No condition on its defining rows is imposed. -/
structure FunctionalPair (σ : State145) (n : Net) (a : Nat → Nat) (q i j : Nat) : Prop
    extends MainCase σ n a where
  aux : q ∈ n.Y
  branch : 3 ≤ n.d q
  left : i ∈ n.X
  right : j ∈ n.X
  ne : i ≠ j
  signal : Same σ.Dom (n.port q) (fun v => xor (n.v v i) (n.v v j))

namespace FunctionalPair
variable (h : FunctionalPair σ n a q i j)
include h

theorem explicit (pack : Packed n) :
    ∃ m p, BranchRow σ m a q i j [q,i,j] p ∧ Packed m ∧ m.G = n.G := by
  obtain ⟨I,J,hs⟩ := h.fit.run.support h.aux
  obtain ⟨r,hr,_⟩ := List.mem_flatten.mp (hs.iso.mem h.aux)
  obtain ⟨k,run,hx,hv,hg,he,hu,hp,hy,hd,_,mem⟩ :=
    (hs.pivot h.fit.run hr).install h.fit.run h.basic h.left h.right h.signal
  obtain ⟨m,hm,_,gl⟩ := h.redesign run hx hv hg he hp
  have mx := gl.inputs.trans hx
  have mg := gl.gates.trans hg
  have hi : i ∈ m.X := mx.symm ▸ h.left
  have hj : j ∈ m.X := mx.symm ▸ h.right
  have old := h.branch
  have hq : q ∈ m.Y := gl.keep _ hy (by omega)
  have uq : q ∈ m.U := List.mem_append_right _ hq
  have ui : i ∈ m.U := List.mem_append_left _ hi
  have uj : j ∈ m.U := List.mem_append_left _ hj
  have row := gl.retained _ mem (by simp [uq,ui,uj])
  obtain ⟨s,hs,turn⟩ := hm.fit.run.row_pivot row
  have eq : s = q := by
    simp at hs
    rcases hs with e | e | e
    · exact e
    · exact (hm.fit.run.lin.out turn.aux (e.symm ▸ hi)).elim
    exact (hm.fit.run.lin.out turn.aux (e.symm ▸ hj)).elim
  subst s
  obtain ⟨p,hp,hn⟩ := hm.fit.inst.distinct _ (hm.reads _ hi).1 _ (hm.reads _ hj).1
    (fun e => h.ne (hm.reads.injective hm.opt (nonconstant hm.inst (by have := hm.big;omega)) hi hj e))
  refine ⟨m,p,⟨⟨hm,turn,hi,hj,.refl _,hp,hn⟩,by rw [gl.degree uq];omega⟩,?_,mg⟩
  exact fun g h e d => pack _ (mg ▸ h) (hu.mem_iff.mp (gl.sub e)) (hu.mem_iff.mp (gl.sub d))

theorem realize :
    ∃ m p, BranchRow σ m a q i j [q,i,j] p ∧ Packed m ∧
      ∀ g, g.conj = true → (g ∈ m.G ↔ g ∈ n.G) := by
  obtain ⟨k,hk,hp,hx,_,ha,hv,keep⟩ := h.pack_keep
  obtain ⟨hy,hd⟩ := keep _ h.aux h.branch
  have same : FunctionalPair σ k a q i j :=
    ⟨hk,hy,by rw [hd];exact h.branch,hx.symm ▸ h.left,hx.symm ▸ h.right,h.ne,
      by rw [Net.port,hv];exact h.signal⟩
  obtain ⟨m,p,hm,pack,mg⟩ := same.explicit hp
  exact ⟨_,_,hm,pack,fun g e => by rw [mg];exact ha.mem e⟩

theorem no_double {T : Box} (ht : TwoReaders n q g T) : False := by
  obtain ⟨_,_,hr,_,he⟩ := h.realize
  exact hr.no_double (g := g) (T := T) ⟨(he g ht.conj).mpr ht.gate,ht.conj,ht.arg,
    (he T ht.and₂).mpr ht.other,ht.and₂,ht.next,ht.ne⟩

end FunctionalPair

#print axioms FunctionalPair.no_double
end KnuthNet
