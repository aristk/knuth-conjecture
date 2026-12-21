import KnuthConjecture.Network.TrioResidue

set_option autoImplicit false

/-! # Four units before the continuation force a full block -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace TrioPlane
variable (h : TrioPlane σ τ n a q i j u r t b)
include h

theorem residue (side : BlockSide σ τ n a q t p b g)
    (after : AfterGate σ n a g H L) (st : Stage σ n q g H k)
    (earn : Earns n k q (4 + L.length)) (hx : omitNames [q,g.dst] k.X = n.X)
    (hr : k.R ⊆ n.R.erase r) (hd : L = [] → ∀ w ∈ r, w ∈ n.X → k.d w = 1) :
    ∃ m, TrioResidue σ τ n a q r t b m := by
  obtain ⟨m,f,tr⟩ := side.trace after st
  obtain ⟨he,_⟩ := side.price_trace st earn tr
  have mx := tr.inputs.trans hx
  have := h.strict side tr.run (tr.val.trans st.value) mx
  have := List.count_pos_iff.mpr after.used
  have nil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
  have stp := side.stop after st tr (by omega) (by omega) (by omega)
  have run := (st.run.restrict h.face.sub.dom).target (sub_target h.fit.inst h.face.sub)
  have live : Live k.G k.o := by rw [st.program,st.output];exact after.live
  have none : bonus f k.G k.o = 0 := by rw [st.program,st.output];omega
  have transfer {w l} (hw : w ∈ r) (xw : w ∈ n.X) (hu : l ∈ k.U) (eq : f l = some w) : l = w :=
    tr.anchored run.wide (mx.symm ▸ xw) (h.away side hr hw xw) hu eq
  refine ⟨m,⟨p,g,H,f,stp,⟨after.live,?_⟩,?_⟩,mx,by omega,?_,?_,?_,?_⟩
  · intro C hc ne
    rw [nil] at after
    exact (List.mem_cons.mp (after.perm.mem_iff.mp hc)).resolve_left ne
  · intro w hw xw l hl ref eq
    refine transfer hw xw ?_ eq
    apply (List.mem_append.mp (run.chain.cover _ (by rw [st.program,st.output];exact ref))).resolve_right
    intro hit
    rw [st.program] at hit
    obtain ⟨A,ha,e⟩ := mem_ids.mp hit
    exact h.fit.run.chain.sep hl (mem_ids.mpr ⟨_,after.sub ha,e⟩)
  · rw [tr.prog]
    exact run.chain.live_rewrite live tr.action (fun _ ha => Bool.eq_false_iff.mpr fun e =>
      by have := bonus.block ha e k.o;omega) tr.output
  · intro w hw xw
    exact tr.used run live none (mx.symm ▸ xw) (h.away side hr hw xw) (by rw [hd nil _ hw xw];decide)
  · intro w hw xw
    have := tr.count _ (mx.symm ▸ xw) (fun _ e => transfer hw xw e)
    have deg := hd nil _ hw xw
    rw [k.degree (List.mem_append_left _ (mem_omit.mp (hx.symm ▸ xw)).1)] at deg
    omega
  intro w hw xw v hv xv ne
  exact tr.separate run (mx.symm ▸ xw) (mx.symm ▸ xv) (h.away side hr hw xw) (h.away side hr hv xv)
    (h.separate hr hw hv ne)

end TrioPlane
end KnuthNet
