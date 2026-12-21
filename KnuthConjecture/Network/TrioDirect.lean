import KnuthConjecture.Network.SingleReader

set_option autoImplicit false

/-! # An inherited triangle cannot keep both direct readings -/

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

theorem used_aux (hr : r₂ ∈ m.R) (ey : e ∈ m.Y) (_ : e ∈ r₂)
    (out : e ∉ (m.R.erase r₂).flatten) : e ∈ m.P := by
  apply Classical.byContradiction
  intro no
  obtain ⟨p,g,H,f,st,_⟩ := h.res.stop
  have fee : phi11 σ - phi11 τ = 6 := by
    have := h.face.rank
    have := h.face.perm.length_eq
    rw [phi11,phi11,h.inst.noAux,h.face.clean.noAux]
    omega
  have side : BlockSide σ τ n a q t p b g :=
    ⟨st.toAuxFace,st.pack,st.cut,st.face,fee,st.gate,st.conj,st.arg,st.fixedG⟩
  let k := {m with Y := m.Y.erase e,R := m.R.erase r₂}
  have run : Runs τ.Dom (target τ) k := h.res.run.drop_row ey hr out no
  have cost := h.strict side run h.res.value h.res.inputs
  have := h.res.cost
  have := h.res.run.wide _ hr
  have perm := List.perm_cons_erase hr
  have len := perm.flatten.length_eq
  have cnt := perm.length_eq
  have eq := run.price
  have := h.res.run.price
  change k.price + 2 * (m.R.erase r₂).length =
    m.X.length + (m.R.erase r₂).flatten.length + m.G.length at eq
  rw [List.flatten_cons,List.length_append] at len
  rw [List.length_cons] at cnt
  omega

theorem flip (hh : FlipPair ρ c w) (hc : c ∉ [a i,a j,a u]) (hw : w ∉ [a i,a j,a u]) :
    FlipPair τ c w := by
  obtain ⟨z,hz,zc,zw,off⟩ := hh
  obtain ⟨hs,zu⟩ := h.cut.shift.mp hz
  refine ⟨_,hs,zc,zw,?_⟩
  intro v hv ne ne'
  by_cases eq : v = a u
  · rw [eq,zu]
  by_cases ej : v = a j
  · rw [ej,← h.same.shift hz]
    exact off _ h.kept (fun e => hc (by simp [e])) (fun e => hw (by simp [e]))
  exact off _ ((h.real_all _).mpr ⟨hv,ej,eq⟩) ne ne'

theorem lifted (hm : Mounted ρ l a w y₁ y₂) :
    FlipPair τ (a y₁) w ∧ FlipPair τ (a y₂) w :=
  ⟨h.flip hm.direct.left (h.outside hm _ (by simp)) (h.outside hm _ (by simp)),
   h.flip hm.direct.right (h.outside hm _ (by simp)) (h.outside hm _ (by simp))⟩

theorem direct (hm : Mounted ρ l a w y₁ y₂) (hr : Relates τ [w,a y₁,a y₂])
    (hk : g ∈ k.G) (hc : g.conj = true) (gx : g.reads y₁) (gy : g.reads y₂)
    (hg : g ∈ m.G) : False := by
  have hh := h.mount hm
  obtain ⟨p,A,H,F,st,full,_⟩ := h.res.stop
  have ne : y₁ ≠ y₂ := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)
  have read : Mounted τ m a w y₁ y₂ :=
    ⟨(h.trace.marked_off hh.left).1,(h.trace.marked_off hh.right).1,
      ⟨hr,(h.lifted hm).1,(h.lifted hm).2⟩,by rw [h.res.inputs];exact h.unread hm,
      h.mark.recover h.different hh.left hh.right ne hh.first hk gx gy hg
        (fun _ e _ x y => h.used_aux e x y),
      h.mark.recover h.different hh.right hh.left ne.symm hh.second hk gy gx hg
        (fun _ e _ x y => h.used_aux e x y),_,hg,hc,gx,gy⟩
  exact st.no_triple full read (.inr ⟨_,_,_,h.rel,fun _ e h' => h.outside hm _ h' e⟩)
    (fun _ => h.unread hm)

end TrioProjection
end KnuthNet
