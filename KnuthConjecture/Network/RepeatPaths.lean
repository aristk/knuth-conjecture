import KnuthConjecture.Network.RepeatFace

set_option autoImplicit false

/-! # A direct port needs the other input at the blocked gate -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

namespace RepeatFace
variable (h : RepeatFace σ τ n m k a q g p b f)
include h

theorem signs (l) (hl : l ∈ τ.Re) : τ.sign l = σ.sign l := by
  rw [h.chart] at hl ⊢
  exact primary_sign h.inst h.free h.prim.real h.prim.odd b hl

theorem escape (hm : Mounted τ k a u i j)
    (hr : A ∈ k.G) (hc : A.conj = true) (hi : A.reads i) (hj : A.reads j)
    (ht : t ∈ n.G) (img : t.image f = some A) (hit : t.reads i) :
    g.receives f j := by
  apply Classical.byContradiction
  intro no
  have len : 4 < σ.Re.length := by
    have := h.big
    have := h.span.length
    have := h.read_count
    have := phi_le h.fit.inst
    omega
  obtain ⟨x,y,hx,hy,ek,neq,rest⟩ := h.slice.sensitive h.prim.real h.free hm.direct len h.signs
  have hno := h.unread hm
  have ne := hm.direct.mobile.distinct.2.2
  have unchanged (l) (hl : l ∈ n.X) (he : l ≠ j) : n.v x l = n.v y l := by
    apply (h.reads _ hl).2.agree hx hy
    exact rest _ (h.read_real (List.mem_map_of_mem hl))
      (fun e => hno (List.mem_map.mpr ⟨_,hl,e⟩)) (fun e => he
        (h.reads.injective h.opt h.varies hl (h.old hm.right).1 e))
  have ch := h.trace.unique_route h.fit.run h.prim.input (h.old hm.right).2 (h.inputs ▸ hm.right)
    ((h.degree_eq j hm.right).symm.trans hm.second)
    (fun t ht eq hit => no (h.internal ht eq ▸ hit)) (h.gates ▸ hr) hj hx hy unchanged neq
  obtain ⟨_,_,eq,conj⟩ := Box.of_image img
  rw [← eq] at ch
  obtain ⟨d,hblock⟩ := Box.blocked_value (h.fit.run.sound _ ht) (conj.trans hc) hit
  have ne : n.v x i ≠ d := by
    intro e
    exact ch (hblock.eq ⟨hx,e⟩ ⟨hy,(unchanged _ (h.old hm.left).1 (fun e => ne (congrArg a e))).symm.trans e⟩)
  apply (h.eq.once hm.left hm.direct hm.unread).2 _ hr hi
  rw [Net.port,h.value,← eq]
  apply hblock.restrict
  rintro z ⟨hz,ez⟩
  refine ⟨h.face.sub.dom _ hz,?_⟩
  have e : x (a i) ≠ z (a i) := by
    intro eh
    have hh := (signBit_eq σ (a i)).mpr eh
    rw [ek] at hh
    have ez' : signBit σ z (a i) = triple τ u (a i) (a j) := by
      simpa only [signBit,xorDir,h.signs _ hm.direct.rel.pair.left] using ez
    rw [ez'] at hh
    simp at hh
  have e' : n.v x i ≠ n.v z i := fun e' =>
    e ((h.reads _ (h.old hm.left).1).2.symm.agree hx (h.face.sub.dom _ hz) e')
  exact (Bool.eq_not_of_ne e'.symm).trans (Bool.eq_not_of_ne ne.symm).symm

end RepeatFace
end KnuthNet
