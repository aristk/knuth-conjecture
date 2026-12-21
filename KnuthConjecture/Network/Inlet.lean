import KnuthConjecture.Network.StopFlow

set_option autoImplicit false

/-! # The two possible sources of a correction at a projected primary -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


namespace Inlet
variable (h : Inlet σ τ n a q t p b g H m f u i j A B e)
include h

theorem ag : A ∈ n.G := h.subG h.old

theorem andA : A.conj = true := (Box.of_image h.image).2.2.2.trans h.andB

theorem bi : B.reads i := Box.reads.push h.image h.ae h.ei

theorem left : i ∈ n.X := h.inputs h.mounted.left

theorem right : j ∈ n.X := h.inputs h.mounted.right

theorem ne : i ≠ j := fun eq => h.mounted.direct.mobile.distinct.2.2 (congrArg a eq)

theorem reader : i ∉ m.R.flatten ∧ Sole m.G m.o i B :=
  Net.private_reader h.mounted.left h.mounted.first h.new h.bi

theorem no_out : f n.o ≠ some i := fun hi =>
  h.reader.2.out (Option.some.inj (hi.symm.trans h.out))

theorem through (hc : C ∈ H) (ne : C ≠ A) (hr : C.reads w) (wi : f w = some i) :
    f C.dst = some i ∧ (C.reads q ∨ C.reads g.dst) := by
  have st := h.action _ hc
  have on := h.kept _ hc
  have hit : C.receives f i := hr.elim (fun h => .inl (h ▸ wi)) (fun h => .inr (h ▸ wi))
  have hi : f C.dst = some i := by
    unfold Box.receives at hit
    cases ea : f C.a <;> cases eb : f C.b <;> simp only [Box.step,ea,eb] at st hit
    · contradiction
    · exact (st.resolve_right on).trans (hit.resolve_left (by simp))
    · exact (st.resolve_right on).trans (hit.resolve_right (by simp))
    rename_i c d
    have mem : {C with a := c, b := d} ∈ m.G := by
      rw [h.prog]
      exact List.mem_filterMap.mpr ⟨_,hc,by simp [Box.image,ea,eb]⟩
    have same := h.reader.2.only _ mem (hit.imp (fun e => (Option.some.inj e).symm)
      (fun e => (Option.some.inj e).symm))
    exact (ne (h.chain.same_box hc h.old ((congrArg Box.dst same).trans
      (Box.of_image h.image).2.2.1.symm))).elim
  refine ⟨hi,(h.step hc ?_).1⟩
  intro eq
  exact h.fit.run.chain.sep (List.mem_append_left _ h.left)
    (mem_ids.mpr ⟨_,h.subG hc,Option.some.inj (eq.symm.trans hi)⟩)

theorem initial (hr : w ∈ refs H n.o) (wi : f w = some i) (hw : w ∈ n.U) (ne : w ≠ i) :
    Adjustable σ n q w := by
  have ht := h.mounted.direct.rel
  rw [h.cut] at ht
  have hf := h.face.toFace
  rw [h.cut] at hf
  have mem : w ∈ refs n.G n.o := by
    rcases of_ref hr with e | ⟨T,ht,tw⟩
    · exact e.symm ▸ answer_ref _ _
    exact (show T.reads w from tw).refs (h.subG ht) _
  obtain ⟨he,hp,eq⟩ := h.arm_port hf ht hw h.left ne
    (h.cut ▸ h.routed _ hr _ wi) (mem_ports.mpr ⟨mem,hw⟩) h.pack
  exact ⟨he,hp,_,h.left,eq⟩

theorem source (hr : w ∈ refs H n.o) (wi : f w = some i) :
    w = i ∨ Adjustable σ n q w ∨ ∃ C ∈ H, C.dst = w ∧ (C.reads q ∨ C.reads g.dst) := by
  by_cases ne : w = i
  · exact .inl ne
  exact .inr ((h.path h.mounted.left hr wi).imp_left fun hu => h.initial hr wi hu ne)

theorem private_after (hc : C ∈ H) (cg : C.reads g.dst) (ce : C.dst = e)
    (no : ¬Spare σ n q H f i) : PrivateWire n e := by
  subst e
  have sole : Sole n.G n.o C.dst A := by
    refine ⟨fun eq => h.no_out (eq ▸ h.ei),?_⟩
    intro T ht tc
    apply Classical.byContradiction
    intro ne
    have hh := h.after hc cg ht tc
    obtain ⟨ti,tq | tg⟩ := h.through hh ne tc h.ei
    · exact no (.inr ⟨_,hh,tq,ti⟩)
    exact h.chain.no_loop hc (((h.sole hc cg).only _ ht tg) ▸ tc)
  exact .inr ⟨mem_ids.mpr ⟨_,h.subG hc,rfl⟩,sole.bound h.fit.run.chain h.ag
    (h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ h.ag)⟩

theorem ordinary (no : ¬Spare σ n q H f i) (ne : e ≠ i) :
    ∃ C ∈ H, C.dst = e ∧ C.reads g.dst ∧ PrivateWire n e := by
  rcases h.source (h.ae.refs h.old _) h.ei with eq | he | ⟨C,hc,ce,cq | cg⟩
  · exact (ne eq).elim
  · exact (no (.inl ⟨e,he,h.ei⟩)).elim
  · exact (no (.inr ⟨_,hc,cq,ce ▸ h.ei⟩)).elim
  exact ⟨C,hc,ce,cg,h.private_after hc cg ce no⟩

end Inlet
end KnuthNet
