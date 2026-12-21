import KnuthConjecture.Network.BlockStage

set_option autoImplicit false

/-! # Charging a blocking continuation after the pivot -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


theorem Stage.trace (hs : Sub σ τ) (hp : 10 < phi11 τ) (after : AfterGate σ n a g H L) (st : Stage σ n q g H k)
    (hq : q ∈ n.Y) (hfix : Fixed τ.Dom (n.port q)) (hg : Fixed τ.Dom (n.port g.dst)) :
    ∃ m f, InputTrace τ.Dom (target τ) k m [q,g.dst] f := by
  have run := (st.run.restrict hs.dom).target (sub_target after.fit.inst hs)
  have live : Live k.G k.o := by rw [st.program,st.output];exact after.live
  have ne : q ≠ g.dst := fun e => after.fit.run.chain.sep (List.mem_append_right _ hq)
    (mem_ids.mpr ⟨_,after.gate,e.symm⟩)
  refine run.trace_inputs live (varies_large hs.inst hp)
    st.inputs (by simp [ne]) ?_ st.wide
  intro l hl
  rw [Net.port,st.value]
  rcases List.mem_cons.mp hl with rfl | hl
  · exact hfix
  rw [List.mem_singleton.mp hl];exact hg

theorem MainCase.stage_price (h : MainCase σ n a) (hs : Sub σ τ) (hp : 16 ≤ phi11 τ)
    (hd : τ.Fp.length < σ.Fp.length) {d : Nat} (st : Stage σ n q g H k)
    (earn : Earns n k q d) (tr : InputTrace τ.Dom (target τ) k m [q,g.dst] f) :
    m.price + d + (refs H n.o).count g.dst + bonus f H n.o ≤ n.price ∧
      (n.price : Int) ≤ m.price + (phi11 σ - phi11 τ) := by
  have he := tr.price
  simp only [st.program,st.output,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,Nat.add_zero] at he
  rw [k.degree (List.mem_append_left _ (st.inputs (by simp : g.dst ∈ [q,g.dst]))),
    st.program,st.output] at he
  have fit : Fit τ m := by
    refine ⟨hs.inst,tr.run,?_⟩
    rw [tr.val,st.value]
    exact (h.fit.sub hs).atoms.subset (by rw [tr.inputs];exact st.rest)
  have := h.lowerIH.large fit (by omega) hd
  have := h.price
  unfold Earns at earn
  constructor <;> omega

namespace BlockSide
variable (h : BlockSide σ τ n a q t p b g)
include h

theorem large' : 16 ≤ phi11 τ := by have := h.fee;have := h.big;omega

theorem distinct : q ≠ g.dst := fun e => h.fit.run.chain.sep (List.mem_append_right _ h.aux)
  (mem_ids.mpr ⟨_,h.gate,e.symm⟩)

theorem trace (after : AfterGate σ n a g H L) (st : Stage σ n q g H k) :
    ∃ m f, InputTrace τ.Dom (target τ) k m [q,g.dst] f := by
  exact st.trace h.face.sub (by have := h.large';omega) after h.aux
    (by rw [h.cut];exact h.fixed b) h.fixedG

theorem price_trace {d : Nat} (st : Stage σ n q g H k)
    (earn : Earns n k q d) (tr : InputTrace τ.Dom (target τ) k m [q,g.dst] f) :
    m.price + d + (refs H n.o).count g.dst + bonus f H n.o ≤ n.price ∧
      n.price ≤ m.price + 6 := by
  obtain ⟨le,low⟩ := h.stage_price h.face.sub h.large' (by have := h.face.rank;omega) st earn tr
  exact ⟨le,by have := h.fee;omega⟩

theorem stop (after : AfterGate σ n a g H L) (st : Stage σ n q g H k)
    (tr : InputTrace τ.Dom (target τ) k m [q,g.dst] f)
    (hl : L.length ≤ 1) (once : (refs H n.o).count g.dst ≤ 1)
    (hz : bonus f H n.o = 0) : Stop σ τ n a q t p b g H m f := by
  have single : (refs n.G n.o).count g.dst ≤ 1 := by rw [after.count hl];exact once
  have act : Action f H := st.program ▸ tr.action
  have chain : Chain k.U H n.o := by rw [← st.program,← st.output];exact st.run.chain
  have keep (l) (hr : l ∈ refs H n.o) (hu : l ∈ n.U) : l ∈ k.U := by
    apply (List.mem_append.mp (chain.cover _ hr)).resolve_right
    intro he
    obtain ⟨C,hc,ce⟩ := mem_ids.mp he
    exact h.fit.run.chain.sep hu (mem_ids.mpr ⟨_,after.sub hc,ce⟩)
  have apart : Apart [q,g.dst] H := by
    intro C hc ca cb
    have ne := h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ (after.sub hc)
    have no := h.opt.no_shared h.gate (after.sub hc) h.arg single
    simp at ca cb
    rcases ca with eq | eq <;> rcases cb with e | e
    · exact ne (eq.trans e.symm)
    · exact no (.inr e.symm) (.inl eq.symm)
    · exact no (.inl eq.symm) (.inr e.symm)
    exact ne (eq.trans e.symm)
  have kept := chain.no_internal act apart (fun _ e => (tr.marks _ e).mp) hz
  refine ⟨h.toAuxFace,h.pack,h.cut,h.face,h.gate,h.conj,h.arg,h.fixedG,single,after.sub,
    after.gone,fun _ e => after.earlier hl e,after.chain,tr.run,by rw [tr.inputs];exact st.rest,
    tr.val.trans st.value,by rw [tr.prog,st.program],by rw [← st.output];exact tr.output,act,?_,
    (tr.marks _ (List.mem_append_left _ (st.inputs (by simp : g.dst ∈ [q,g.dst])))).mpr (by simp),
    fun _ e => kept _ (mem_ids.mpr ⟨_,e,rfl⟩),?_,?_⟩
  · intro l hr hm
    rcases List.mem_append.mp (chain.cover _ hr) with hu | hg
    · simpa using (tr.marks l hu).mp hm
    exact (kept _ hg hm).elim
  · intro l hl
    obtain ⟨hr,hu⟩ := mem_ports.mp hl
    exact tr.arrives _ (keep _ hr hu)
  intro l hr i eq
  have hf := tr.faithful l (by rw [st.program];exact chain.cover _ hr)
  rw [st.value,eq] at hf
  exact hf

end BlockSide
end KnuthNet
