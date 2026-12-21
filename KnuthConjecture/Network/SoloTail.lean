import KnuthConjecture.Network.Opened

set_option autoImplicit false

/-! # The remaining network after deleting a private input and its private partner -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

variable {D : Domain} {s : Sig} {r₂ : Row} {B₁ B₂ : Box} {l : Net} {y₁ y₂ : Nat}


structure SoloTail (σ : State145) (n m : Net) (a : Nat → Nat) (q : Nat) (g : Box) : Prop
    extends Equality σ n a where
  input : q ∈ n.X
  run : Runs σ.Dom (target σ) m
  inputs : m.X = g.dst::n.X.erase q
  value : m.v = n.v
  gates : m.G ⊆ n.G
  live : Live m.G m.o
  external : g.dst ∉ m.R.flatten
  fee : m.price + 2 ≤ n.price

theorem Equality.solo_tail (h : Equality σ n a) (hq : q ∈ n.X) (hd : n.d q = 1)
    (hg : g ∈ n.G) (gq : g.reads q) (ge : g.reads e) (hw : PrivateWire n e) :
    ∃ m, SoloTail σ n m a q g := by
  obtain ⟨k,hk,hx,hv,hr,sub,ho,fee⟩ := hw.take h.fit.run hg ge
  have high := hd
  rw [n.degree (List.mem_append_left _ hq)] at high
  have off : q ∉ k.L := by
    intro he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨R,hR,eq⟩ := List.mem_flatten.mp he
      exact (Net.private_reader hq hd hg gq).1 (List.mem_flatten.mpr ⟨_,hr hR,eq⟩)
    have old := (mem_ports.mp he).1
    rw [ho] at old
    apply gone_ref hg gq (by omega : (refs n.G n.o).count q ≤ 1)
    rcases of_ref old with h | ⟨C,hc,cq⟩
    · exact h.symm ▸ answer_ref _ _
    exact (show C.reads q from cq).refs (sub hc) _
  have mem : q ∈ k.X := by simp [hx,hq]
  have no : g.dst ≠ q := fun e => h.fit.run.chain.sep (List.mem_append_left _ hq)
    (mem_ids.mpr ⟨_,hg,e⟩)
  obtain ⟨H,old,run,live,len⟩ := (hk.erase_input mem off).trim
  refine ⟨_,h,hq,run,?_,hv,fun _ e => List.mem_of_mem_erase (sub (old e)),live,?_,?_⟩
  · change k.X.erase q = _
    simp [hx,no]
  · intro hm
    obtain ⟨R,hR,eq⟩ := List.mem_flatten.mp hm
    exact h.fit.run.chain.sep (h.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,hr hR,eq⟩))
      (mem_ids.mpr ⟨_,hg,rfl⟩)
  change H.length ≤ k.G.length at len
  have := List.length_pos_of_mem mem
  simp only [Net.price,Net.gates,List.length_erase_of_mem mem] at fee ⊢
  omega

namespace SoloTail
variable (h : SoloTail σ n m a q g)
include h

theorem head : g.dst ∈ m.X := by simp [h.inputs]

theorem old (hx : i ∈ m.X) (ne : i ≠ g.dst) : i ∈ n.X ∧ i ≠ q :=
  (h.fit.run.lin.inputs.mem_erase_iff.mp
    ((List.mem_cons.mp (h.inputs ▸ hx)).resolve_left ne)).symm

theorem present : 0 < m.d g.dst := by
  apply List.count_pos_iff.mpr
  apply Classical.byContradiction
  intro off
  obtain ⟨k,hk,hx,hv,fee⟩ := h.run.unused h.head off
  have old : k.X ⊆ n.X := by
    intro i hi
    obtain ⟨ne,mem⟩ := h.run.lin.inputs.mem_erase_iff.mp (hx ▸ hi)
    exact (h.old mem ne).1
  have low := h.opt.low _ hk (h.opt.src.inherit (hv.trans h.value) old)
  have := h.fee
  rw [Net.price,Net.price,hx,fee,List.length_erase_of_mem h.head] at low
  unfold Net.price at *
  omega

theorem slice (ctx : MainCase σ n a ∨ Obstructed σ n a) (pr : Primary σ n q (a q) p)
    (hf : Fixed (cut11 σ (input11 (a q)) p b).Dom (n.port g.dst)) :
    ∃ l k f, GateSlice σ (cut11 σ (input11 (a q)) p b) n m l k a q g p b f := by
  let τ := cut11 σ (input11 (a q)) p b
  have free := ctx.elim MainCase.free Obstructed.free
  have below := ctx.elim MainCase.below Obstructed.below
  have large : 18 ≤ phi11 σ := ctx.elim (fun h => by have := h.big;omega) Obstructed.big
  have cut : IsolatedCut σ τ (a q) (xor (σ.sign (a q)) b) :=
    (isolated_of_free free pr.real).primary h.inst pr.real (by omega) pr.pivot pr.odd b
  have face : Face σ τ (input11 (a q)) b :=
    Face.cut h.inst free (coordinateEvaluation_boolLinear _) pr.pivot pr.odd cut.clean
  have := cut.price
  have := cut.rank
  have nc := nonconstant cut.clean (by omega)
  have no := nonconstant h.inst (by omega)
  have run := (h.run.restrict face.sub.dom).target (sub_target h.fit.inst face.sub)
  have width (R) (hr : R ∈ m.R) : omitNames [g.dst] R = R :=
    List.filter_eq_self.mpr fun i hi => by
      have ne : i ≠ g.dst := fun e => h.external (List.mem_flatten.mpr ⟨_,hr,e ▸ hi⟩)
      simp [ne]
  obtain ⟨l,f,tr⟩ := run.trace_inputs h.live nc (M := [g.dst]) (by simp [h.head])
    (by simp) (by simpa [Net.port,h.value] using hf)
    (by intro r hr;rw [width _ hr];exact Nat.le_trans (by decide) (h.run.wide _ hr))
  have before (i) (hi : i ∈ l.X) : (i ∈ n.X ∧ i ≠ q) ∧ i ≠ g.dst := by
    obtain ⟨mem,ne⟩ := mem_omit.mp (tr.inputs ▸ hi)
    have nd : i ≠ g.dst := by simpa using ne
    exact ⟨h.old mem nd,nd⟩
  have read : Reads τ l a := by
    intro i hi
    obtain ⟨⟨hi,ne⟩,_⟩ := before i hi
    rw [Net.port,tr.val,h.value]
    exact ⟨cut.clean.normal.realSub _ ((cut.real _).mpr ⟨h.read_real (List.mem_map_of_mem hi),
      fun e => ne (h.reads.injective h.opt no hi pr.input e)⟩),
      (h.reads _ hi).2.restrict face.sub.dom⟩
  have hp := tr.price
  simp at hp
  have := h.present
  have := h.price
  have := h.fee
  have fit := read.fit face.sub.inst tr.run
  have due (t) (ht : Fit τ t) : phi11 τ ≤ (t.price : Int) + 6 := by
    rcases ctx with main|ob
    · have := main.big
      exact h.lowerIH.large ht (by omega) (by omega)
    exact ob.due cut ht
  have price := due _ fit
  have opt := fit.opt_of_low nc (fun t ht => by have := due _ ht;omega)
  obtain ⟨k,hk,hb,pk,vk,_,gl⟩ := opt.tidy_track nc tr.run.holds
  have hx := gl.inputs
  have he : FaceNet τ k a := ⟨cut.clean,by omega,hk,hb,by
    intro i hi;rw [Net.port,vk];exact read _ (hx ▸ hi),
    below.earlier (by omega),by
      rcases ctx with main|ob
      · have := main.big;exact .inl (by omega)
      exact ob.range_after cut⟩
  have long : 4 < σ.Re.length := by
    rcases ctx with main|ob
    case inr => exact ob.long
    have := main.six
    have : σ.Fp.length ≤ σ.Re.length := Nat.le_trans h.span.length h.read_count
    omega
  exact ⟨_,_,_,h.toEquality,free,long,pr,rfl,cut,face,h.run,h.head,h.external,fun _ e => h.gates e,
    h.value,fun _ e => ⟨(before _ (hx ▸ e)).1.1,(before _ (hx ▸ e)).2⟩,
    by omega,tr,by omega,he,hx,gl.gates,vk.trans tr.val,fun _ e => gl.degree (List.mem_append_left _ e)⟩

end SoloTail
end KnuthNet
