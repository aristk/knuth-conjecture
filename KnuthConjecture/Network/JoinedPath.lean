import KnuthConjecture.Network.JoinedFace

set_option autoImplicit false

/-! # Tracing the other input of a projected AND through a private pair -/

namespace KnuthNet
open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ η : State145} {n m k : Net} {a : Nat → Nat} {q p i j u x y r : Nat}
  {g t A B : Box} {f : Wiring} {b d : Bool} {v z : Bits} {W : List Nat}

variable {c e s : Nat} {C E : Box} {l : Net}
namespace GateSlice
variable (h : GateSlice σ τ n m l k a q g p b f)
include h

theorem unique (he : e ∈ m.U ++ ids m.G) (ef : f e = some i) (ne : e ≠ i)
    (hy : y ∈ m.U ++ ids m.G) (yf : f y = some j) (ny : y ≠ j) : i = j := by
  obtain ⟨C,hc,rfl,cg⟩ := h.passed he ef ne
  obtain ⟨B,hb,rfl,bg⟩ := h.passed hy yf ny
  rw [(Net.private_reader h.input h.one hc cg).2.only _ hb bg] at yf
  exact Option.some.inj (ef.symm.trans yf)

theorem channel (hm : Mounted τ k a u i j) (ha : A ∈ k.G) (aj : A.reads j)
    (ht : t ∈ m.G) (im : t.image f = some A) (ty : t.reads y) (yf : f y = some j)
    (hv : σ.Dom v) (hz : σ.Dom z)
    (old : ∀ l ∈ m.X, l ≠ j → l ≠ g.dst → m.v v l = m.v z l)
    (extra : y = j → m.v v g.dst = m.v z g.dst)
    (same : m.v v t.dst = m.v z t.dst) : target σ v = target σ z := by
  let P l := f l = some j ∨ l = g.dst ∧ y ≠ j
  have ident : f j = some j := h.trace.identity _ (h.inputs ▸ hm.right)
  obtain ⟨abs,only⟩ := Net.private_reader (h.inputs ▸ hm.right : j ∈ l.X)
    ((h.degree_eq _ hm.right).symm.trans hm.second) (h.gates ▸ ha) aj
  have no (R) (hr : R ∈ m.R) : g.dst ∉ R :=
    fun e => h.external (List.mem_flatten.mpr ⟨_,hr,e⟩)
  apply h.run.observe P
  · intro R hr l hl pl
    rcases pl with fj | ⟨rfl,_⟩
    · obtain ⟨z,hz,he⟩ := h.trace.reduction
      have hh := he l (h.run.lin.rows _ (List.mem_flatten.mpr ⟨_,hr,hl⟩))
        (fun e => no R hr ((List.mem_singleton.mp e) ▸ hl))
      have ew : omitNames [g.dst] R = R := List.filter_eq_self.mpr fun i hi => by
        simp [show i ≠ g.dst from fun e => no R hr (e ▸ hi)]
      have mem : R ∈ m.R.map (omitNames [g.dst]) := ew ▸ List.mem_map_of_mem hr
      have keep : R ∈ (m.R.map (omitNames [g.dst])).filter (fun r : Row => decide (3 ≤ r.length)) :=
        List.mem_filter.mpr ⟨mem,decide_eq_true (h.run.wide _ hr)⟩
      exact (abs (List.mem_flatten.mpr ⟨_,hz.shape.mem_iff.mpr (List.mem_map_of_mem keep),
        List.mem_map.mpr ⟨_,hl,Option.some.inj (hh.symm.trans fj)⟩⟩)).elim
    exact (no R hr hl).elim
  · exact hv
  · exact hz
  · intro l hl np
    by_cases e : l = g.dst
    · subst l
      exact extra (Classical.byContradiction fun ne => np (.inr ⟨rfl,ne⟩))
    exact old _ hl (fun e => np (.inl (e ▸ ident))) e
  · intro C hc nc l cl pl
    rcases pl with fj | ⟨rfl,ne⟩
    · by_cases cg : C.reads g.dst
      · have step := h.trace.action _ hc
        have ng : f C.dst ≠ none := fun ef => h.run.chain.sep (List.mem_append_left _ h.input)
          (mem_ids.mpr ⟨_,hc,h.unmarked (List.mem_append_right _ (mem_ids.mpr ⟨_,hc,rfl⟩)) ef⟩)
        apply False.elim
        apply nc
        left
        rcases Box.inputs cl cg (by intro e;rw [e,h.mark] at fj;contradiction) with ⟨a,b⟩ | ⟨a,b⟩ <;>
          simp only [Box.step,a,b,fj,h.mark] at step <;> exact step.resolve_right ng
      obtain ⟨a,b,ea,eb,mem⟩ := h.trace.image h.run.chain h.diff h.zero hc cg
      have im' : C.image f = some {C with a := a,b := b} := by simp [Box.image,ea,eb]
      have eq := only.only _ mem (Box.reads.push im' cl fj)
      have ct := h.run.chain.same_box hc ht ((congrArg Box.dst eq).trans (Box.of_image im).2.2.1.symm)
      exact ct ▸ same
    obtain ⟨B,hb,by',bg⟩ := h.passed (h.run.chain.cover _ (ty.refs ht _)) yf ne
    rw [(Net.private_reader h.input h.one hb bg).2.only _ hc cl,by'] at nc
    exact (nc (.inl yf)).elim
  rintro (fj | ⟨e,ne⟩)
  · rw [h.trace.output] at fj
    exact only.out (Option.some.inj fj.symm)
  obtain ⟨B,hb,_,bg⟩ := h.passed (h.run.chain.cover _ (ty.refs ht _)) yf ne
  exact (Net.private_reader h.input h.one hb bg).2.out e.symm

end GateSlice
end KnuthNet
