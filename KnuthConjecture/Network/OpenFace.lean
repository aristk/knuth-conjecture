import KnuthConjecture.Network.ArmTest

set_option autoImplicit false

/-! # The transmitting side of a colliding auxiliary -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}


structure OpenFace (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (m : Net) (d : Nat → Nat) (f : Wiring) : Prop
    extends Shadow σ τ n a m d f where
  aux : AuxFace σ n a q t p
  cut : τ = cut11 σ t p b
  face : Face σ τ t b
  zero : bonus f n.G n.o = 0
  marks : ∀ i ∈ n.P, f i = none → Fixed τ.Dom (n.port i)
  clear : ∀ z, Shift τ z → ClearAt σ τ n f z

namespace OpenFace
variable (h : OpenFace σ τ n a q t p b m d f)
include h

theorem unique (he : e ∈ n.P ++ ids n.G) (ef : f e = none) : e = q := by
  have init (l) (hl : l ∈ n.P) (em : f l = none) : l = q :=
    h.aux.constant_port (mem_ports.mp hl).2 (h.cut ▸ h.marks l hl em)
  rcases List.mem_append.mp he with hi | hg
  · exact init e hi ef
  exact (h.fit.run.chain.on_ports.no_mark h.action
    (h.opt.different (nonconstant h.inst (by have := h.big;omega))) (fun _ hg =>
      Bool.eq_false_iff.mpr fun e => by have := bonus.block (G := n.G) hg e n.o;have := h.zero;omega) init e hg ef).elim

theorem internal (hi : i ∈ m.X) (he : e ∈ ids n.G) (ef : f e = some i) :
    ∃ B ∈ n.G, B.dst = e ∧ B.reads q := by
  obtain ⟨B,hb,rfl⟩ := mem_ids.mp he
  refine ⟨B,hb,rfl,?_⟩
  have ne : B.dst ≠ i := fun e => h.fit.run.chain.sep (List.mem_append_left _ (h.inputs hi))
    (mem_ids.mpr ⟨_,hb,e⟩)
  have st := h.action _ hb
  by_cases a : f B.a = none
  · exact .inl (h.unique (h.fit.run.chain.on_ports.cover _
      ((show B.reads B.a from .inl rfl).refs hb _)) a).symm
  by_cases b : f B.b = none
  · exact .inr (h.unique (h.fit.run.chain.on_ports.cover _
      ((show B.reads B.b from .inr rfl).refs hb _)) b).symm
  cases ea : f B.a <;> cases eb : f B.b <;> simp [Box.step,ea,eb,ef,ne.symm] at a b st

theorem shifted (sum : Colliding σ n q) (aq : AndInput n q) (hm : Mounted τ m d u i j)
    (hk : IndependentSign σ (ExteriorShift σ τ n f [u,d i,d j]) w)
    (ha : A ∈ m.G) (aj : A.reads j) (hg : g ∈ n.G) (hc : g.conj = true)
    (im : g.image f = some A) (ge : g.reads e) (ei : f e = some i) :
    ∃ B ∈ n.G, B.dst = e ∧ B.reads q := by
  have operand := h.fit.run.chain.on_ports.cover _ (ge.refs hg _)
  rcases List.mem_append.mp operand with hx | hx
  · have hi := h.inputs hm.left
    have name : a i = d i := h.face.singleton (hm.direct.rel.perm (.swap _ _ _))
      (h.read_real (List.mem_map_of_mem hi)) (h.label _ hm.left)
    have rel := hm.direct.rel
    rw [← name] at rel
    have eq := h.aux.no_arm (b := b) (h.cut ▸ h.face) sum aq (h.cut ▸ rel)
      (mem_ports.mp hx).2 hi (h.cut ▸ h.routed _ operand _ ei) ⟨_,hg,hc,ge⟩
    exact (h.no_direct h.face hm h.clear hk hg hc ha im aj ge (by
      rw [eq,← name];exact (h.reads _ hi).2)).elim
  exact h.internal hm.left hx ei

theorem apart (sum : Colliding σ n q) (aq : AndInput n q) (hm : Mounted τ m d u i j)
    (hk : IndependentSign σ (ExteriorShift σ τ n f [u,d i,d j]) w) : False := by
  obtain ⟨A,ha,hc,ai,aj⟩ := hm.shared
  obtain ⟨g,hg,im⟩ := List.mem_filterMap.mp (h.prog ▸ ha : A ∈ rewrite f n.G)
  have hc' := (Box.of_image im).2.2.2.trans hc
  obtain ⟨e,ge,ei⟩ := Box.reads.preimage im ai
  obtain ⟨c,gc,cj⟩ := Box.reads.preimage im aj
  obtain ⟨B,hb,be,bq⟩ := h.shifted sum aq hm hk ha aj hg hc' im ge ei
  obtain ⟨C,ht,cc,cq⟩ := h.shifted sum aq hm.swap hk.flip ha ai hg hc' im gc cj
  have ne : B ≠ C := by
    rintro rfl
    have eq := Option.some.inj (ei.symm.trans ((be.symm.trans cc).symm ▸ cj))
    exact hm.direct.mobile.distinct.2.2 (congrArg d eq)
  obtain ⟨_,pe⟩ := h.private_sum h.aux.aux aq sum
  exact (Net.two_uses hb bq ht cq ne (List.mem_append_right _ h.aux.aux)
    (Nat.le_of_eq pe.degree)).1 (h.fit.run.lin.square.det.mem pe.aux)

theorem balanced (cmp : KnuthChart.Comparison σ τ e c p b)
    (fee : phi11 τ = (m.price : Int) + 6) (sum : Colliding σ n q) (aq : AndInput n q) :
    Balanced σ := by
  have hp := cmp.price
  have := h.big
  have := cmp.rank
  have hd : τ.Fp.length < σ.Fp.length := by omega
  have free : TriangleFree τ := by
    apply Classical.byContradiction
    intro ht
    obtain ⟨_,_,_,hr⟩ := exists_triple h.clean ht
    obtain ⟨u,i,j,hm,_⟩ := h.location fee hd (.inl (by omega)) ht _
      (hr.real _ List.mem_cons_self) hr.not_isolated
    have len : 5 ≤ τ.Re.length := by
      have := cmp.length
      have : σ.Fp.length ≤ σ.Re.length := Nat.le_trans h.span.length h.read_count
      have hh := h.big
      rw [phi11,h.inst.noAux] at hh
      omega
    obtain ⟨w,hw,ins⟩ : ∃ w ∈ τ.Re, w ∉ [e,u,d i,d j] := by
      apply Classical.byContradiction
      intro hn
      have sub : τ.Re ⊆ [e,u,d i,d j] := fun _ h => Classical.byContradiction (fun g => hn ⟨_,h,g⟩)
      have := nodup_length_le145 _ _ h.clean.normal.Renodup sub
      simp only [List.length_cons,List.length_nil] at this
      omega
    have single : SingleSign σ τ w := by
      intro l hl he
      by_cases ne : l = c
      · have eq := (cmp.same.trans (ne ▸ he)).name cmp.sub.inst
          (cmp.clean.normal.realSub _ cmp.kept) (cmp.clean.normal.realSub _ hw)
        exact (ins (by simp [eq])).elim
      exact he.name cmp.sub.inst (cmp.clean.normal.realSub _ ((cmp.real _).mpr ⟨hl,ne⟩))
        (cmp.clean.normal.realSub _ hw)
    exact h.apart sum aq hm (h.outside_sign cmp.sub (fun _ => cmp.old _) h.clear
      hm.direct hw single (fun e => ins (List.mem_cons_of_mem _ e)))
  apply cmp.balanced.mp
  apply Classical.byContradiction
  intro hn
  have := h.below.sharp τ h.clean hd (by omega) free hn _ (h.optimal.fit cmp.sub.inst)
  omega

end OpenFace
end KnuthNet
