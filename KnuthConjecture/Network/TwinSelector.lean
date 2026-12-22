import KnuthConjecture.Network.TwinControl

set_option autoImplicit false

/-! # An unshifted selector cannot feed both conjunctions -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

namespace TwinPivot
variable {f : Wiring} {g A B : Box} {u w : Nat}
variable {c e d l : Nat} {s : Row}
variable (h : TwinPivot σ n a q t p r m k f)
include h


theorem unique_control {J : Box} (pack : Packed n) (hc : c ∈ k.Y)
    (hi : i ∈ k.X) (hj : j ∈ k.X) (ne : i ≠ j)
    (hg : g ∈ n.G) (gc : g.conj = true) (ge : g.reads e) (ef : f e = some c)
    (val : Same σ.Dom (n.port e) (fun v => xor (n.v v i) (n.v v j)))
    (hJ : J ∈ n.G) (jc : J.conj = true) (jd : J.reads d) (df : f d = some c) : g = J := by
  obtain ⟨aux,eq,els⟩ := h.pre_aux pack hc (ge.refs hg _) ef
  have no (L) (hl : L ∈ n.R) (el : e ∈ L) (ql : q ∈ L) : False :=
    (show ControlLink σ n a q e i j from ⟨h.toMainCase,aux,h.aux,eq,⟨L,hl,el,ql⟩,
      ⟨_,hg,gc,ge⟩,(h.mem hi).1,(h.mem hj).1,ne,val⟩).impossible
  rcases els with rfl | ⟨L,hl,pl⟩
  · rcases (h.pre_aux pack hc (jd.refs hJ _) df).2.2 with rfl | ⟨L,hl,pl⟩
    · exact Classical.byContradiction fun diff => h.no_double_at aux (h.mem hi).1
        (h.mem hj).1 ne val ⟨hg,gc,ge,hJ,jc,jd,diff⟩
    exact (no L hl (pl.mem_iff.mpr (by simp)) (pl.mem_iff.mpr (by simp))).elim
  exact (no L hl (pl.mem_iff.mpr (by simp)) (pl.mem_iff.mpr (by simp))).elim

theorem paired_gate (pack : Packed n) : ¬SeparateAnd k := by
  intro sep
  obtain ⟨v,i,j,l,c,A,B,hs⟩ := (h.obstruction pack false).visible_selector sep (h.exposed pack)
  have hc := (h.row_mixer pack hs.input hs.left hs.qi hs.mixer (hs.not_aux sep)).1
  obtain ⟨g,hg,im⟩ := h.origin hs.gate
  obtain ⟨x,gx,ex⟩ := Box.reads.preimage im hs.arg
  obtain ⟨e,ge,ef⟩ := Box.reads.preimage im hs.control
  have gc := (Box.of_image im).2.2.2.trans hs.first
  obtain ⟨_,hd,_,_,ph⟩ := h.input_phase pack hg gc gx hs.input ex
  obtain rfl := hd (by rw [hs.twice];decide)
  obtain ⟨s,vj⟩ := h.control_phase pack hc hs.input hs.left hs.linear (ge.refs hg _) ef
  have bits := (h.signed hs.input).xor (h.signed hs.left)
  obtain ⟨a₁,b₁,jg⟩ := h.and_code hg im hs.first gx ge ex ef hs.xq.symm ph
    (vj.trans ((Same.refl _ _).xor bits))
  obtain ⟨J,hJ,im'⟩ := h.origin hs.other
  obtain ⟨z,jz,lz⟩ := Box.reads.preimage im' hs.partner
  obtain ⟨d,jd,df⟩ := Box.reads.preimage im' hs.test
  have jc := (Box.of_image im').2.2.2.trans hs.second
  obtain ⟨sh,_,_,_,ph'⟩ := h.input_phase pack hJ jc jz hs.right lz
  obtain ⟨s',vk⟩ := h.control_phase pack hc hs.input hs.left hs.linear (jd.refs hJ _) df
  obtain ⟨a₂,b₂,kg⟩ := h.and_code hJ im' hs.second jz jd lz df hs.xj.symm ph'
    (vk.trans ((Same.refl _ _).xor bits))
  have norm (s d t : Bool) : controlBit false s d t = xor (d && s) t := by cases d <;> simp [controlBit]
  have res := h.tests (F := selectorJ a₁ b₁ false s) (G := selectorK a₂ b₂ false s' sh)
    pack hs.group hs.input ⟨_,hs.gate,hs.first,hs.arg⟩ (.inl hs.twice) hs.outputs
    (by simpa only [TwinCode,selectorJ,norm,Bool.and_true] using jg)
    (by simpa only [TwinCode,selectorK,norm] using kg)
  have test : TestsBoth (selectorJ a₁ b₁ false s) (selectorK a₂ b₂ false s' sh) :=
    ⟨res false,true,res true⟩
  obtain rfl := test.selector.2
  simp only [Bool.and_false,Bool.false_xor] at vj
  have eq := h.unique_control pack hc hs.input hs.left hs.qi hg gc ge ef vj hJ jc jd df
  subst J
  exact hs.diff (Option.some.inj (im.symm.trans im'))

end TwinPivot
#print axioms TwinPivot.paired_gate
end KnuthNet
