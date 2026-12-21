import KnuthConjecture.Network.SideSign

set_option autoImplicit false

/-! # Lifting a triangle whose three signs survived separately -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

namespace Shadow
variable (h : Shadow σ τ n a m d f)
include h

theorem lit (hs : Sub σ τ) (old : τ.Re ⊆ σ.Re)
    (hm : Mounted τ m d u i j) (hu : u ∉ n.X.map a)
    (he : Singles σ τ [u,d i,d j]) (hb : Unblocked σ τ n f [u,d i,d j])
    (hk : IndependentSign σ (ExteriorShift σ τ n f [u,d i,d j]) p) :
    ∃ x y g e c, LiftPair σ τ n a m d f u i j x y g e c := by
  obtain ⟨A,ha,hc,ai,aj⟩ := hm.shared
  rw [h.prog] at ha
  obtain ⟨g,hg,im⟩ := List.mem_filterMap.mp ha
  have ha' : A ∈ m.G := h.prog ▸ ha
  obtain ⟨e,ge,ei⟩ := Box.reads.preimage im ai
  obtain ⟨c,gc,cj⟩ := Box.reads.preimage im aj
  have hd := hm.direct
  obtain ⟨x,hx,hx'⟩ := hd.left_motion
  obtain ⟨y,hy,hy'⟩ := hd.swap.left_motion
  have ex := hb _ hx'
  have ey := hb.flip _ hy'
  have fx := reflect_motion h.inst h.clean hs (he _ (by simp : d i ∈ [u,d i,d j]))
    (he _ List.mem_cons_self) hx
  have fy := reflect_motion h.inst h.clean hs (he _ (by simp : d j ∈ [u,d i,d j]))
    (he _ List.mem_cons_self) hy
  have left : d i = a i := (he _ (by simp : d i ∈ [u,d i,d j])
    _ (h.read_real (List.mem_map_of_mem (h.inputs hm.left))) (h.label i hm.left)).symm
  have right : d j = a j := (he _ (by simp : d j ∈ [u,d i,d j])
    _ (h.read_real (List.mem_map_of_mem (h.inputs hm.right))) (h.label j hm.right)).symm
  have mobile : Mobile σ (fun _ => false) u (d i) (d j) :=
    ⟨⟨old hd.mobile.real.1,old hd.mobile.real.2.1,old hd.mobile.real.2.2⟩,
      hd.mobile.distinct,⟨_,fx⟩,⟨_,fy⟩⟩
  refine ⟨_,_,_,_,_,h,hm,left,right,hg,(Box.of_image im).2.2.2.trans hc,ge,gc,ei,cj,hu,
    ?_,?_,?_,ex,ey,h.channel hm ex hx.first hx.rest hg ha' im ai,
    h.channel hm.swap ey hy.first hy.rest hg ha' im aj,?_,?_⟩
  · rw [← left,← right];exact mobile
  · rw [← left];exact fx
  · rw [← right];exact fy
  · rw [← left,← right];exact exposed h.inst h.sub mobile fx hk
  rw [← left,← right];exact exposed h.inst h.sub mobile.swap fy hk.flip

end Shadow

theorem LiftPair.balanced (h : LiftPair σ τ n a m d f u i j x y g e c)
    (hs : EqualTriple σ ρ W u (a i) (a j)) (hw : σ.Re.Perm (u::a i::a j::W))
    (hb : Balanced ρ) (old : τ.Re ⊆ σ.Re)
    (he : Singles σ τ [u,d i,d j]) (hf : Fixed τ.Dom (coord q))
    (hq : q ∈ σ.Re) (hm : Matched σ τ (fun _ => false) q [u,d i,d j]) : Balanced σ := by
  obtain ⟨z,hz,ho⟩ := balanced_flip (inst11_of_inst37 hs.clean) hb
  have one (l) (hl : l ∈ W) := ho l (hs.real.symm ▸ hl)
  have keep : ∀ l ∈ σ.Re, l ∉ [u,d i,d j] → z l = true := by
    intro l hl hn
    have := hw.mem_iff.mp hl
    rw [h.name₁,h.name₂] at hn
    simp at hn this
    exact one _ (by grind)
  have coh : Coherent σ τ z := by
    intro l hl r hr eq
    have hv := real_of_mem h.inst hl
    have hr' := old (real_of_mem h.clean hr)
    by_cases ne : r ∈ [u,d i,d j]
    · rw [he _ ne _ hv eq]
    have hn : l ∉ [u,d i,d j] := fun e => ne ((he _ e _ hr' eq.symm).symm ▸ e)
    rw [keep _ hv hn,keep _ hr' ne]
  have lift := Shift.lift hz hs.sub
  have eq := hm.phase z ⟨lift,rfl,coh⟩
  have nq : q ∉ [u,d i,d j] := fun e => varying_coord (inst11_of_inst37 h.clean)
    (h.clean.normal.realSub _ (hm.rel.real _ e)) hf
  have hv := (hs.dom _).mp (base ρ)
  have hv' := (hs.dom _).mp (dom_translate (base ρ) hz)
  have zi : z (a i) = z u := by
    have hh := hv'.2.1
    change xor (σ.sign _) (xor _ _) = xor (σ.sign _) (xor _ _) at hh
    rw [← Bool.xor_assoc,← Bool.xor_assoc,
      show xor _ _ = xor _ _ from hv.2.1] at hh
    exact Bool.xor_right_inj.mp hh
  have zj : z (a j) = z u := by
    have hh := hv'.2.2
    change xor (σ.sign _) (xor _ _) = xor (σ.sign _) (xor _ _) at hh
    rw [← Bool.xor_assoc,← Bool.xor_assoc,
      show xor _ _ = xor _ _ from hv.2.2] at hh
    exact Bool.xor_right_inj.mp hh
  simp [parityOver,h.name₁,h.name₂,zi,zj,keep _ hq nq] at eq
  apply balanced_of_shift h.fit.inst (hs.constant.symm.trans hb.1) lift
  intro l hl
  have hm := hw.mem_iff.mp hl
  simp only [List.mem_cons] at hm
  rcases hm with rfl | rfl | rfl | e
  · exact eq
  · exact zi.trans eq
  · exact zj.trans eq
  exact one _ e

end KnuthNet
