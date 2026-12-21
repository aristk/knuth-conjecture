import KnuthConjecture.Network.SideSign

set_option autoImplicit false

/-! # Lifting a triangle whose three signs survived separately -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x y z : Bits}
    {X Y P Q T Z : List Nat} {R S I J : Rows} {r : Row} {q i j p : Nat} {l t : Sig} {b : Bool}

variable {d : Nat → Nat} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat}
    {W : List Nat} {G H L : Program} {o : Nat} {v₁ v₂ : Bits}

/-- The selected projected input is stable along the original wires
which transmit it. -/
def Settled (σ : State145) (n : Net) (f : Wiring) (i : Nat) (z : Bits) : Prop :=
  ∀ l ∈ n.P ++ ids n.G, f l = some i → Steady σ n z l

/-- Only transmissions into the selected triangle enter the lifting
argument. A single block elsewhere may have a moving control. -/
structure ArmReady (σ τ : State145) (n : Net) (d : Nat → Nat) (f : Wiring) (u i j : Nat) : Prop where
  private' : PrivateControls n f i
  free : ∀ B ∈ n.G, B.receives f i → blocked f B ≠ true
  move : ∀ z, Motion τ (fun _ => false) (d i) u z →
    (∀ l ∈ n.P, f l = none → Steady σ n z l) ∧ Settled σ n f j z

def SideShift (σ τ : State145) (n : Net) (d : Nat → Nat) (f : Wiring) (u i j : Nat) (z : Bits) :=
  Shift τ z ∧ Settled σ n f i z ∧ Settled σ n f j z ∧ ∀ l ∈ [u,d i,d j], z l = false

namespace Shadow
variable (h : Shadow σ τ n a m d f)
include h

theorem settled (hz : ClearAt σ τ n f z) (hi : i ∈ m.X) (he : z (d i) = false) :
    Settled σ n f i z :=
  fun _ hl hf => h.stable hz hl (.inr ⟨_,hi,hf,he⟩)

theorem ready_arm (hm : Mounted τ m d u i j) (hb : Unblocked σ τ n f [u,d i,d j])
    (hp : PrivateControls n f i) : ArmReady σ τ n d f u i j := by
  obtain ⟨x,hx,hx'⟩ := hm.direct.left_motion
  refine ⟨hp,h.clear_pass (hb x hx') hm.left hx.first,?_⟩
  intro z hz
  have hc := hb z ⟨hz.shift,fun l hl he => hz.rest _ hl
    (fun e => he (by simp [e])) (fun e => he (by simp [e]))⟩
  exact ⟨hc.initial,h.settled hc hm.right (hz.rest _ hm.direct.mobile.real.2.2
    hm.direct.mobile.distinct.2.2.symm hm.direct.mobile.distinct.2.1)⟩

theorem side (hm : Mounted τ m d u i j)
    (hk : IndependentSign σ (ExteriorShift σ τ n f [u,d i,d j]) p) :
    IndependentSign σ (SideShift σ τ n d f u i j) p :=
  hk.mono fun _ hz => ⟨hz.1.shift,h.settled hz.1 hm.left (hz.2 _ (by simp)),
    h.settled hz.1 hm.right (hz.2 _ (by simp)),hz.2⟩

theorem lit (hs : Sub σ τ) (old : τ.Re ⊆ σ.Re)
    (hm : Mounted τ m d u i j) (hu : u ∉ n.X.map a)
    (he : Singles σ τ [u,d i,d j]) (hl : ArmReady σ τ n d f u i j) (hr : ArmReady σ τ n d f u j i)
    (hk : IndependentSign σ (SideShift σ τ n d f u i j) p) :
    ∃ x y g e c, LiftPair σ τ n a m d f u i j x y g e c := by
  obtain ⟨A,ha,hc,ai,aj⟩ := hm.shared
  rw [h.prog] at ha
  obtain ⟨g,hg,im⟩ := List.mem_filterMap.mp ha
  have ha' : A ∈ m.G := h.prog ▸ ha
  obtain ⟨e,ge,ei⟩ := Box.reads.preimage im ai
  obtain ⟨c,gc,cj⟩ := Box.reads.preimage im aj
  have hd := hm.direct
  obtain ⟨x,hx,_⟩ := hd.left_motion
  obtain ⟨y,hy,_⟩ := hd.swap.left_motion
  obtain ⟨ex,sx⟩ := hl.move _ hx
  obtain ⟨ey,sy⟩ := hr.move _ hy
  have ie := h.fit.run.chain.on_ports.cover _ (ge.refs hg n.o)
  have ic := h.fit.run.chain.on_ports.cover _ (gc.refs hg n.o)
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
    ?_,?_,?_,hl.private',hr.private',sx _ ic cj,sy _ ie ei,
    h.channel_of hm hx.shift ex hl.free hx.rest hg ha' im ai,
    h.channel_of hm.swap hy.shift ey hr.free hy.rest hg ha' im aj,?_,?_⟩
  · rw [← left,← right];exact mobile
  · rw [← left];exact fx
  · rw [← right];exact fy
  · rw [← left,← right]
    exact exposed h.inst h.sub mobile fx (hk.mono fun _ hz =>
      ⟨hz.1,hz.2.1 _ ie ei,hz.2.2.1 _ ic cj,hz.2.2.2⟩)
  rw [← left,← right]
  exact exposed h.inst h.sub mobile.swap fy (hk.mono fun _ hz =>
    ⟨hz.1,hz.2.2.1 _ ic cj,hz.2.1 _ ie ei,fun _ e => hz.2.2.2 _
      (((List.Perm.swap _ _ []).cons u).mem_iff.mp e)⟩)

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
