import KnuthConjecture.Network.SwitchMain

set_option autoImplicit false

/-! # The XOR of the selector and its two paths -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {q i j p : Nat} {t : Sig} {b : Bool}
    {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat} {H : Program} {l : Net} {y₁ y₂ e₁ e₂ : Nat}
    {δ ε : Bool} {M N : Box} {y₀ : Nat}

structure SwitchMixer (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (u i j w c : Nat) (A B : Box) (e₁ e₂ l₁ l₂ : Nat) (δ : Bool) (e : Nat) (ε : Bool)
    (M : Box) (y₀ : Nat) (C : Box) (y₁ y₂ : Nat) : Prop
    extends SwitchMain σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ where
  mix : C ∈ k.G
  result : C.dst = c
  addition : C.conj = false
  xP : Drive H f C y₁ i
  aP : Drive H f C y₂ j

namespace SwitchMain
variable (h : SwitchMain σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀)
include h

theorem mixer : ∃ C y₁ y₂,
    SwitchMixer σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂ := by
  obtain ⟨C,hc,ed,conj,ci,cj⟩ := h.control.resolve_left h.ordinary
  obtain ⟨_,di⟩ := h.drive hc ci
  obtain ⟨_,dj⟩ := h.drive hc cj
  exact ⟨_,_,_,h,hc,ed,conj,di,dj⟩

end SwitchMain

namespace SwitchMixer
variable (h : SwitchMixer σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂)
include h

theorem a_initial : y₂ ∈ n.U := by
  apply Classical.byContradiction
  intro off
  have via := h.via h.max h.sel.left (h.aP.mem _) h.aP.send off
  exact h.sel.qi (h.one_reader h.main.reader via)

theorem x_inside : y₁ ∉ n.U :=
  h.nonlinear h.aP h.xP h.sel.qi.symm h.sel.left h.a_initial

theorem second_spine : y₁ = M.dst ∨ ∃ D, D.dst = y₁ ∧ Relay H f D q M.dst i :=
  h.main_signal h.sel.input h.main h.x_inside (h.xP.mem _) h.xP.send

theorem raw_control : ∃ d : Bool, ∀ x, σ.Dom x → t x = !b →
    tuned τ n c (mixBit σ (a i) (a j)) x =
      xor (tuned τ n y₁ (phaseBit σ δ (a i)) x) (xor d (phaseBit σ δ (a j) x)) := by
  obtain ⟨d,_,shift⟩ := h.bit_shift h.sel.left (h.aP.mem _) h.aP.send h.a_initial δ
  exact ⟨d,fun x hx tx => by rw [h.sent_control_mixer h.result h.addition h.xP h.aP hx,shift _ hx tx]⟩

theorem control_branch {l : Nat} (hl : l ∈ refs H n.o) (cl : f l = some c) :
    l = c ∨ ∃ D, D.dst = l ∧ Relay H f D q c c := by
  rcases h.source hl cl with hl|hl|⟨D,y,ed,rr⟩|⟨_,_,_,rr⟩
  · exact (h.ordinary hl.2).elim
  · exact .inl hl.1
  · have eq : y = c := by
      rcases h.source (rr.arg.refs rr.gate _) rr.send with he|he|⟨_,_,eq,dr⟩|⟨_,_,_,dr⟩
      · exact (h.ordinary he.2).elim
      · exact he.1
      · have loop := (congrArg Box.dst (h.one_pass rr dr).1).trans eq
        exact (h.chain.no_loop rr.gate (loop.symm ▸ rr.arg)).elim
      exact (h.no_main_control h.internal dr).elim
    subst y
    exact .inr ⟨_,ed,rr⟩
  exact (h.no_main_control h.internal rr).elim

theorem last_source : l₂ = c ∨ l₂ = l₁ := by
  rcases h.control_branch (h.pK.mem _) h.pK.send with he|⟨_,ed,rr⟩
  · exact .inl he
  exact .inr (h.feeds_second h.internal rr ed).symm

theorem direct_controls (rr : Relay H f N q M.dst i) : l₁ = c ∧ l₂ = c := by
  have eq := (h.control_branch (h.pJ.mem _) h.pJ.send).resolve_right (by
    rintro ⟨_,_,dr⟩
    exact h.sel.xq (h.one_pass dr rr).2)
  exact ⟨eq,h.last_source.elim id (fun e => e.trans eq)⟩

theorem relay_left (rr : Relay H f N q M.dst i) :
    (e₁ = M.dst ∨ e₁ = N.dst) ∧ (y₁ = M.dst ∨ y₁ = N.dst) := by
  have yes {l} (rel : ∃ D : Box, D.dst = l ∧ Relay H f D q M.dst i) : l = N.dst := by
    obtain ⟨D,ed,dr⟩ := rel
    exact ed.symm.trans (congrArg Box.dst (h.one_pass dr rr).1)
  exact ⟨h.spine.imp_right yes,h.second_spine.imp_right yes⟩

theorem relay_right (rr : Relay H f N q c c) : y₁ = M.dst := by
  rcases h.second_spine with eq|⟨_,_,dr⟩
  · exact eq
  exact (h.sel.xq (h.one_pass rr dr).2).elim

end SwitchMixer

/-! ## A second AND would destroy the required distinctions -/

namespace SwitchMixer
variable (h : SwitchMixer σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ C y₁ y₂)
include h

theorem left_xor (rr : Relay H f N q M.dst i) (on_path : N.dst = e₁ ∨ N.dst = y₁) :
    N.conj = false := by
  apply Bool.eq_false_iff.mpr
  intro conj
  obtain ⟨straight,_,α,act⟩ := h.affine_main rr
  obtain ⟨d,const⟩ := h.relay_block rr conj ((h.real_bit h.sel.input δ).restrict h.face.sub.dom)
    (h.varying_bit h.sel.input δ)
  obtain ⟨L,R⟩ := h.direct_controls rr
  obtain ⟨a',raw⟩ := h.raw_control
  rcases (h.relay_left rr).2 with mx|mx
  · have eq := on_path.resolve_right (fun e => h.chain.no_loop rr.gate ((e.trans mx).symm ▸ rr.arg))
    let K₁ : Bool → CodeBit := fun E x a _ => xor (xor α (xor E x)) (xor a' a)
    apply h.flat_impossible (K₁ := K₁) straight d (!(xor α a')) true
    · intro x hx tx
      rw [← eq,L,const _ hx tx,raw _ hx tx,mx,act _ hx tx]
      simp [Bool.xor_comm,Bool.xor_left_comm]
    intro x hx tx
    rw [R,raw _ hx tx,mx,act _ hx tx]
    rfl
  have ctl (x) (hx : σ.Dom x) (tx : t x = !b) : tuned τ n c (mixBit σ (a i) (a j)) x =
      xor (xor d a') (phaseBit σ δ (a j) x) := by
    rw [raw _ hx tx,mx,const _ hx tx,Bool.xor_assoc]
  obtain ⟨X,hX⟩ : ∃ X : Bool → CodeBit, ∀ x, σ.Dom x → t x = !b →
      tuned τ n e₁ (phaseBit σ δ (a i)) x = codeLine σ (a i) (a j) (a w) δ (gateSignal n e ε) X x := by
    rcases (h.relay_left rr).1 with eq|eq
    · exact ⟨fun E x _ _ => xor α (xor E x),fun x hx tx => by rw [eq,act _ hx tx];rfl⟩
    exact ⟨fun _ _ _ _ => d,fun x hx tx => by rw [eq,const _ hx tx];rfl⟩
  have hc : CubeCode σ t b u (a i) (a j) (a w) δ (gateSignal n e ε)
      (fun E x a b => X E x a b && !xor (xor d a') a)
      (fun _ _ a b => b && xor (xor d a') a) := by
    apply h.cube
    · intro x hx tx
      rw [L,ctl _ hx tx,hX _ hx tx];rfl
    intro x hx tx
    rw [R,ctl _ hx tx,h.direct_w straight hx];rfl
  obtain ⟨_,_,_,wt⟩ := h.weights
  obtain ⟨_,bad⟩ := h.test hc wt
  apply no_depends_a _ (xor d a') bad
  · intro x a b eq
    simp [inCube,eq]
  intro x a b eq
  simp [inCube,eq]

theorem right_xor (rr : Relay H f N q c c) (on_path : N.dst = l₁) : N.conj = false := by
  apply Bool.eq_false_iff.mpr
  intro conj
  obtain ⟨straight,_,α,act⟩ := h.affine_main rr
  obtain ⟨d,const⟩ := h.relay_block rr conj h.control_value h.varies_control
  obtain ⟨a',raw⟩ := h.raw_control
  obtain ⟨K,hK⟩ : ∃ K : Bool → CodeBit, ∀ x, σ.Dom x → t x = !b →
      tuned τ n l₂ (mixBit σ (a i) (a j)) x =
        codeLine σ (a i) (a j) (a w) δ (gateSignal n e ε) K x := by
    rcases h.last_source with eq|eq
    · refine ⟨fun E x a _ => xor (xor α (xor E x)) (xor a' a),fun x hx tx => ?_⟩
      rw [eq,raw _ hx tx,h.relay_right rr,act _ hx tx];rfl
    exact ⟨fun _ _ _ _ => d,fun x hx tx => by rw [eq,← on_path,const _ hx tx];rfl⟩
  apply h.flat_impossible straight (!d) α false _ hK
  intro x hx tx
  rw [h.at_main rr,← on_path,act _ hx tx,const _ hx tx]
  simp [Bool.and_comm]

/-! ## The possible phase changes on the two paths through the XOR -/

theorem left_offset {l : Nat} (path : l = e₁ ∨ l = y₁) :
    ∃ d : Bool, ∀ x, σ.Dom x → t x = !b → tuned τ n l (phaseBit σ δ (a i)) x =
      xor d (tuned τ n M.dst (phaseBit σ δ (a i)) x) := by
  have hh : l = M.dst ∨ ∃ D, D.dst = l ∧ Relay H f D q M.dst i :=
    path.elim (fun eq => eq.symm ▸ h.spine) (fun eq => eq.symm ▸ h.second_spine)
  rcases hh with eq|⟨N,ed,rr⟩
  · exact ⟨false,fun x _ _ => by rw [eq,Bool.false_xor]⟩
  refine ⟨true,fun x hx tx => ?_⟩
  rw [← ed,h.relay_change rr (h.left_xor rr (ed.symm ▸ path)) _ hx tx,Bool.true_xor]

theorem right_offset :
    ∃ d z : Bool, (z = true → 2 ≤ n.P.count q) ∧ ∀ x, σ.Dom x → t x = !b →
      tuned τ n l₁ (mixBit σ (a i) (a j)) x = xor d (tuned τ n c (mixBit σ (a i) (a j)) x) ∧
      tuned τ n l₂ (mixBit σ (a i) (a j)) x = xor z (tuned τ n l₁ (mixBit σ (a i) (a j)) x) := by
  rcases h.control_branch (h.pJ.mem _) h.pJ.send with eq|⟨N,ed,rr⟩
  · have eq' := h.last_source.elim id (fun e => e.trans eq)
    exact ⟨false,false,by simp,fun x _ _ => by simp [eq,eq']⟩
  have left (x) (hx : σ.Dom x) (tx : t x = !b) :
      tuned τ n l₁ (mixBit σ (a i) (a j)) x = !tuned τ n c (mixBit σ (a i) (a j)) x := by
    rw [← ed,h.relay_change rr (h.right_xor rr ed) _ hx tx]
  rcases h.last_source with eq|eq
  · exact ⟨true,true,fun _ => by have := (h.second rr.gate rr.mark).1;omega,
      fun x hx tx => by simp [eq,left _ hx tx]⟩
  exact ⟨true,false,by simp,fun x hx tx => by simp [eq,left _ hx tx]⟩

theorem last_offset :
    ∃ v : Bool, (v = false ↔ e₂ = w) ∧ (v = true → M.conj = false) ∧
      ∀ x, σ.Dom x → t x = !b →
        tuned τ n e₂ (phaseBit σ δ (a w)) x = xor v (phaseBit σ δ (a w) x) := by
  obtain ⟨v,hv,eq⟩ := h.bit_shift h.sel.right (h.bK.mem _) h.bK.send h.last_initial δ
  refine ⟨v,hv,fun ev => h.main_xor h.sel.input h.main (.inr ⟨_,_,_,h.last_shift ?_,h.bK⟩),eq⟩
  intro e
  exact Bool.false_ne_true ((hv.mpr e).symm.trans ev)

theorem x_signal :
    ∃ α side, (M.conj = false → side = true) ∧ ∀ x, σ.Dom x → t x = !b →
      tuned τ n e₁ (phaseBit σ δ (a i)) x =
        through α M.conj side (gateSignal n e ε x) (phaseBit σ δ (a i) x) := by
  obtain ⟨α,side,eq,act⟩ := h.gate_action
  obtain ⟨d,hd⟩ := h.left_offset (.inl rfl)
  have id (a d stop side E x : Bool) : xor d (through a stop side E x) =
      through (xor d a) stop (xor (stop && d) side) E x := by
    cases E <;> simp [through,controlBit]
    split <;> simp_all only [Bool.true_and,Bool.false_and,Bool.false_xor,Bool.xor_left_comm]
  exact ⟨xor d α,xor (M.conj && d) side,fun e => by simp [e,eq e],fun x hx tx => by
    rw [hd _ hx tx,act _ hx tx,id]⟩

theorem p_signal :
    ∃ d z : Bool, (z = true → 2 ≤ n.P.count q) ∧ ∀ x, σ.Dom x → t x = !b →
      tuned τ n l₁ (mixBit σ (a i) (a j)) x = xor (tuned τ n e₁ (phaseBit σ δ (a i)) x)
        (xor d (phaseBit σ δ (a j) x)) ∧
      tuned τ n l₂ (mixBit σ (a i) (a j)) x = xor z (tuned τ n l₁ (mixBit σ (a i) (a j)) x) := by
  obtain ⟨v,z,he,hr⟩ := h.right_offset
  obtain ⟨r,hx⟩ := h.left_offset (.inl rfl)
  obtain ⟨s,hp⟩ := h.left_offset (.inr rfl)
  obtain ⟨d,raw⟩ := h.raw_control
  refine ⟨xor r (xor s (xor v d)),z,he,fun x hdom tx => ⟨?_,(hr _ hdom tx).2⟩⟩
  rw [(hr _ hdom tx).1,raw _ hdom tx,hx _ hdom tx,hp _ hdom tx]
  simp [Bool.xor_comm,Bool.xor_left_comm]

end SwitchMixer

end KnuthNet
