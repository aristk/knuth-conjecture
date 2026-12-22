import KnuthConjecture.Network.RelayPaths

set_option autoImplicit false

/-! # The first input of the selector -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {v : Values} {x : Bits} {q i j p : Nat}
    {t : Sig} {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat} {H : Program} {l : Net}
    {e₁ e₂ : Nat} {δ ε : Bool} {S₁ : Sig} {K₁ : Bool → CodeBit} {M : Box} {y₀ : Nat}

namespace StopView
variable (h : StopView σ τ n a q t p b g H m f k)
include h

theorem fixed_shift (he : e ∈ n.U) (aff : Affine σ.Dom S₁) (send : Same τ.Dom (n.port e) S₁) :
    ∃ ν : Bool, ∀ x, σ.Dom x → t x = !b → tuned τ n e S₁ x = xor ν (S₁ x) := by
  have hf := (h.opt.affine _ he).xor aff
  have fix : Fixed (cut11 σ t p b).Dom (fun x => xor (n.port e x) (S₁ x)) := h.cut ▸ send
  have get : ∃ ν : Bool, ∀ x, σ.Dom x → t x = !b → xor (n.port e x) (S₁ x) = ν := by
    rcases Affine.on_half h.linear hf h.fit.inst h.pivot h.odd fix with ⟨d,hd⟩|hs
    · exact ⟨_,fun x hx _ => hd _ hx⟩
    obtain ⟨d,hd⟩ := hs.phase
    exact ⟨xor d (!b),fun x hx bx => by rw [hd _ hx,bx]⟩
  obtain ⟨d,hd⟩ := get
  refine ⟨xor (xor (n.v τ.x0 e) (S₁ τ.x0)) d,fun x hx bx => ?_⟩
  rw [← hd _ hx bx]
  simp [tuned,Net.port,wire,Bool.xor_comm,Bool.xor_left_comm]

end StopView

namespace SwitchCore
variable (h : SwitchCore σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε)
include h

theorem control_direct (he : e₁ ∈ n.U) (hc : c ∈ k.U) :
    l₁ = l₂ ∧ ∃ α stop side, ∀ x, σ.Dom x → t x = !b →
      tuned τ n l₁ (mixBit σ (a i) (a j)) x =
        through α stop side (gateSignal n e ε x) (mixBit σ (a i) (a j) x) := by
  obtain ⟨C,y,ed,rr⟩ := h.left_control he hc
  have eq : l₁ = l₂ := by
    rcases h.source (h.pK.mem _) h.pK.send with hl|hl|⟨_,_,_,dr⟩|⟨_,_,eq,dr⟩
    · exact (h.last_internal hl.1).elim
    · exact (h.eq.fit.run.chain.sep hc hl.2).elim
    · exact (h.no_second he dr.gate dr.mark).elim
    exact ed.symm.trans ((congrArg Box.dst (h.main_pass rr dr).1).trans eq)
  have hy : y ∈ n.U := by
    rcases h.source (rr.arg.refs rr.gate _) rr.send with hy|hy|⟨_,_,_,dr⟩|⟨_,_,eq,dr⟩
    · exact hy.1
    · exact (h.eq.fit.run.chain.sep hc hy.2).elim
    · exact (h.no_second he dr.gate dr.mark).elim
    have loop := (congrArg Box.dst (h.main_pass rr dr).1).trans eq
    exact (h.chain.no_loop rr.gate (loop.symm ▸ rr.arg)).elim
  obtain ⟨α,shift⟩ := h.fixed_shift hy (mixBit.affine _ _ _)
    (h.sent_control (rr.arg.refs rr.gate _) rr.send)
  obtain ⟨side,_,through'⟩ := h.relay_value rr h.control_value h.varies_control
  refine ⟨eq,α,C.conj,side,fun x hx tx => ?_⟩
  rw [← ed,through' _ hx tx,shift _ hx tx]
  rfl

theorem input_correction (he : e₁ ∈ n.U) {l v : Nat} (hi : v ∈ k.X)
    (dr : Drive H f C l v) :
    ∃ α θ : Bool, ∀ x, σ.Dom x → t x = !b → tuned τ n l (phaseBit σ false (a v)) x =
      xor (xor α (θ && gateSignal n e ε x)) (phaseBit σ false (a v) x) := by
  by_cases hu : l ∈ n.U
  · obtain ⟨α,_,shift⟩ := h.bit_shift hi (dr.mem _) dr.send hu false
    exact ⟨α,false,fun x hx tx => by simp [shift _ hx tx]⟩
  rcases h.passes_input hi (dr.mem _) dr.send hu with ⟨_,_,_,rr⟩|⟨D,y,ed,rr⟩
  · exact (h.no_second he rr.gate rr.mark).elim
  have conj := h.main_xor hi rr (.inr ⟨_,_,_,h.initial he,h.xJ⟩)
  obtain ⟨α,_,shift⟩ := h.bit_shift hi (rr.arg.refs rr.gate _) rr.send (h.before_main hi rr) false
  refine ⟨α,true,fun x hx tx => ?_⟩
  have zero := trigger.off ((h.face.dom _).mp (base τ)).2
  rw [← ed,h.relay_xor rr conj h.signal (by simp [zero]) _ hx,shift _ hx tx]
  simp [trigger.on tx,Bool.xor_comm,Bool.xor_left_comm]

theorem sent_control_mixer {e₁' e₂' : Nat} (ed : C.dst = c) (conj : C.conj = false)
    (di : Drive H f C e₁' i) (dj : Drive H f C e₂' j) (hx : σ.Dom x) :
    tuned τ n c (mixBit σ (a i) (a j)) x =
      xor (tuned τ n e₁' (phaseBit σ δ (a i)) x) (tuned τ n e₂' (phaseBit σ δ (a j)) x) := by
  have eq := h.original_xor di dj conj h.sel.qi
  rw [← ed,show mixBit σ (a i) (a j) =
    (fun x => xor (phaseBit σ δ (a i) x) (phaseBit σ δ (a j) x)) from funext (mixBit.eq _ _ _ _)]
  exact tuned.xor eq (h.face.sub.dom _ (base τ)) x hx

end SwitchCore

/-! ## The selector cannot start at an adjusted affine wire -/

namespace SwitchCore
variable (h : SwitchCore σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε)
include h

theorem control_gate (he : e₁ ∈ n.U) (hc : C ∈ k.G) (ed : C.dst = c)
    (conj : C.conj = false) (ci : C.reads i) (cj : C.reads j) :
    l₁ = l₂ ∧ ∃ α stop side, ∀ x, σ.Dom x → t x = !b →
      tuned τ n l₁ (mixBit σ (a i) (a j)) x =
        through α stop side (gateSignal n e ε x) (mixBit σ (a i) (a j) x) := by
  have eq {l} (hl : l ∈ refs H n.o) (cl : f l = some c) : l = c := by
    rcases h.source hl cl with hl|hl|⟨_,_,_,dr⟩|⟨_,_,_,dr⟩
    · exact (h.eq.fit.run.chain.sep hl.2 (mem_ids.mpr ⟨_,hc,ed⟩)).elim
    · exact hl.1
    · exact (h.no_second he dr.gate dr.mark).elim
    rcases h.inside_mix hc ci cj with via|via
    · exact (h.sel.xq (h.one_reader dr.reader via)).elim
    exact (h.control_ne (h.one_reader dr.reader via ▸ h.sel.left)).elim
  have left := eq (h.pJ.mem _) h.pJ.send
  obtain ⟨r,dr⟩ := h.drive hc ci
  obtain ⟨s,ds⟩ := h.drive hc cj
  obtain ⟨α,β,rx⟩ := h.input_correction he h.sel.input dr
  obtain ⟨γ,η,sx⟩ := h.input_correction he h.sel.left ds
  have id (α β γ η y x a : Bool) :
      xor (xor (xor α (β && y)) x) (xor (xor γ (η && y)) a) =
        through (xor α γ) false (xor β η) y (xor x a) := by
    rw [xor_exchange,xor_exchange α,← Bool.and_xor_distrib_right]
    cases y <;> simp [through,controlBit,Bool.xor_left_comm,Bool.xor_comm]
  refine ⟨left.trans (eq (h.pK.mem _) h.pK.send).symm,xor α γ,false,xor β η,fun x hx tx => ?_⟩
  rw [left,h.sent_control_mixer ed conj dr ds hx,tuned.shift τ n r σ _ δ,
    tuned.shift τ n s σ _ δ,rx _ hx tx,sx _ hx tx,mixBit.eq σ _ _ false]
  simpa [Bool.xor_comm,Bool.xor_left_comm] using
    id α β γ η (gateSignal n e ε x) (phaseBit σ false (a i) x) (phaseBit σ false (a j) x)

theorem internal : e₁ ∉ n.U := by
  intro he
  have eq : l₁ = l₂ ∧ ∃ α stop side, ∀ x, σ.Dom x → t x = !b →
      tuned τ n l₁ (mixBit σ (a i) (a j)) x =
        through α stop side (gateSignal n e ε x) (mixBit σ (a i) (a j) x) := by
    rcases h.control with hc|⟨C,hc,ed,conj,ci,cj⟩
    · exact h.control_direct he hc
    exact h.control_gate he hc ed conj ci cj
  obtain ⟨eq,α,stop,side,pc⟩ := eq
  have ne : e₁ ≠ i := by
    obtain ⟨_,pe⟩ := (h.initial he).2.1
    exact (h.fit.run.lin.sep (h.old h.sel.input) pe.aux).symm
  have eb := h.straight (.inl he)
  have hc : CubeCode σ t b u (a i) (a j) (a w) δ (gateSignal n e ε)
      (correctedJ α stop side) (correctedK α stop side) := by
    apply h.cube
    · intro x hx tx
      rw [h.switched_bit h.sel.input (h.xJ.mem _) h.xJ.send he ne δ hx tx,pc _ hx tx,
        mixBit.eq σ _ _ δ]
      rfl
    intro x hx tx
    rw [eb,tuned.unique (h.real_bit h.sel.right δ) (h.face.sub.dom _ (base τ)) x hx,
      ← eq,pc _ hx tx,mixBit.eq σ _ _ δ]
    rfl
  obtain ⟨_,_,_,wt⟩ := h.weights
  obtain ⟨_,bad⟩ := h.test hc wt
  exact no_corrected _ _ _ _ _ _ _ _ bad

end SwitchCore

/-! ## The main relay supplies the first selector input -/

structure SwitchMain (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (u i j w c : Nat) (A B : Box) (e₁ e₂ l₁ l₂ : Nat) (δ : Bool) (e : Nat) (ε : Bool)
    (M : Box) (y₀ : Nat) : Prop
    extends SwitchCore σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε where
  main : Relay H f M g.dst y₀ i

theorem SwitchCore.main_gate
    (h : SwitchCore σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε) :
    ∃ M y₀, SwitchMain σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀ := by
  obtain ⟨M,hm,mg,mi⟩ := h.from_reader h.internal
  obtain ⟨y,ry⟩ := h.relay hm mg h.marked mi
  exact ⟨_,_,h,ry⟩

namespace StopView
variable (h : StopView σ τ n a q t p b g H m f k)
include h

theorem relay_block {l : Nat} (rr : Relay H f C q l i) (hc : C.conj = true)
    (send : Same τ.Dom (n.port i) S₁) (varies : ¬Fixed τ.Dom S₁) :
    ∃ θ, ∀ x, σ.Dom x → t x = !b → tuned τ n C.dst S₁ x = θ := by
  obtain ⟨θ,hh⟩ := h.relay_and rr hc h.match_q (fun _ hx => trigger.off ((h.face.dom _).mp hx).2)
    send varies
  exact ⟨θ,fun x hx tx => by simp [hh _ hx,trigger.on tx]⟩

theorem relay_change {l : Nat} (rr : Relay H f C q l i) (hc : C.conj = false)
    (S₁ : Sig) (hx : σ.Dom x) (tx : t x = !b) :
    tuned τ n C.dst S₁ x = !tuned τ n l S₁ x := by
  rw [h.relay_xor rr hc h.match_q (trigger.off ((h.face.dom _).mp (base τ)).2) S₁ hx,
    trigger.on tx,Bool.true_xor]

end StopView

namespace SwitchMain
variable (h : SwitchMain σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε M y₀)
include h

theorem spine : e₁ = M.dst ∨ ∃ D, D.dst = e₁ ∧ Relay H f D q M.dst i :=
  h.main_signal h.sel.input h.main h.internal (h.xJ.mem _) h.xJ.send

theorem gate_action :
    ∃ α side, (M.conj = false → side = true) ∧ ∀ x, σ.Dom x → t x = !b →
      tuned τ n M.dst (phaseBit σ δ (a i)) x =
        through α M.conj side (gateSignal n e ε x) (phaseBit σ δ (a i) x) := by
  obtain ⟨α,_,shift⟩ := h.bit_shift h.sel.input (h.main.arg.refs h.main.gate _) h.main.send
    (h.before_main h.sel.input h.main) δ
  obtain ⟨side,eq,act⟩ := h.relay_value h.main ((h.real_bit h.sel.input δ).restrict h.face.sub.dom)
    (h.varying_bit h.sel.input δ)
  refine ⟨α,side,eq,fun x hx tx => ?_⟩
  rw [act _ hx tx,shift _ hx tx]
  rfl

theorem affine_main {l v : Nat} (rr : Relay H f C q l v) :
    e₂ = w ∧ M.conj = false ∧ ∃ α, ∀ x, σ.Dom x → t x = !b →
      tuned τ n M.dst (phaseBit σ δ (a i)) x =
        xor α (xor (gateSignal n e ε x) (phaseBit σ δ (a i) x)) := by
  have two : 2 ≤ n.P.count q := by rw [(h.second rr.gate rr.mark).1];omega
  have hc := h.main_xor h.sel.input h.main (.inl two)
  obtain ⟨α,side,eq,act⟩ := h.gate_action
  refine ⟨h.straight (.inr two),hc,α,fun x hx tx => ?_⟩
  rw [act _ hx tx,eq hc,hc]
  cases gateSignal n e ε x <;> simp [through,controlBit]

theorem direct_w (eq : e₂ = w) (hx : σ.Dom x) :
    tuned τ n e₂ (phaseBit σ δ (a w)) x = phaseBit σ δ (a w) x :=
  eq.symm ▸ tuned.unique (h.real_bit h.sel.right δ) (h.face.sub.dom _ (base τ)) x hx

theorem at_main {l : Nat} (rr : Relay H f C q l c) : e₁ = M.dst := by
  rcases h.spine with eq|⟨_,_,dr⟩
  · exact eq
  exact (h.sel.xq (h.one_pass rr dr).2).elim

theorem flat_impossible (eq : e₂ = w) (α β γ : Bool)
    (fx : ∀ x, σ.Dom x → t x = !b →
      (tuned τ n e₁ (phaseBit σ δ (a i)) x && !tuned τ n l₁ (mixBit σ (a i) (a j)) x) =
        (α && xor β (xor (gateSignal n e ε x) (xor (phaseBit σ δ (a i) x)
          (γ && phaseBit σ δ (a j) x)))))
    (ctl : ∀ x, σ.Dom x → t x = !b →
      tuned τ n l₂ (mixBit σ (a i) (a j)) x = codeLine σ (a i) (a j) (a w) δ (gateSignal n e ε) K₁ x) :
    False := by
  have hc : CubeCode σ t b u (a i) (a j) (a w) δ (gateSignal n e ε)
      (fun E x a _ => α && xor β (xor E (xor x (γ && a))))
      (fun E x a b => b && K₁ E x a b) := by
    apply h.cube
    · exact fx
    intro x hx tx
    rw [h.direct_w eq hx,ctl _ hx tx]
    rfl
  obtain ⟨r,s,d,wt⟩ := h.weights
  obtain ⟨z,bad⟩ := h.test hc wt
  exact Distinguishes.zero_slice bad (fun _ _ => rfl) (flat_slice r s d z α β γ)

theorem ordinary : c ∉ k.U := by
  intro hc
  obtain ⟨eq,C,l,ed,rr,conj⟩ := h.affine_control h.internal hc
  obtain ⟨w,_,α,act⟩ := h.affine_main rr
  obtain ⟨d,const⟩ := h.relay_block rr conj h.control_value h.varies_control
  apply h.flat_impossible (K₁ := fun _ _ _ _ => d) w (!d) α false
  · intro x hx tx
    rw [h.at_main rr,eq,← ed,act _ hx tx,const _ hx tx]
    simp [Bool.and_comm]
  intro x hx tx
  rw [← ed,const _ hx tx]
  rfl

end SwitchMain

end KnuthNet
