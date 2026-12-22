import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.CubeSeparation

set_option autoImplicit false

/-! # The two output phases of the selector -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {x : Bits} {r : Row} {q i j p : Nat}
    {t : Sig} {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat} {H : Program} {s : Sig}
    {l : Net} {e₁ e₂ : Nat} {δ ε θ ν μ : Bool} {S₁ S₂ : Sig} {J₁ K₁ : Bool → CodeBit}

def tuned (τ : State145) (n : Net) (e : Nat) (s : Sig) : Sig :=
  fun x => xor (xor (n.v τ.x0 e) (s τ.x0)) (n.v x e)

def mixBit (σ : State145) (i j : Nat) : Sig :=
  fun x => xor (signBit σ x i) (signBit σ x j)

theorem tuned.same (D : Domain) (τ : State145) (n : Net) (e : Nat) (s : Sig) :
    Same D (n.port e) (tuned τ n e s) :=
  Same.symm (Same.of_phase (b := xor (n.v τ.x0 e) (s τ.x0)) (fun _ _ => rfl))

theorem tuned.unique (he : Same σ.Dom (n.port e) s) (h0 : σ.Dom τ.x0) :
    ∀ x, σ.Dom x → tuned τ n e s x = s x := by
  obtain ⟨d,hd⟩ := he.phase
  intro x hx
  change xor (xor (n.port e τ.x0) (s τ.x0)) (n.port e x) = _
  rw [hd _ h0,hd _ hx];simp

theorem tuned.face (he : Same τ.Dom (n.port e) s) (hx : τ.Dom x) :
    tuned τ n e s x = s x := tuned.unique he (base _) _ hx

theorem tuned.shift (τ : State145) (n : Net) (e : Nat) (σ : State145) (i : Nat)
    (δ : Bool) (x : Bits) : tuned τ n e (phaseBit σ δ i) x =
      xor δ (tuned τ n e (phaseBit σ false i) x) := by
  simp [tuned,phaseBit,Bool.xor_comm,Bool.xor_left_comm]

theorem tuned.xor (hs : Same σ.Dom (n.port e) (fun v => xor (n.v v i) (n.v v j)))
    (h0 : σ.Dom τ.x0) (x : Bits) (hx : σ.Dom x) :
    tuned τ n e (fun x => xor (S₁ x) (S₂ x)) x =
      Bool.xor (tuned τ n i S₁ x) (tuned τ n j S₂ x) := by
  obtain ⟨d,hd⟩ := hs.phase
  change ∀ x, σ.Dom x → n.v x e = _ at hd
  simp only [tuned,hd _ hx,hd _ h0]
  simp [Bool.xor_comm,Bool.xor_left_comm]

theorem mixBit.eq (σ : State145) (i j : Nat) (d : Bool) (x : Bits) :
    mixBit σ i j x = xor (phaseBit σ d i x) (phaseBit σ d j x) := by
  simp [mixBit,phaseBit,Bool.xor_left_comm]

theorem mixBit.affine (σ : State145) (i j : Nat) : Affine σ.Dom (mixBit σ i j) := by
  have he := (phaseBit.affine σ false i).xor (phaseBit.affine σ false j)
  simp only [phaseBit,Bool.false_xor] at he
  exact he

namespace StopView
variable (h : StopView σ τ n a q t p b g H m f k)
include h

theorem real_bit (hi : i ∈ k.X) (δ : Bool) :
    Same σ.Dom (n.port i) (phaseBit σ δ (a i)) := by
  apply (h.reads _ (h.old hi)).2.trans
  exact Same.symm (Same.of_phase (b := xor δ (σ.sign (a i)))
    (fun _ _ => by simp [coord,phaseBit,signBit,xorDir]))

theorem sent_bit (hi : i ∈ k.X) (he : e ∈ refs H n.o) (ei : f e = some i) (δ : Bool) :
    Same τ.Dom (n.port e) (phaseBit σ δ (a i)) :=
  (h.routed _ he _ ei).trans ((h.real_bit hi δ).restrict h.face.sub.dom)

theorem real_six : 6 ≤ σ.Re.length := Nat.le_trans h.six (Nat.le_trans h.span.length h.read_count)

end StopView

namespace BlockSelector
variable (h : BlockSelector σ τ n a q t p b g H m f k u i j w c A B)
include h

theorem control_value : Same τ.Dom (n.port c) (mixBit σ (a i) (a j)) := by
  have he := h.sel.linear
  unfold Net.port at he
  rw [h.val] at he
  apply he.trans
  have hh := (h.real_bit h.sel.input false).xor (h.real_bit h.sel.left false)
  simp only [phaseBit,Bool.false_xor] at hh
  exact hh.restrict h.face.sub.dom

theorem sent_control (he : e ∈ refs H n.o) (ec : f e = some c) :
    Same τ.Dom (n.port e) (mixBit σ (a i) (a j)) :=
  (h.routed _ he _ ec).trans h.control_value

end BlockSelector

/-! ## The orientation of the two AND outputs is forced by the open selector -/

structure FaceSwitch (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (u i j w c : Nat) (A B : Box) (e₁ e₂ l₁ l₂ : Nat) (δ : Bool) : Prop
    extends SwitchLines σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ where
  upper : Same σ.Dom (n.port A.dst) (fun x =>
    tuned τ n e₁ (phaseBit σ δ (a i)) x && !tuned τ n l₁ (mixBit σ (a i) (a j)) x)
  lower' : Same σ.Dom (n.port B.dst) (fun x =>
    tuned τ n e₂ (phaseBit σ δ (a w)) x && tuned τ n l₂ (mixBit σ (a i) (a j)) x)

namespace SwitchLines
variable (h : SwitchLines σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂)
include h

theorem orient : ∃ δ, FaceSwitch σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ := by
  let X := phaseBit σ false (a i)
  let Z := phaseBit σ false (a w)
  let P := mixBit σ (a i) (a j)
  obtain ⟨α,β,ha⟩ := h.original_and h.xJ h.pJ h.sel.first h.sel.xq.symm
    (tuned.same _ τ _ _ X) (tuned.same _ τ _ _ P)
  obtain ⟨γ,ν,hb⟩ := h.original_and h.bK h.pK h.sel.second h.sel.xj.symm
    (tuned.same _ τ _ _ Z) (tuned.same _ τ _ _ P)
  have openA (x) (hx : τ.Dom x) :
      (xor α (tuned τ n e₁ X x) && xor β (tuned τ n l₁ P x)) =
        (xor α (signBit τ x (a i)) && xor β (xor (signBit τ x (a i)) (signBit τ x (a j)))) := by
    rw [tuned.face (h.sent_bit h.sel.input (h.xJ.mem _) h.xJ.send false) hx,
      tuned.face (h.sent_control (h.pJ.mem _) h.pJ.send) hx]
    simp [phaseBit,mixBit,signBit,xorDir,
      h.face.signs _ (h.eq.read_real (List.mem_map_of_mem h.sel.input)),
      h.face.signs _ (h.eq.read_real (List.mem_map_of_mem h.sel.left))]
  have openB (x) (hx : τ.Dom x) :
      (xor γ (tuned τ n e₂ Z x) && xor ν (tuned τ n l₂ P x)) =
        (xor γ (signBit τ x (a w)) && xor ν (xor (signBit τ x (a i)) (signBit τ x (a j)))) := by
    rw [tuned.face (h.sent_bit h.sel.right (h.bK.mem _) h.bK.send false) hx,
      tuned.face (h.sent_control (h.pK.mem _) h.pK.send) hx]
    simp [phaseBit,mixBit,signBit,xorDir,
      h.face.signs _ (h.eq.read_real (List.mem_map_of_mem h.sel.right)),
      h.face.signs _ (h.eq.read_real (List.mem_map_of_mem h.sel.input)),
      h.face.signs _ (h.eq.read_real (List.mem_map_of_mem h.sel.left))]
  have test : α = γ ∧ β = true ∧ ν = false := by
    apply selector_open
    intro I J Q L M N he hf
    obtain ⟨x,y,hx,hy,rest,xi,xj,xq,yi,yj,yq,see⟩ := h.sel.group.realize h.face.clean
      (by rw [← h.face.perm.length_eq];have := h.real_six;omega) I J Q L M N
    obtain ⟨hx',tx⟩ := (h.face.dom _).mp hx
    obtain ⟨hy',ty⟩ := (h.face.dom _).mp hy
    apply see
    apply (sub_target h.fit.inst h.face.sub).agree hx hy
    apply h.enough hx' hy' (tx.trans ty.symm) (fun l hl => rest l (h.face.perm.mem_iff.mp hl))
    · exact ha.agree hx' hy' (by rw [openA _ hx,openA _ hy,xi,xq,yi,yq];exact he)
    exact hb.agree hx' hy' (by rw [openB _ hx,openB _ hy,xi,xj,xq,yi,yj,yq];exact hf)
  obtain ⟨rfl,rfl,rfl⟩ := test
  refine ⟨α,h,ha.trans (Same.of_eq ?_),hb.trans (Same.of_eq ?_)⟩
  · intro x _
    rw [tuned.shift τ n e₁ σ _ α]
    simp [X,P]
  intro x _
  rw [tuned.shift τ n e₂ σ _ α]
  simp [Z,P]

end SwitchLines

namespace FaceSwitch
variable (h : FaceSwitch σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ)
include h

theorem open_bits (hx : σ.Dom x) (tx : t x = b) :
    tuned τ n e₁ (phaseBit σ δ (a i)) x = phaseBit σ δ (a i) x ∧
    tuned τ n e₂ (phaseBit σ δ (a w)) x = phaseBit σ δ (a w) x ∧
    tuned τ n l₁ (mixBit σ (a i) (a j)) x = mixBit σ (a i) (a j) x ∧
    tuned τ n l₂ (mixBit σ (a i) (a j)) x = mixBit σ (a i) (a j) x := by
  have ht := (h.face.dom _).mpr ⟨hx,tx⟩
  exact ⟨tuned.face (h.sent_bit h.sel.input (h.xJ.mem _) h.xJ.send δ) ht,
    tuned.face (h.sent_bit h.sel.right (h.bK.mem _) h.bK.send δ) ht,
    tuned.face (h.sent_control (h.pJ.mem _) h.pJ.send) ht,
    tuned.face (h.sent_control (h.pK.mem _) h.pK.send) ht⟩

theorem cube (ha : ∀ x, σ.Dom x → t x = !b →
    (tuned τ n e₁ (phaseBit σ δ (a i)) x && !tuned τ n l₁ (mixBit σ (a i) (a j)) x) =
      codeLine σ (a i) (a j) (a w) δ S₁ J₁ x)
    (hb : ∀ x, σ.Dom x → t x = !b →
    (tuned τ n e₂ (phaseBit σ δ (a w)) x && tuned τ n l₂ (mixBit σ (a i) (a j)) x) =
      codeLine σ (a i) (a j) (a w) δ S₁ K₁ x) :
    CubeCode σ t b u (a i) (a j) (a w) δ S₁ J₁ K₁ := by
  intro x y hx hy tx ty rest he hf
  exact h.enough hx hy (tx.trans ty.symm) (by simpa [or_comm,or_left_comm,or_assoc] using rest)
    (h.upper.agree hx hy (by rwa [ha _ hx tx,ha _ hy ty]))
    (h.lower'.agree hx hy (by rwa [hb _ hx tx,hb _ hy ty]))

end FaceSwitch

/-! ## The values passed by XOR and AND relays -/

def trigger (t : Sig) (b : Bool) : Sig := fun x => xor b (t x)

theorem trigger.off (h : t x = b) : trigger t b x = false := by simp [trigger,h]
theorem trigger.on (h : t x = !b) : trigger t b x = true := by simp [trigger,h]

namespace StopView
variable (h : StopView σ τ n a q t p b g H m f k)
include h

theorem match_q : Same σ.Dom (n.port q) (trigger t b) :=
  h.value.trans (Same.symm (Same.of_phase (b := b) fun _ _ => rfl))

theorem match_gate (ge : g.reads e) (ne : e ≠ q) :
    ∃ ε : Bool, Same σ.Dom (n.port g.dst)
      (fun x => trigger t b x && xor ε (n.v x e)) := by
  obtain ⟨d,w,hs⟩ := Box.on_signals (h.fit.run.sound _ h.gate) h.conj h.arg ge ne.symm
    h.match_q (Same.refl _ (n.port e))
  cases d
  · exact ⟨w,hs.trans (Same.of_eq (by intro x _;simp [Net.port,wire]))⟩
  obtain ⟨x,y,hx,hy,bx,by',diff⟩ := h.variation
  exact (diff (hs.agree hx hy (by simp [trigger.on bx,trigger.on by']))).elim

theorem switched_bit (hi : i ∈ k.X) (he : e ∈ refs H n.o) (ei : f e = some i) (hu : e ∈ n.U)
    (ne : e ≠ i) (δ : Bool) (hx : σ.Dom x) (bx : t x = !b) :
    tuned τ n e (phaseBit σ δ (a i)) x = !phaseBit σ δ (a i) x := by
  have hh := h.shift hu (h.old hi) ne (b := b) (h.cut ▸ h.routed _ he _ ei)
  have ex := hh.trans (h.match_q.xor (h.real_bit hi δ))
  have h0 := h.face.sub.dom _ (base τ)
  have z0 := trigger.off ((h.face.dom _).mp (base τ)).2
  obtain ⟨d,hd⟩ := ex.phase
  change ∀ x, σ.Dom x → n.v x e = _ at hd
  simp [tuned,hd _ h0,hd _ hx,z0,trigger.on bx]

theorem bit_shift (hi : i ∈ k.X) (he : e ∈ refs H n.o) (ei : f e = some i)
    (hu : e ∈ n.U) (δ : Bool) :
    ∃ ν : Bool, (ν = false ↔ e = i) ∧ ∀ x, σ.Dom x → t x = !b →
      tuned τ n e (phaseBit σ δ (a i)) x = xor ν (phaseBit σ δ (a i) x) := by
  by_cases ne : e = i
  · subst e
    refine ⟨false,by simp,fun x hx _ => ?_⟩
    rw [tuned.unique (h.real_bit hi δ) (h.face.sub.dom _ (base τ)) x hx,Bool.false_xor]
  exact ⟨true,by simp [ne],fun x hx bx => by rw [h.switched_bit hi he ei hu ne δ hx bx,Bool.true_xor]⟩

theorem varying_bit (hi : i ∈ k.X) (δ : Bool) : ¬Fixed τ.Dom (phaseBit σ δ (a i)) := by
  intro fix
  have he := ((h.real_bit hi δ).restrict h.face.sub.dom).fixed fix
  change Fixed τ.Dom (wire n.v i) at he
  rw [← h.val] at he
  exact h.eq.opt.nonconstant (nonconstant h.face.clean (by have := h.high;omega)) _ hi he

theorem relay_xor (rr : Relay H f C u e i) (hc : C.conj = false)
    (mark : Same σ.Dom (n.port u) S₁) (zero : S₁ τ.x0 = false)
    (S₂ : Sig) (hx : σ.Dom x) :
    tuned τ n C.dst S₂ x = xor (S₁ x) (tuned τ n e S₂ x) := by
  have eq := Box.xor_same (h.fit.run.sound _ (h.subG rr.gate)) hc rr.mark rr.arg rr.ne
  obtain ⟨d,hd⟩ := (eq.trans (mark.xor (Same.refl _ (n.port e)))).phase
  change ∀ x, σ.Dom x → n.v x C.dst = xor d (xor (S₁ x) (n.v x e)) at hd
  simp [tuned,hd _ hx,hd _ (h.face.sub.dom _ (base τ)),zero,Bool.xor_comm,Bool.xor_left_comm]

theorem relay_and (rr : Relay H f C u e i) (hc : C.conj = true)
    (mark : Same σ.Dom (n.port u) S₁) (zero : ∀ x, τ.Dom x → S₁ x = false)
    (send : Same τ.Dom (n.port i) S₂) (varies : ¬Fixed τ.Dom S₂) :
    ∃ ε, ∀ x, σ.Dom x → tuned τ n C.dst S₂ x =
      if S₁ x then ε else tuned τ n e S₂ x := by
  obtain ⟨d,w,hs⟩ := Box.on_signals (h.fit.run.sound _ (h.subG rr.gate)) hc rr.mark rr.arg rr.ne
    mark (tuned.same _ τ _ _ S₂)
  have he := (h.routed _ (h.live _ rr.gate) _ rr.out).trans send
  cases d
  · exact (varies (he.symm.fixed ((hs.restrict h.face.sub.dom).fixed
      ⟨false,fun x hx => by simp [zero _ hx]⟩))).elim
  obtain ⟨v,hv⟩ := hs.phase
  change ∀ x, σ.Dom x → n.v x C.dst = _ at hv
  refine ⟨w,fun x hx => ?_⟩
  have hh := hv _ (h.face.sub.dom _ (base τ))
  rw [zero _ (base τ),tuned.face ((h.routed _ (rr.arg.refs rr.gate _) _ rr.send).trans send) (base τ)] at hh
  change xor (xor (n.v τ.x0 C.dst) (S₂ τ.x0)) (n.v x C.dst) = _
  rw [hv _ hx,hh]
  cases S₁ x <;> simp [Bool.xor_comm,Bool.xor_left_comm]

end StopView

/-! ## The partner of the first conjunction controls the active side -/

def gateSignal (n : Net) (e : Nat) (ε : Bool) : Sig :=
  fun x => xor ε (n.v x e)

structure SwitchCore (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (u i j w c : Nat) (A B : Box) (e₁ e₂ l₁ l₂ : Nat) (δ : Bool) (e : Nat) (ε : Bool) : Prop
    extends FaceSwitch σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ where
  ge : g.reads e
  ne : e ≠ q
  signal : Same σ.Dom (n.port g.dst) (fun x => trigger t b x && gateSignal n e ε x)

namespace FaceSwitch
variable (h : FaceSwitch σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ)
include h

theorem core : ∃ e ε, SwitchCore σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε := by
  obtain ⟨e,ge,ne⟩ := h.partner_input h.gate h.arg
  obtain ⟨ε,hs⟩ := h.match_gate ge ne
  exact ⟨_,_,h,ge,ne,hs⟩

end FaceSwitch

namespace SwitchCore
variable (h : SwitchCore σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ δ e ε)
include h

theorem four : IndependentFour τ u (a i) (a j) (a w) := by
  have hf := h.sel.group
  obtain ⟨W,hw⟩ := hf.group
  refine ⟨⟨_,hw.trans (((List.Perm.swap _ _ _).cons _ |>.trans
    (List.Perm.swap _ _ _)).cons _)⟩,hf.third,hf.left,hf.right,?_⟩
  intro x hx
  have id (a b c d : Bool) (he : xor b c = xor a (!d)) : xor d b = xor a (!c) := by
    rw [Bool.xor_not, ← Bool.not_xor] at he ⊢
    rw [Bool.xor_comm b c] at he
    exact ((xor_balance _ _ _ _).mp he).symm
  exact id _ _ _ _ (hf.negative _ hx)

theorem varies_control : ¬Fixed τ.Dom (mixBit σ (a i) (a j)) := by
  rintro ⟨d,hd⟩
  obtain ⟨x,hx,xi,xj,_,_⟩ := h.four.choose h.face.clean (base τ) false (!d) false
  have eq := hd x hx
  have hi := h.face.signs _ (h.eq.read_real (List.mem_map_of_mem h.sel.input))
  have hj := h.face.signs _ (h.eq.read_real (List.mem_map_of_mem h.sel.left))
  simp only [signBit,xorDir,hi,hj] at xi xj
  simp [mixBit,signBit,xorDir,xi,xj] at eq

theorem aux_e : e ∈ n.Y := h.peak.first_aux h.balance h.front h.ge

theorem affine_e : Affine σ.Dom (gateSignal n e ε) := by
  obtain ⟨l,hl,same⟩ := h.opt.affine e (List.mem_append_right _ h.aux_e)
  exact ⟨_,hl,(Same.of_phase (b := ε) (f := gateSignal n e ε) (g := n.port e)
    (fun _ _ => rfl)).trans same⟩

theorem weights : ∃ r s h', CubeWeights σ t u (a i) (a j) (a w) δ (gateSignal n e ε) r s h' :=
  h.face.weights h.linear h.four h.affine_e δ

theorem test (hc : CubeCode σ t b u (a i) (a j) (a w) δ (gateSignal n e ε) J₁ K₁)
    (wt : CubeWeights σ t u (a i) (a j) (a w) δ (gateSignal n e ε) θ ν μ) :
    ∃ ξ, Distinguishes (Comparison.reversed σ p u (a i) (a j) (a w))
      (inCube J₁ θ ν μ ξ) (inCube K₁ θ ν μ ξ) :=
  hc.common h.face h.linear h.pivot h.odd h.four h.real_six h.affine_e wt

theorem relay_value {r l : Nat} (rr : Relay H f C g.dst l r)
    (he : Same τ.Dom (n.port r) S₁) (varies : ¬Fixed τ.Dom S₁) :
    ∃ θ, (C.conj = false → θ = true) ∧ ∀ x, σ.Dom x → t x = !b →
      tuned τ n C.dst S₁ x = controlBit C.conj θ (gateSignal n e ε x) (tuned τ n l S₁ x) := by
  have off (x) (hx : τ.Dom x) :
      (trigger t b x && gateSignal n e ε x) = false := by simp [trigger.off ((h.face.dom _).mp hx).2]
  cases eq : C.conj
  · refine ⟨true,fun _ => rfl,fun x hx tx => ?_⟩
    rw [h.relay_xor rr eq h.signal (off _ (base τ)) S₁ hx,trigger.on tx]
    cases gateSignal n e ε x <;> simp [controlBit]
  obtain ⟨θ,act⟩ := h.relay_and rr eq h.signal off he varies
  refine ⟨θ,by simp,fun x hx tx => ?_⟩
  rw [act _ hx,trigger.on tx]
  simp [controlBit]

end SwitchCore

end KnuthNet
