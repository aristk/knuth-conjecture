import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.SwitchCore
import KnuthConjecture.Network.SymbolicCodes

set_option autoImplicit false

/-! # The two relays feeding a selector -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {X : List Nat} {q i j p : Nat} {t : Sig}
    {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat} {G H : Program} {o : Nat}
    {F : Int} {e₁ e₂ : Nat} {δ : Bool}

theorem Box.reads.stays (im : A.image f = some B) (ae : A.reads e) : f e ≠ none := by
  obtain ⟨ea,eb,_⟩ := Box.of_image im
  rcases ae with rfl|rfl <;> simp [*]

namespace FrontStop
variable (h : FrontStop σ τ n a q t p b g H m f k)
include h

theorem before_second (hi : i ∈ k.X) (rr : Relay H f C q e i) :
    ∃ D u, D.dst = e ∧ Relay H f D g.dst u i := by
  have he := rr.arg.refs rr.gate n.o
  have ne : e ∉ n.U := by
    intro hu
    have mem (w) (hw : C.reads w) : w ∈ n.U := by
      rcases rr.mark.pair rr.arg rr.ne hw with rfl | rfl
      · exact List.mem_append_right _ h.aux
      exact hu
    have hl := mem _ (.inl rfl)
    have hr := mem _ (.inr rfl)
    have fg : FirstAnd n C := ⟨h.subG rr.gate,h.pack C (h.subG rr.gate) hl hr,hl,hr⟩
    exact h.is_odd hi he rr.send (h.peak.first_even h.balance fg rr.arg)
  rcases h.passes_input hi he rr.send ne with ⟨D,u,ed,dr⟩ | pass
  · have eq := (h.one_pass rr dr).1
    exact (h.chain.no_loop rr.gate (eq.symm ▸ (ed.symm ▸ rr.arg : C.reads D.dst))).elim
  exact pass

theorem before_main (hi : i ∈ k.X) (rr : Relay H f C g.dst e i) : e ∈ n.U := by
  apply Classical.byContradiction
  intro ne
  rcases h.passes_input hi (rr.arg.refs rr.gate _) rr.send ne with ⟨D,_,ed,dr⟩ | ⟨D,_,ed,dr⟩
  · obtain ⟨A,_,ea,ar⟩ := h.before_second hi dr
    have eq := (h.main_pass rr ar).1
    exact h.chain.no_cycle dr.gate rr.gate (ed.symm ▸ rr.arg)
      (eq.symm ▸ (ea.symm ▸ dr.arg : D.reads A.dst))
  have eq := (h.main_pass rr dr).1
  exact h.chain.no_loop rr.gate (eq.symm ▸ (ed.symm ▸ rr.arg : C.reads D.dst))

theorem main_adjustment (hi : i ∈ k.X) (rr : Relay H f C g.dst e i) (hc : C.conj = true) :
    Adjustable σ n q e := by
  apply h.change hi (rr.arg.refs rr.gate _) rr.send (h.before_main hi rr) _
    ⟨_,h.subG rr.gate,hc,rr.arg⟩
  rintro rfl
  have := (h.partner rr.gate hc (h.old hi) rr.arg rr.mark rr.ne).2
  rw [h.after_count (mem_ids.mpr ⟨_,h.gate,rfl⟩)] at this
  have := h.single
  omega

theorem main_xor (hi : i ∈ k.X) (rr : Relay H f C g.dst e i)
    (spare : 2 ≤ n.P.count q ∨ ∃ l j A, Adjustable σ n q l ∧ Drive H f A l j) :
    C.conj = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  have adj := h.main_adjustment hi rr hc
  obtain ⟨ct,only⟩ := h.single_adjustment h.pack h.aux h.qp adj
  rcases spare with hp|⟨l,j,A,other,dr⟩
  · omega
  obtain rfl := only other
  obtain ⟨_,pe⟩ := adj.2.1
  obtain ⟨D,hd,im,de⟩ := dr.gate
  have eq := (sole_of_count (h.subG rr.gate) rr.arg (o := n.o)
    (by rw [← count_ports (List.mem_append_right n.X pe.aux)];exact pe.port)).only _ (h.subG hd) de
  exact Box.reads.stays im (eq.symm ▸ rr.mark) h.marked

theorem main_signal (hi : i ∈ k.X) (rr : Relay H f C g.dst e i)
    (he : e₁ ∉ n.U) (hr : e₁ ∈ refs H n.o) (ei : f e₁ = some i) :
    e₁ = C.dst ∨ ∃ D, D.dst = e₁ ∧ Relay H f D q C.dst i := by
  rcases h.passes_input hi hr ei he with ⟨D,_,ed,dr⟩|⟨D,_,ed,dr⟩
  · obtain ⟨A,_,ea,ar⟩ := h.before_second hi dr
    exact .inr ⟨_,ed,((congrArg Box.dst (h.main_pass rr ar).1).trans ea).symm ▸ dr⟩
  exact .inl (ed.symm.trans (congrArg Box.dst (h.main_pass dr rr).1))

end FrontStop

/-! ## A relay on the last line must also supply the other AND -/

theorem Drive.unique (di : Drive H f A e i) (dj : Drive H f A u i) (ch : Chain X H o)
    (diff : A.a ≠ A.b) : e = u := by
  obtain ⟨C,_,im,ce,cu⟩ := di.joint dj ch
  obtain ⟨ea,eb,_⟩ := Box.of_image im
  rcases ce with rfl|rfl <;> rcases cu with rfl|rfl
  · rfl
  · exact (diff ((Option.some.inj (ea.symm.trans di.send)).trans
      (Option.some.inj (dj.send.symm.trans eb)))).elim
  · exact (diff ((Option.some.inj (ea.symm.trans dj.send)).trans
      (Option.some.inj (di.send.symm.trans eb)))).elim
  rfl

namespace SwitchLines
variable (h : SwitchLines σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂)
include h

theorem no_main_control (off : e₁ ∉ n.U) (rr : Relay H f C g.dst e c) : False :=
  h.sel.xq (h.one_reader rr.reader (h.from_reader off))

theorem feeds_second (off : e₁ ∉ n.U) (rr : Relay H f C q e c) (ed : C.dst = l₂) :
    l₁ = l₂ := by
  obtain ⟨D,hd,id,dl⟩ := h.pK.gate
  have two := h.two_uses (h.straight (.inr (by have := (h.second rr.gate rr.mark).1;omega)))
  apply Classical.byContradiction
  intro ne
  have only : Sole H n.o l₂ D := by
    refine ⟨fun eq => h.sel.off (Option.some.inj (h.pK.send.symm.trans (eq.symm ▸ h.out'))),?_⟩
    intro E he el
    have stays (l) (hl : E.reads l) : f l ≠ none := by
      intro none'
      obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp (h.kept E he)
      obtain ⟨d,rd⟩ := h.relay he hl none' hv
      have neq : l ≠ l₂ := by rintro rfl;rw [h.pK.send] at none';contradiction
      have eq := hl.eq rd.arg el rd.ne neq
      subst d
      have vc := Option.some.inj (rd.send.symm.trans h.pK.send)
      subst v
      rcases h.marks _ (hl.refs he _) none' with rfl|rfl
      · have loop := (congrArg Box.dst (h.one_pass rd rr).1).trans ed
        exact h.chain.no_loop he (loop.symm ▸ el)
      exact h.no_main_control off rd
    obtain ⟨a,ea⟩ := Option.ne_none_iff_exists'.mp (stays _ (.inl rfl))
    obtain ⟨b,eb⟩ := Option.ne_none_iff_exists'.mp (stays _ (.inr rfl))
    let F := {E with a := a,b := b}
    have im : E.image f = some F := by simp [Box.image,ea,eb,F]
    have mem : F ∈ k.G := by rw [h.gates];exact List.mem_filterMap.mpr ⟨_,he,im⟩
    rcases h.sel.readers F mem (Box.reads.push im el h.pK.send) with eq|eq
    · exact (ne (h.pJ.unique ⟨h.pK.send,_,he,eq ▸ im,el⟩ h.chain
        (h.eq.opt.different (nonconstant h.face.clean (by have := h.high;omega)) _ h.sel.gate))).elim
    exact h.chain.same_box he hd ((congrArg Box.dst eq).trans (Box.of_image id).2.2.1.symm)
  have := only.bound h.chain hd (h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ (h.subG hd))
  omega

theorem affine_control (off : e₁ ∉ n.U) (hc : c ∈ k.U) :
    l₁ = l₂ ∧ ∃ C l, C.dst = l₂ ∧ Relay H f C q l c ∧ C.conj = true := by
  rcases h.source (h.pK.mem _) h.pK.send with he | he | ⟨C,l,ed,rr⟩ | ⟨_,_,_,rr⟩
  · exact (h.last_internal he.1).elim
  · exact (h.eq.fit.run.chain.sep hc he.2).elim
  · have hl : l ∈ n.U := by
      rcases h.source (rr.arg.refs rr.gate _) rr.send with he|he|⟨D,_,eq,dr⟩|⟨_,_,_,dr⟩
      · exact he.1
      · exact (h.eq.fit.run.chain.sep hc he.2).elim
      · have loop := (congrArg Box.dst (h.one_pass rr dr).1).trans eq
        exact (h.chain.no_loop rr.gate (loop.symm ▸ rr.arg)).elim
      exact (h.no_main_control off dr).elim
    have mem (w) (hw : C.reads w) : w ∈ n.U :=
      (rr.mark.pair rr.arg rr.ne hw).elim
        (fun eq => eq.symm ▸ List.mem_append_right _ h.aux) (fun eq => eq.symm ▸ hl)
    exact ⟨h.feeds_second off rr ed,_,_,ed,rr,h.pack _ (h.subG rr.gate)
      (mem _ (.inl rfl)) (mem _ (.inr rfl))⟩
  exact (h.no_main_control off rr).elim

end SwitchLines

/-! ## Obstructions for a selector with a blocked or adjusted input -/

def through (α stop side : Bool) (E X : Bool) : Bool :=
  controlBit stop side E (xor α X)

def correctedJ (α stop side : Bool) : Bool → CodeBit :=
  fun E x a _ => !x && !through α stop side E (xor x a)

def correctedK (α stop side : Bool) : Bool → CodeBit :=
  fun E x a b => b && through α stop side E (xor x a)

theorem no_corrected (d α stop side r s h e : Bool) :
    ¬Distinguishes d (inCube (correctedJ α stop side) r s h e)
      (inCube (correctedK α stop side) r s h e) := by
  -- At x=1, b=0 both gates are blocked. The quartet must be even.
  intro test
  have even : d = false := by
    rw [← Bool.not_eq_true]
    intro odd
    exact test.middle (i := true) (q := false) odd.symm
      (by simp [inCube, correctedJ]) (by simp [inCube, correctedK])
  subst d
  let T (x a b : Bool) := through α stop side (cubic r s h e x a b) (xor x a)
  change Distinguishes false (fun x a b => !x && !T x a b) (fun x a b => b && T x a b) at test
  -- The two extreme sums need codes 10 and 01, since 00 is already
  -- used by a mixed quartet. But a mixed quartet with x=0, b=1 must
  -- also receive one of these two codes.
  have lo : T false false false = false := by
    rw [← Bool.not_eq_true]
    intro block
    exact test.left (j := false) (q := false) rfl (by simp [block]) rfl
  have hi : T true true true = true := by
    rw [← Bool.not_eq_false]
    intro block
    exact test.right (i := true) (j := true) rfl rfl (by simp [block])
  cases edge : T false true true
  · have sum := test false false false false true true (by simp [lo, edge]) (by simp [edge])
    change (4 : Int) = 0 at sum
    omega
  exact test.left (j := true) (q := true) rfl (by simp [edge]) (by simp [hi, edge])

theorem Distinguishes.zero_slice {F G : CodeBit} (hf : Distinguishes δ F G)
    (hg : ∀ i j, G i j false = false) :
    xor (F false false false) (F false true false) ≠
      xor (F true false false) (F true true false) := by
  -- The exceptional sum occurs exactly at (δ,δ). Its row changes
  -- value, while the other row is constant because F is a bit.
  have unique (i j) (he : F i j false = F δ δ false) : i = δ ∧ j = δ := by
    have hs := hf i j false δ δ false he ((hg i j).trans (hg δ δ).symm)
    cases δ
    · by_cases h : Restriction.agree3 i j false = true
      · simp [Restriction.agree3] at h
        exact ⟨h.1.trans h.2, h.2⟩
      rw [fourSum.positive, fourSum.positive, ite_eq_right h] at hs
      simp [Restriction.agree3, signZ] at hs
    · by_cases h : major i j false = true
      · simpa [major] using h
      rw [fourSum.major, fourSum.major, Bool.eq_false_iff.mpr h] at hs
      simp [major, signZ] at hs
  have off (j) : F (!δ) j false ≠ F δ δ false :=
    fun e => (show (!δ) ≠ δ by simp) (unique _ _ e).1
  let D (i : Bool) := xor (F i false false) (F i true false)
  have flat : D (!δ) = false := by
    unfold D
    rw [same_other (off true) (off false), Bool.xor_self]
  have along (u : Bool → Bool) (e : u false = u true) : u δ = u (!δ) := by
    cases δ
    · exact e
    · exact e.symm
  intro eq
  have constant := bxor_false145 ((along D eq).trans flat)
  have bad := along (fun j => F δ j false) constant
  exact (show (!δ) ≠ δ by simp) (unique _ _ bad.symm).2

theorem flat_slice (r s h e α β γ : Bool) :
    let F := fun x a => α && xor β (xor (cubic r s h e x a false) (xor x (γ && a)))
    xor (F false false) (F false true) = xor (F true false) (F true true) := by
  intro F
  have diff (x) : xor (F x false) (F x true) = (α && xor s γ) := by
    unfold F cubic
    rw [← Bool.and_xor_distrib_left,xor_cancel_phase,xor_exchange,
      xor_cancel_phase,xor_cancel_phase,xor_cancel_phase]
    simp
  rw [diff,diff]

theorem no_depends_a (d α : Bool) {F G : CodeBit} (hf : Distinguishes d F G)
    (left : ∀ x a b, xor α a = true → F x a b = false)
    (right : ∀ x a b, xor α a = true → G x a b = b) : False := by
  have eq (b : Bool) : fourSum d false (!α) b = fourSum d true (!α) b := by
    have e : xor α (!α) = true := by simp
    apply hf
    · rw [left _ _ _ e,left _ _ _ e]
    rw [right _ _ _ e,right _ _ _ e]
  have value (a : Bool) :
      fourSum d a (!α) (xor d (!α)) =
        signZ a + (signZ a + (signZ (!α) + signZ (xor d (!α)))) := by
    have same : fourth d a (!α) (xor d (!α)) = a := by
      simp [fourth,Bool.xor_left_comm,Bool.xor_comm]
    rw [fourSum,same]
  have clash := eq (xor d (!α))
  rw [value,value] at clash
  have ne : signZ false ≠ signZ true := by decide
  omega

end KnuthNet
