import KnuthConjecture.Network.BlockSelector

set_option autoImplicit false

/-! # Locating the reader inside a selector -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {r : Row} {q i j p : Nat} {t : Sig}
    {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ l₂ : Nat} {H : Program} {o : Nat} {s : Sig}
    {U : List Nat} {e₁ e₂ : Nat}

/-- The occurrence of i in B was the occurrence of e in the preimage gate. -/
structure Drive (H : Program) (f : Wiring) (B : Box) (e i : Nat) : Prop where
  send : f e = some i
  gate : ∃ C ∈ H, C.image f = some B ∧ C.reads e

namespace Drive

theorem mem (h : Drive H f B e i) (o : Nat) : e ∈ refs H o := by
  obtain ⟨_,hc,_,he⟩ := h.gate
  exact he.refs hc o

theorem ne (h : Drive H f B e i) (h' : Drive H f B u j) (ne : i ≠ j) : e ≠ u :=
  fun eq => ne (Option.some.inj (h.send.symm.trans (eq.symm ▸ h'.send)))

theorem joint (h : Drive H f B e i) (h' : Drive H f B u j) (hc : Chain U H o) :
    ∃ C ∈ H, C.image f = some B ∧ C.reads e ∧ C.reads u := by
  obtain ⟨C,hC,im,ce⟩ := h.gate
  obtain ⟨D,hD,id,du⟩ := h'.gate
  have eq := hc.same_box hD hC ((Box.of_image id).2.2.1.trans (Box.of_image im).2.2.1.symm)
  exact ⟨_,hC,im,ce,eq ▸ du⟩

end Drive

namespace StopView
variable (h : StopView σ τ n a q t p b g H m f k)
include h

theorem drive (hb : B ∈ k.G) (bi : B.reads i) : ∃ e, Drive H f B e i := by
  obtain ⟨C,hc,im⟩ := h.lift hb
  obtain ⟨_,ce,ei⟩ := Box.reads.preimage im bi
  exact ⟨_,ei,_,hc,im,ce⟩

theorem and_drive (dr : Drive H f B e i) (hc : B.conj = true) : AndInput n e := by
  obtain ⟨C,hC,im,ce⟩ := dr.gate
  exact ⟨_,h.subG hC,(Box.of_image im).2.2.2.trans hc,ce⟩

theorem original_and {t' : Sig} (di : Drive H f B e i) (dj : Drive H f B u j) (hc : B.conj = true)
    (ne : i ≠ j) (hs : Same σ.Dom (n.port e) s) (ht : Same σ.Dom (n.port u) t') :
    ∃ α β : Bool, Same σ.Dom (n.port B.dst) (fun v => xor α (s v) && xor β (t' v)) := by
  obtain ⟨C,hC,im,ce,cu⟩ := di.joint dj h.chain
  rw [← (Box.of_image im).2.2.1]
  exact Box.on_signals (h.fit.run.sound _ (h.subG hC)) ((Box.of_image im).2.2.2.trans hc)
    ce cu (di.ne dj ne) hs ht

theorem original_xor (di : Drive H f B e i) (dj : Drive H f B u j) (hc : B.conj = false)
    (ne : i ≠ j) : Same σ.Dom (n.port B.dst) (fun v => xor (n.v v e) (n.v v u)) := by
  obtain ⟨C,hC,im,ce,cu⟩ := di.joint dj h.chain
  rw [← (Box.of_image im).2.2.1]
  exact Box.xor_same (h.fit.run.sound _ (h.subG hC)) ((Box.of_image im).2.2.2.trans hc)
    ce cu (di.ne dj ne)

theorem retained (ha : A ∈ H) (im : A.image f = some B) : f B.dst = some B.dst := by
  obtain ⟨ea,eb,ed,_⟩ := Box.of_image im
  have st := h.action _ ha
  rw [← ed]
  simpa only [Box.step,ea,eb] using st

end StopView

namespace FrontStop
variable (h : FrontStop σ τ n a q t p b g H m f k)
include h

theorem nonlinear (di : Drive H f B e i) (dj : Drive H f B u j) (ne : i ≠ j)
    (hi : i ∈ k.X) (he : e ∈ n.U) : u ∉ n.U := by
  intro hu
  obtain ⟨C,hc,im,ce,cu⟩ := di.joint dj h.chain
  have mem (d) (hd : C.reads d) : d ∈ n.U :=
    (ce.pair cu (di.ne dj ne) hd).elim (fun eq => eq.symm ▸ he) (fun eq => eq.symm ▸ hu)
  have fg : FirstAnd n C := ⟨h.subG hc,h.pack _ (h.subG hc) (mem _ (.inl rfl)) (mem _ (.inr rfl)),
    mem _ (.inl rfl),mem _ (.inr rfl)⟩
  exact h.is_odd hi (di.mem _) di.send (h.peak.first_even h.balance fg ce)

theorem wide_partner (di : Drive H f B i i) (dj : Drive H f B u j) (ne : i ≠ j)
    (hi : i ∈ k.X) (hc : B.conj = true) : 2 ≤ (refs H n.o).count u := by
  obtain ⟨C,hC,im,ci,cu⟩ := di.joint dj h.chain
  exact (h.partner hC ((Box.of_image im).2.2.2.trans hc) (h.old hi) ci cu (di.ne dj ne).symm).2

end FrontStop

/-! ## Following a wire past the two marked signals -/

structure Relay (H : Program) (f : Wiring) (A : Box) (r e i : Nat) : Prop where
  gate : A ∈ H
  mark : A.reads r
  arg : A.reads e
  ne : r ≠ e
  send : f e = some i
  out : f A.dst = some i

namespace StopView
variable (h : StopView σ τ n a q t p b g H m f k)
include h

theorem relay {p' : Nat} (ha : A ∈ H) (ar : A.reads p') (hr : f p' = none) (ai : f A.dst = some i) :
    ∃ e, Relay H f A p' e i := by
  obtain ⟨e,ae,ne⟩ := h.partner_input (h.subG ha) ar
  refine ⟨_,ha,ar,ae,ne.symm,?_,ai⟩
  have st := h.action _ ha
  rcases Box.inputs ar ae ne.symm with ⟨a,b⟩|⟨b,a⟩ <;>
    cases eq : f e <;> simp [Box.step,a,b,hr,eq,ai] at st ⊢ <;> grind

theorem affine_dest (he : e ∈ n.U) (hr : e ∈ refs H n.o) (ei : f e = some i) :
    i ∈ k.U := by
  have hu := h.arrives _ (mem_ports.mpr ⟨hr,he⟩) i ei
  apply (List.mem_append.mp (h.eq.opt.run.chain.cover _ (h.no_loss he hr ei))).resolve_right
  rw [h.glue.gates]
  exact h.run.chain.sep hu

theorem source (hr : e ∈ refs H n.o) (ei : f e = some i) :
    (e ∈ n.U ∧ i ∈ k.U) ∨ (e = i ∧ i ∈ ids k.G) ∨
    (∃ A u, A.dst = e ∧ Relay H f A q u i) ∨
    ∃ A u, A.dst = e ∧ Relay H f A g.dst u i := by
  rcases List.mem_append.mp (h.chain.cover _ hr) with hu|hid
  · rcases List.mem_cons.mp hu with rfl | hu
    · rw [h.marked] at ei;contradiction
    exact .inl ⟨hu,h.affine_dest hu hr ei⟩
  obtain ⟨A,ha,rfl⟩ := mem_ids.mp hid
  right
  by_cases mark : ∃ w, A.reads w ∧ f w = none
  · obtain ⟨w,aw,ew⟩ := mark
    obtain ⟨u,relay⟩ := h.relay ha aw ew ei
    rcases h.marks _ (aw.refs ha _) ew with rfl|rfl
    · exact .inr (.inl ⟨_,_,rfl,relay⟩)
    exact .inr (.inr ⟨_,_,rfl,relay⟩)
  have ex (w) (aw : A.reads w) := Option.ne_none_iff_exists'.mp
    (show f w ≠ none from fun e => mark ⟨_,aw,e⟩)
  obtain ⟨c,ea⟩ := ex _ (.inl rfl)
  obtain ⟨d,eb⟩ := ex _ (.inr rfl)
  have im : A.image f = some {A with a := c,b := d} := by simp [Box.image,ea,eb]
  have eq := Option.some.inj ((h.retained ha im).symm.trans ei)
  exact .inl ⟨eq,mem_ids.mpr ⟨_,h.gates.symm ▸ List.mem_filterMap.mpr ⟨_,ha,im⟩,eq⟩⟩

theorem passes_input (hi : i ∈ k.X) (hr : e ∈ refs H n.o) (ei : f e = some i)
    (ne : e ∉ n.U) :
    (∃ A u, A.dst = e ∧ Relay H f A q u i) ∨ ∃ A u, A.dst = e ∧ Relay H f A g.dst u i := by
  rcases h.source hr ei with he | he | he
  · exact (ne he.1).elim
  · exact (h.eq.fit.run.chain.sep (List.mem_append_left _ hi) he.2).elim
  exact he

theorem one_pass (ra : Relay H f A q e i) (rb : Relay H f B q u j) : A = B ∧ i = j := by
  have eq := (h.second rb.gate rb.mark).2 _ ra.gate ra.mark
  exact ⟨eq,Option.some.inj (ra.out.symm.trans (eq.symm ▸ rb.out))⟩

theorem main_pass (ra : Relay H f A g.dst e i) (rb : Relay H f B g.dst u j) :
    A = B ∧ i = j := by
  have eq := (h.sole rb.gate rb.mark).only _ (h.subG ra.gate) ra.mark
  exact ⟨eq,Option.some.inj (ra.out.symm.trans (eq.symm ▸ rb.out))⟩

end StopView

theorem Relay.reader (ra : Relay H f A g.dst e i) : Continuation g H f i :=
  ⟨_,ra.gate,ra.mark,ra.out⟩

/-! ## The reader of the blocked conjunction lies inside the selector -/

structure SwitchLines (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (u i j w c : Nat) (A B : Box) (e₁ e₂ l₁ l₂ : Nat) : Prop
    extends BlockSelector σ τ n a q t p b g H m f k u i j w c A B where
  xJ : Drive H f A e₁ i
  bK : Drive H f B e₂ w
  pJ : Drive H f A l₁ c
  pK : Drive H f B l₂ c

namespace BlockSelector
variable (h : BlockSelector σ τ n a q t p b g H m f k u i j w c A B)
include h

theorem lines : ∃ e₁ e₂ l₁ l₂, SwitchLines σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂ := by
  obtain ⟨_,xJ⟩ := h.drive h.sel.gate h.sel.arg
  obtain ⟨_,bK⟩ := h.drive h.sel.other h.sel.partner
  obtain ⟨_,pJ⟩ := h.drive h.sel.gate h.sel.control
  obtain ⟨_,pK⟩ := h.drive h.sel.other h.sel.test
  exact ⟨_,_,_,_,h,xJ,bK,pJ,pK⟩

theorem control_ne : c ∉ k.X := by
  intro hc
  exact h.sel.xq (h.sel.separate A h.sel.gate h.sel.first _ hc h.sel.control _ h.sel.input h.sel.arg)

theorem control : c ∈ k.U ∨ ∃ C ∈ k.G, C.dst = c ∧ C.conj = false ∧ C.reads i ∧ C.reads j := by
  rcases h.sel.mixer with ⟨C,hc,eq,ci,cj⟩ | ⟨r,hr,pe⟩
  · exact .inr ⟨_,hc,eq,Bool.eq_false_iff.mpr (fun e => h.sel.qi
      (h.sel.separate _ hc e _ h.sel.input ci _ h.sel.left cj)),ci,cj⟩
  exact .inl (h.eq.fit.run.lin.rows _ (List.mem_flatten.mpr ⟨_,hr,pe.mem_iff.mpr (by simp)⟩))

theorem inside_mix (hc : C ∈ k.G) (ci : C.reads i) (cj : C.reads j) :
    Continuation g H f i ∨ Continuation g H f j := by
  obtain ⟨e,di⟩ := h.drive hc ci
  obtain ⟨_,dj⟩ := h.drive hc cj
  by_cases hx : e ∈ n.U
  · exact .inr (h.via h.max h.sel.left (dj.mem _) dj.send
      (h.nonlinear di dj h.sel.qi h.sel.input hx))
  exact .inl (h.via h.max h.sel.input (di.mem _) di.send hx)

end BlockSelector

namespace SwitchLines
variable (h : SwitchLines σ τ n a q t p b g H m f k u i j w c A B e₁ e₂ l₁ l₂)
include h

theorem initial (he : e₁ ∈ n.U) : Adjustable σ n q e₁ := by
  apply h.change h.sel.input (h.xJ.mem _) h.xJ.send he _ (h.and_drive h.xJ h.sel.first)
  obtain ⟨D,hd,im,de⟩ := h.xJ.gate
  rintro rfl
  have := (h.stayed h.sel.input hd ((Box.of_image im).2.2.2.trans h.sel.first) de im).1
  have := h.sel.twice
  omega

theorem from_reader (he : e₁ ∉ n.U) : Continuation g H f i :=
  h.via h.max h.sel.input (h.xJ.mem _) h.xJ.send he

theorem no_second (he : e₁ ∈ n.U) (hc : C ∈ H) : ¬C.reads q := by
  intro cq
  have := (h.single_adjustment h.pack h.aux h.qp (h.initial he)).1
  have := (h.second hc cq).1
  omega

theorem left_control (he : e₁ ∈ n.U) (hc : c ∈ k.U) :
    ∃ C e, C.dst = l₁ ∧ Relay H f C g.dst e c := by
  rcases h.source (h.pJ.mem _) h.pJ.send with hl | hl | ⟨_,_,_,rel⟩ | hl
  · exact (h.nonlinear h.xJ h.pJ h.sel.xq.symm h.sel.input he hl.1).elim
  · exact (h.eq.fit.run.chain.sep hc hl.2).elim
  · exact (h.no_second he rel.gate rel.mark).elim
  exact hl

theorem inside : Continuation g H f i ∨ Continuation g H f j ∨ Continuation g H f c := by
  by_cases he : e₁ ∈ n.U
  · rcases h.control with hc|⟨_,hc,_,_,ci,cj⟩
    · obtain ⟨_,_,_,rel⟩ := h.left_control he hc
      exact .inr (.inr rel.reader)
    exact (h.inside_mix hc ci cj).imp_right Or.inl
  exact .inl (h.from_reader he)

theorem last_initial : e₂ ∈ n.U := by
  apply Classical.byContradiction
  intro he
  have via := h.via h.max h.sel.right (h.bK.mem _) h.bK.send he
  rcases h.inside with hx|hx|hx
  · exact h.sel.qj (h.one_reader hx via)
  · exact h.sel.ij (h.one_reader hx via)
  exact h.sel.xj (h.one_reader hx via)

theorem last_internal : l₂ ∉ n.U :=
  h.nonlinear h.bK h.pK h.sel.xj.symm h.sel.right h.last_initial

theorem last_shift (ne : e₂ ≠ w) : Adjustable σ n q e₂ :=
  h.change h.sel.right (h.bK.mem _) h.bK.send h.last_initial ne (h.and_drive h.bK h.sel.second)

theorem straight (he : e₁ ∈ n.U ∨ 2 ≤ n.P.count q) : e₂ = w := by
  apply Classical.byContradiction
  intro ne
  have adj := h.last_shift ne
  rcases he with he | he
  · exact h.sel.qj (h.one_extra (.inl ⟨_,h.initial he,h.xJ.send⟩)
      (.inl ⟨_,adj,h.bK.send⟩))
  have := (h.single_adjustment h.pack h.aux h.qp adj).1
  omega

theorem two_uses (he : e₂ = w) : 2 ≤ (refs H n.o).count l₂ := by
  subst e₂
  exact h.wide_partner h.bK h.pK h.sel.xj.symm h.sel.right h.sel.second

end SwitchLines

end KnuthNet
