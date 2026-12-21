import KnuthConjecture.Network.DoubleDefect

set_option autoImplicit false

/-! # Combining the two labellings to bypass an AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n m k : Net} {x y z : Bits} {q i j p : Nat} {t : Sig}
    {b : Bool} {f : Wiring} {g A B C : Box} {u e : Nat} {H L : Program} {s : Sig} {δ ε θ : Bool}
    {t₂ : Sig} {b₂ : Bool} {p₂ : Nat} {f₂ : Wiring} {m₂ k₂ : Net}

namespace DoubleDefect
variable (h : DoubleDefect σ τ n a q t p b g H m f k y A B i j)
include h

theorem except (hc : C ∈ n.G) (ca : C ≠ A) (cb : C ≠ B) : C.valid (faceLabel τ n y) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨hl,hr⟩ := h.location hc bad
  exact hr.elim (fun cq => ca ((h.second h.left h.aq).2 _ hl cq))
    (fun cg => cb ((h.sole h.right h.bg).only _ hc cg))

theorem no_primary (he : e ∈ n.X) : ¬AndInput n e := by
  rintro ⟨C,hc,cc,ce⟩
  by_cases ca : C = A
  · subst C
    have mem := (h.full.partner h.left h.ac he ce h.aq (h.fit.run.lin.sep he h.aux).symm).1
    exact h.fit.run.chain.sep (List.mem_append_right _ h.aux) mem
  by_cases cb : C = B
  · subst C
    have ne : g.dst ≠ e := fun eq => h.fit.run.chain.sep (List.mem_append_left _ he)
      (mem_ids.mpr ⟨_,h.gate,eq⟩)
    obtain ⟨id,lo⟩ := h.full.partner h.right h.bc he ce h.bg ne
    rw [h.full.after_count id] at lo
    have := h.single
    omega
  have ⟨l,r⟩ := (h.except hc ca cb).2 cc
  have := h.flip _ he
  rcases ce with rfl|rfl <;> simp_all only [Bool.true_eq_false]

theorem twice : n.P.count q = 2 := (h.second h.left h.aq).1

theorem degree : 3 ≤ n.d q := by
  obtain ⟨_,_,hs⟩ := h.fit.run.support h.aux
  obtain ⟨_,hr,qr⟩ := List.mem_flatten.mp (hs.iso.mem h.aux)
  have := List.count_pos_iff.mpr (List.mem_flatten.mpr ⟨_,hs.row hr,qr⟩)
  rw [Net.d,Net.L,List.count_append,h.twice]
  omega

theorem next : Resolved σ n a q A :=
  h.branch h.pack h.aux h.degree (h.subG h.left) h.ac h.aq (fun no => (no h.balance).elim)

theorem reader (s : StopView σ ρ n a q t₂ p₂ b₂ A L m₂ f₂ k₂)
    (hu : u ∈ k₂.X) (hu' : AndInput k₂ u) : Continuation A L f₂ u := by
  obtain ⟨M,hm,mc,mu⟩ := hu'
  obtain ⟨e,dr⟩ := s.drive hm mu
  obtain ⟨C,hc,im,ce⟩ := dr.gate
  have cc := (Box.of_image im).2.2.2.trans mc
  have ne : e ≠ u := fun eq => h.no_primary (s.old hu) ⟨_,s.subG hc,cc,eq ▸ ce⟩
  rcases s.corrected h.max hu hc cc ce dr.send ne with hc|⟨_,adj,_⟩
  · exact hc
  have := (h.single_adjustment h.pack h.aux h.qp adj).1
  have := h.twice
  omega

theorem la_next (s : StopView σ ρ n a q t₂ p₂ b₂ A L m₂ f₂ k₂) : LA k₂ := by
  apply Classical.byContradiction
  intro no
  have sep : SeparateAnd k₂ := by
    intro M hm mc i hi mi j hj mj
    exact s.one_reader (h.reader s hi ⟨_,hm,mc,mi⟩) (h.reader s hj ⟨_,hm,mc,mj⟩)
  obtain ⟨_,_,_,_,_,_,_,sel⟩ := (s.obstructed no).closed_selector sep (s.not_ports no)
  exact sel.qj (s.one_reader (h.reader s sel.input ⟨_,sel.gate,sel.first,sel.arg⟩)
    (h.reader s sel.right ⟨_,sel.other,sel.second,sel.partner⟩))

end DoubleDefect

/-! ## The two complementary assignments agree away from the exceptional pair -/

structure DualLabels (σ τ ρ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (y : Bits) (A B : Box) (i j : Nat) (t₂ : Sig) (p₂ : Nat) (b₂ : Bool) (L : Program)
    (m₂ : Net) (f₂ : Wiring) (k₂ : Net) (z : Bits) : Prop
    extends DoubleDefect σ τ n a q t p b g H m f k y A B i j where
  side : FaceLabels σ ρ n a q t₂ p₂ b₂ A L m₂ f₂ k₂ z

theorem DoubleDefect.dual (h : DoubleDefect σ τ n a q t p b g H m f k y A B i j) :
    ∃ ρ t₂ p₂ b₂ L m₂ f₂ k₂ z, DualLabels σ τ ρ n a q t p b g H m f k y A B i j
      t₂ p₂ b₂ L m₂ f₂ k₂ z := by
  obtain ⟨_,_,_,_,_,_,_,he⟩ := h.next
  obtain ⟨_,s⟩ := he.view
  obtain ⟨_,hs⟩ := s.labels (h.la_next s)
  exact ⟨_,_,_,_,_,_,_,_,_,h,hs⟩

theorem Box.valid.zero (hc : C.valid x) (cc : C.conj = true) : x C.dst = false := by
  obtain ⟨l,r⟩ := hc.2 cc
  rw [hc.1,l,r,Bool.xor_self]

theorem Box.valid.input_zero (hc : C.valid x) (cc : C.conj = true)
    (ce : C.reads e) : x e = false := by
  obtain ⟨l,r⟩ := hc.2 cc
  rcases ce with rfl|rfl <;> assumption

namespace DualLabels
variable (h : DualLabels σ τ ρ n a q t p b g H m f k y A B i j t₂ p₂ b₂ L m₂ f₂ k₂ z)
include h

theorem g_next : g.valid (faceLabel ρ n z) :=
  h.side.valid h.gate (fun _ _ ge => h.side.even (h.full.other_even ge))

theorem g_mem : g ∈ L := by
  apply Classical.byContradiction
  intro off
  rcases h.side.earlier g h.gate off with eq|ag
  · exact h.gone (eq.symm ▸ h.left)
  exact h.distinct ((h.sole h.right h.bg).only _ (h.subG h.left) ag)

theorem b_mem : B ∈ L := by
  have one := h.sole h.right h.bg
  obtain ⟨C,hc,cg⟩ := (of_ref (h.side.live _ h.g_mem)).resolve_left one.out
  exact one.only _ (h.side.subG hc) cg ▸ hc

theorem b_next : B.valid (faceLabel ρ n z) := by
  by_cases ba : B.reads A.dst
  · have ne : g.dst ≠ A.dst := fun eq => Bool.false_ne_true
      (h.even_gate.symm.trans ((congrArg (faceLabel τ n y) eq).trans h.odd_a))
    apply h.side.valid (h.subG h.right)
    intro _ e be
    rcases h.bg.pair ba ne be with rfl|rfl
    · exact h.g_next.zero h.conj
    exact h.side.even_gate
  apply h.side.lifted h.b_mem _ ba
  exact fun bq => h.distinct ((h.second h.left h.aq).2 _ h.right bq).symm

theorem valid_next (hc : C ∈ n.G) (ca : C ≠ A) : C.valid (faceLabel ρ n z) := by
  by_cases cg : C = g
  · exact cg.symm ▸ h.g_next
  by_cases cb : C = B
  · exact cb.symm ▸ h.b_next
  by_cases cc : C.conj = true
  · have ok := h.except hc ca cb
    have cq : ¬C.reads q := fun cq => ca ((h.second h.left h.aq).2 _ (h.first h.front hc cg) cq)
    have off : ¬C.reads A.dst := fun rd => Bool.false_ne_true ((ok.input_zero cc rd).symm.trans h.odd_a)
    have mem : C ∈ L := by
      apply Classical.byContradiction
      intro nh
      have ac := (h.side.earlier _ hc nh).resolve_left ca
      have ne : q ≠ i := fun eq => Bool.false_ne_true
        (h.even_q.symm.trans ((congrArg (faceLabel τ n y) eq).trans h.odd_i))
      have neq : C.dst ≠ q := fun eq => h.fit.run.chain.sep (List.mem_append_right _ h.aux)
        (mem_ids.mpr ⟨_,hc,eq⟩)
      have eq := (h.aq.pair h.ai ne ac).resolve_left neq
      exact Bool.false_ne_true ((ok.zero cc).symm.trans ((congrArg (faceLabel τ n y) eq).trans h.odd_i))
    exact h.side.lifted mem cq off
  exact h.side.valid hc (fun e => (cc e).elim)

theorem opposite : n.v τ.x0 q ≠ n.v ρ.x0 q := by
  intro eq
  have inside (x) (hx : τ.Dom x) : ρ.Dom x := by
    have dom := h.face.sub.dom _ hx
    apply (h.side.face.dom _).mpr
    exact ⟨dom,(h.side.value.symm.agree dom h.side.left_dom
      ((h.fixed_q.eq hx (base τ)).trans eq)).trans (((h.side.face.dom _).mp (base ρ)).2)⟩
  have fix : n.v τ.x0 A.dst = n.v y A.dst :=
    h.side.fixedG.eq (inside _ (base τ)) (inside _ h.other)
  have := h.odd_a
  simp [faceLabel,xorDir,fix] at this

theorem cover (hx : σ.Dom x) : τ.Dom x ∨ ρ.Dom x := by
  by_cases eq : n.v x q = n.v τ.x0 q
  · exact .inl ((h.face.dom _).mpr ⟨hx,(h.value.symm.agree hx h.left_dom eq).trans
      (((h.face.dom _).mp (base τ)).2)⟩)
  have eq' : n.v x q = n.v ρ.x0 q := (by decide :
    ∀ a b c : Bool, a ≠ b → b ≠ c → a = c) _ _ _ eq h.opposite
  exact .inr ((h.side.face.dom _).mpr ⟨hx,(h.side.value.symm.agree hx h.side.left_dom eq').trans
    (((h.side.face.dom _).mp (base ρ)).2)⟩)

end DualLabels

/-! ## Subtract the two labellings to bypass the second AND -/

namespace DualLabels
variable (h : DualLabels σ τ ρ n a q t p b g H m f k y A B i j t₂ p₂ b₂ L m₂ f₂ k₂ z)
include h

theorem enabled (ph : ∀ x, σ.Dom x → n.v x B.dst =
    xor δ (xor ε (n.v x g.dst) && xor θ (n.v x j))) (hx : τ.Dom x) :
    xor ε (n.v x g.dst) = true := by
  cases e : xor ε (n.v x g.dst)
  · have off (u) (hu : τ.Dom u) : n.v u B.dst = δ := by
      have eq : n.v u g.dst = n.v x g.dst := h.fixedG.eq hu hx
      rw [ph _ (h.face.sub.dom _ hu),eq,e,Bool.false_and,Bool.xor_false]
    have := h.odd_b
    simp [faceLabel,xorDir,off _ (base τ),off _ h.other] at this
  rfl

theorem transmit (off : ∀ x, ρ.Dom x → s x = false) :
    B.ok σ.Dom (adjust n.v (xorDir (faceLabel τ n y) (faceLabel ρ n z)) id s) := by
  let w := xorDir (faceLabel τ n y) (faceLabel ρ n z)
  have wg : w g.dst = false := by simp [w,xorDir,h.even_gate,h.g_next.zero h.conj]
  have wb : w B.dst = true := by simp [w,xorDir,h.odd_b,h.b_next.zero h.bc]
  have wj : w j = true := by simp [w,xorDir,h.odd_j,h.b_next.input_zero h.bc h.bj]
  have ne : g.dst ≠ j := by intro eq;rw [eq,wj] at wg;contradiction
  obtain ⟨ε,θ,δ,ph⟩ := Box.and_phases (h.fit.run.sound _ (h.subG h.right)) h.bc h.bg h.bj ne
  let v := adjust n.v w id s
  have op : Op σ.Dom true (wire v g.dst) (wire v j) (wire v B.dst) := by
    refine ⟨ε,θ,Same.of_phase (b := δ) ?_⟩
    intro x hx
    simp only [wire,v,adjust,id_eq,wg,wb,wj,Bool.and_true,Bool.and_false,Bool.xor_false,ph x hx]
    rcases h.cover hx with tx|rx
    · simp [h.enabled ph tx]
    simp [off _ rx]
  change B.ok σ.Dom v
  rw [Box.ok,h.bc]
  rcases Box.inputs h.bg h.bj ne with ⟨eq,eq'⟩|⟨eq,eq'⟩ <;> rw [eq,eq']
  · exact op
  exact op.swap

theorem impossible : False := by
  let w := xorDir (faceLabel τ n y) (faceLabel ρ n z)
  let d := xor (n.v ρ.x0 A.dst) (n.v ρ.x0 q)
  let s : Sig := fun x => xor (n.v x A.dst) (xor d (n.v x q))
  have off (x) (hx : ρ.Dom x) : s x = false := by
    have ha : n.v x A.dst = n.v ρ.x0 A.dst := h.side.fixedG.eq hx (base ρ)
    have hq : n.v x q = n.v ρ.x0 q := h.side.fixed_q.eq hx (base ρ)
    simp [s,d,ha,hq]
  have wq : w q = false := by simp [w,xorDir,h.even_q,h.side.even_q]
  have wa : w A.dst = true := by simp [w,xorDir,h.odd_a,h.side.even_gate]
  have wo : w n.o = false := by simp [w,xorDir,h.output,h.side.output]
  have rows (r) (hr : r ∈ n.R) : parityOver r w = false := by
    unfold w xorDir
    rw [parityOver_xor,h.zeros hr,h.side.zeros hr,Bool.xor_self]
  let v := adjust n.v w id s
  apply h.opt.no_duplicate (v := v) (nonconstant h.inst (by have := h.big;omega)) (h.subG h.left) h.aq
  · intro l hl
    have wl : w l = false := by simp [w,xorDir,h.flip _ hl,h.side.flip _ hl]
    exact Same.of_eq (fun x _ => by simp [v,adjust,Net.port,wire,wl])
  · intro r hr
    obtain ⟨b,hb⟩ := h.fit.run.holds _ hr
    refine ⟨b,fun x hx => ?_⟩
    have eq : parityOver r (n.v x) = b := hb x hx
    change parityOver r (adjust n.v w id s x) = b
    unfold adjust
    cases s x <;> simp [parityOver_xor,rows _ hr,eq]
  · have same : wire v n.o = n.port n.o := by funext x;simp [wire,v,adjust,Net.port,wo]
    rw [same]
    exact h.fit.run.result
  · apply Same.of_phase (b := d)
    intro x _
    simp [wire,v,adjust,wq,wa,s]
  intro C hc ca
  by_cases cb : C = B
  · subst C;exact h.transmit off
  exact ((h.except hc ca cb).combine (h.valid_next hc ca)).adjusted
    (h.fit.run.sound _ hc) (fun _ hx => hx)

end DualLabels

theorem FrontStop.impossible (h : FrontStop σ τ n a q t p b g H m f k) : False := by
  obtain ⟨_,hh⟩ := h.front_labels
  obtain ⟨_,_,_,_,hd⟩ := hh.double
  obtain ⟨_,_,_,_,_,_,_,_,_,hl⟩ := hd.dual
  exact hl.impossible

theorem Peak.unbalanced (h : Peak σ n a) : ¬Balanced σ := by
  intro hb
  obtain ⟨_,fg⟩ := h.first
  obtain ⟨_,_,_,_,_,_,_,_,_,hs⟩ := h.block hb fg
  exact hs.impossible

#print axioms Peak.unbalanced

end KnuthNet
