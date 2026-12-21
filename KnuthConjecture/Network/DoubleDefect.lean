import KnuthConjecture.Network.SwitchFinish

set_option autoImplicit false

/-! # Two distinct AND gates obstruct the lift of a labelling -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {y : Bits} {r : Row} {q i j p : Nat}
    {t : Sig} {b : Bool} {f : Wiring} {g A B : Box} {e : Nat} {H : Program}

def faceLabel (τ : State145) (n : Net) (y : Bits) : Bits := xorDir (n.v τ.x0) (n.v y)

structure FaceLabels (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (y : Bits) : Prop extends StopView σ τ n a q t p b g H m f k where
  la : LA k
  other : τ.Dom y
  same : target σ τ.x0 = target σ y
  flip : ∀ i ∈ n.X, faceLabel τ n y i = true

theorem StopView.labels (h : StopView σ τ n a q t p b g H m f k) (la : LA k) :
    ∃ y, FaceLabels σ τ n a q t p b g H m f k y := by
  obtain ⟨y,hy,eq,flip⟩ := h.pair
  exact ⟨_,h,la,hy,eq,flip⟩

namespace FaceLabels
variable (h : FaceLabels σ τ n a q t p b g H m f k y)
include h

theorem left_dom : σ.Dom τ.x0 := h.face.sub.dom _ (base τ)

theorem right_dom : σ.Dom y := h.face.sub.dom _ h.other

theorem output : faceLabel τ n y n.o = false :=
  (h.fit.run.result.diff h.left_dom h.right_dom).symm.trans (by rw [h.same,Bool.xor_self])

theorem zeros (hr : r ∈ n.R) : parityOver r (faceLabel τ n y) = false :=
  h.fit.run.holds.diff h.left_dom h.right_dom hr

theorem fixed_q : Fixed τ.Dom (n.port q) := h.cut.symm ▸ h.fixed b

theorem even_q : faceLabel τ n y q = false := by
  have he : n.v τ.x0 q = n.v y q := h.fixed_q.eq (base _) h.other
  simp [faceLabel,xorDir,he]

theorem even_gate : faceLabel τ n y g.dst = false := by
  have he : n.v τ.x0 g.dst = n.v y g.dst := h.fixedG.eq (base _) h.other
  simp [faceLabel,xorDir,he]

theorem even (he : EvenPort σ n e) : faceLabel τ n y e = false := by
  have hh : n.v τ.x0 e = n.v y e := h.fixed_even he h.left_dom h.right_dom h.flip
  simp [faceLabel,xorDir,hh]

theorem valid (ha : A ∈ n.G) (eq : A.conj = true → ∀ e, A.reads e → faceLabel τ n y e = false) :
    A.valid (faceLabel τ n y) :=
  Box.valid_of_diff (h.fit.run.sound _ ha) h.left_dom h.right_dom (fun hc =>
    ⟨bxor_false145 (eq hc _ (.inl rfl)),bxor_false145 (eq hc _ (.inr rfl))⟩)

theorem retained_valid (ha : A ∈ H) (im : A.image f = some B) : A.valid (faceLabel τ n y) := by
  obtain ⟨w,lab,xw,_⟩ := h.la
  have diff := lab.diff h.eq.fit.run (base τ) h.other (fun l hl => by
    rw [h.val,xw l hl];exact h.flip _ (h.old hl))
  have mem : B ∈ k.G := by rw [h.gates];exact List.mem_filterMap.mpr ⟨_,ha,im⟩
  apply h.valid (h.subG ha)
  intro hc e ae
  obtain ⟨i,ei⟩ := Option.ne_none_iff_exists'.mp (Box.reads.stays im ae)
  have he := Box.reads.push im ae ei
  have ⟨wa,wb⟩ := (lab.gates _ mem).2 ((Box.of_image im).2.2.2.symm.trans hc)
  have wi : w i = false := he.elim (fun eq => eq.symm ▸ wa) (fun eq => eq.symm ▸ wb)
  have eq := diff _ (h.eq.fit.run.chain.cover _ (he.refs mem _))
  rw [h.val] at eq
  exact ((h.routed _ (ae.refs ha _) _ ei).diff (base _) h.other).trans (eq.trans wi)

theorem lifted (ha : A ∈ H) (aq : ¬A.reads q) (ag : ¬A.reads g.dst) :
    A.valid (faceLabel τ n y) := by
  have ex (e) (ae : A.reads e) : f e ≠ none := by
    intro he
    exact (h.marks _ (ae.refs ha _) he).elim (fun eq => aq (eq ▸ ae)) (fun eq => ag (eq ▸ ae))
  obtain ⟨l,al⟩ := Option.ne_none_iff_exists'.mp (ex _ (.inl rfl))
  obtain ⟨r,ar⟩ := Option.ne_none_iff_exists'.mp (ex _ (.inr rfl))
  exact h.retained_valid (B := {A with a := l,b := r}) ha (by simp [Box.image,al,ar])

theorem failed (ha : A ∈ H) (bad : ¬A.valid (faceLabel τ n y)) (ae : A.reads e) (off : f e = none)
    (ev : faceLabel τ n y e = false) : A.conj = true ∧ faceLabel τ n y A.dst = true ∧
      ∃ l, A.reads l ∧ e ≠ l ∧ faceLabel τ n y l = true := by
  obtain ⟨i,ai⟩ := Option.ne_none_iff_exists'.mp (h.kept _ ha)
  obtain ⟨l,rel⟩ := h.relay ha ae off ai
  have eq : faceLabel τ n y A.dst = faceLabel τ n y l :=
    ((h.routed _ (h.live _ ha) _ ai).trans
      (h.routed _ (rel.arg.refs ha _) _ rel.send).symm).diff (base _) h.other
  have odd : faceLabel τ n y l = true := by
    cases el : faceLabel τ n y l
    · exfalso
      apply bad
      apply h.valid (h.subG ha)
      intro _ j aj
      rcases ae.pair rel.arg rel.ne aj with rfl|rfl <;> assumption
    rfl
  cases hc : A.conj
  · exact (bad (h.valid (h.subG ha) (fun he => (Bool.false_ne_true (hc.symm.trans he)).elim))).elim
  exact ⟨rfl,eq.trans odd,_,rel.arg,rel.ne,odd⟩

end FaceLabels

/-! ## A failure on the first face requires two distinct AND gates -/

structure FrontLabels (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (y : Bits) : Prop extends FaceLabels σ τ n a q t p b g H m f k y where
  max : MaxInputs σ n
  front : FirstAnd n g

theorem FrontStop.front_labels (h : FrontStop σ τ n a q t p b g H m f k) :
    ∃ y, FrontLabels σ τ n a q t p b g H m f k y := by
  obtain ⟨_,hl⟩ := h.labels h.la
  exact ⟨_,hl,h.max,h.front⟩

structure DoubleDefect (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net)
    (y : Bits) (A B : Box) (i j : Nat) : Prop extends FrontLabels σ τ n a q t p b g H m f k y where
  left : A ∈ H
  right : B ∈ H
  distinct : A ≠ B
  aq : A.reads q
  bg : B.reads g.dst
  ac : A.conj = true
  bc : B.conj = true
  ai : A.reads i
  bj : B.reads j
  odd_i : faceLabel τ n y i = true
  odd_j : faceLabel τ n y j = true
  odd_a : faceLabel τ n y A.dst = true
  odd_b : faceLabel τ n y B.dst = true

namespace FrontLabels
variable (h : FrontLabels σ τ n a q t p b g H m f k y)
include h

theorem full : FrontStop σ τ n a q t p b g H m f k := ⟨h.toStopView,h.max,h.front⟩

theorem gate_valid : g.valid (faceLabel τ n y) :=
  h.valid h.gate (fun _ _ ge => h.even (h.full.other_even ge))

theorem location (ha : A ∈ n.G) (bad : ¬A.valid (faceLabel τ n y)) :
    A ∈ H ∧ (A.reads q ∨ A.reads g.dst) := by
  have hh := h.first h.front ha (by rintro rfl;exact bad h.gate_valid)
  exact ⟨hh,Classical.or_iff_not_imp_left.mpr fun no => Classical.byContradiction fun ne =>
    bad (h.lifted hh no ne)⟩

theorem another (ha : A ∈ n.G) (bad : ¬A.valid (faceLabel τ n y)) :
    ∃ B ∈ n.G, B ≠ A ∧ ¬B.valid (faceLabel τ n y) := by
  apply Classical.byContradiction
  intro no
  have part : PartialLabels n (faceLabel τ n y) (· = A) := by
    refine ⟨h.flip,h.output,fun _ => h.zeros,?_⟩
    exact fun B hb ne => Classical.byContradiction fun e => no ⟨_,hb,ne,e⟩
  obtain ⟨hh,aq|ag⟩ := h.location ha bad
  · obtain ⟨hc,hd,_,ai,_,hi⟩ := h.failed hh bad aq h.marked_q h.even_q
    exact h.one_defect h.balance part ha hc aq ai h.even_q hi hd
  obtain ⟨hc,hd,_,ai,_,hi⟩ := h.failed hh bad ag h.marked h.even_gate
  exact h.one_defect h.balance part ha hc ag ai h.even_gate hi hd

theorem double : ∃ A B i j, DoubleDefect σ τ n a q t p b g H m f k y A B i j := by
  have part : PartialLabels n (faceLabel τ n y) (fun _ => True) :=
    ⟨h.flip,h.output,fun _ => h.zeros,fun _ _ no => (no trivial).elim⟩
  obtain ⟨A,ha,_,bad⟩ := h.defect h.balance part
  obtain ⟨B,hb,ne,bad'⟩ := h.another ha bad
  have done (A B) (ha : A ∈ H) (aq : A.reads q) (ba : ¬A.valid (faceLabel τ n y))
      (hb : B ∈ H) (bg : B.reads g.dst) (bb : ¬B.valid (faceLabel τ n y)) (ne : A ≠ B) :
      ∃ A B i j, DoubleDefect σ τ n a q t p b g H m f k y A B i j := by
    obtain ⟨ac,ad,_,ai,_,hi⟩ := h.failed ha ba aq h.marked_q h.even_q
    obtain ⟨bc,bd,_,bj,_,hj⟩ := h.failed hb bb bg h.marked h.even_gate
    exact ⟨_,_,_,_,h,ha,hb,ne,aq,bg,ac,bc,ai,bj,hi,hj,ad,bd⟩
  obtain ⟨ma,h₁⟩ := h.location ha bad
  obtain ⟨mb,h₂⟩ := h.location hb bad'
  rcases h₁ with aq|ag <;> rcases h₂ with bq|bg
  · exact (ne ((h.second ma aq).2 _ mb bq)).elim
  · exact done A B ma aq bad mb bg bad' ne.symm
  · exact done B A mb bq bad' ma ag bad ne
  exact (ne ((h.sole ma ag).only _ hb bg)).elim

end FrontLabels

end KnuthNet
