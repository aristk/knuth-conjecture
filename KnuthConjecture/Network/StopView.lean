import KnuthConjecture.Network.FirstCase

set_option autoImplicit false

/-! # Tracking primary inputs on a blocked face -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {x y : Bits} {q i j p : Nat} {t : Sig}
    {b : Bool} {f : Wiring} {g A B : Box} {u e : Nat} {H : Program}

structure StopView (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net) : Prop
    extends ExactStop σ τ n a q t p b g H m f where
  eq : Equality τ k a
  val : k.v = n.v
  glue : RowGlue m k

structure FrontStop (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (t : Sig)
    (p : Nat) (b : Bool) (g : Box) (H : Program) (m : Net) (f : Wiring) (k : Net) : Prop
    extends StopView σ τ n a q t p b g H m f k where
  max : MaxInputs σ n
  front : FirstAnd n g

theorem ExactStop.view (h : ExactStop σ τ n a q t p b g H m f) :
    ∃ k, StopView σ τ n a q t p b g H m f k := by
  obtain ⟨k,opt,basic,pk,vk,_,gl⟩ :=
    h.optimal.tidy_track (nonconstant h.face.clean (by have := h.high;omega)) h.run.holds
  have ih := (h.below.earlier (τ := τ) (by have := h.face.rank;omega)).lower
  refine ⟨_,h,⟨h.face.clean,h.high,by rw [pk,h.fee],opt,basic,?_,ih,ih.fullRank⟩,
    vk.trans h.value',gl⟩
  intro i hi
  rw [Net.port,vk]
  exact h.reads_after i (gl.inputs ▸ hi)

theorem Peak.block (h : Peak σ n a) (hb : Balanced σ) (fg : FirstAnd n g) :
    ∃ τ q t p b H m f k, FrontStop σ τ n a q t p b g H m f k := by
  obtain ⟨q,_,_,_,_,_,_,_,_,he⟩ := h.first_resolved hb fg
  obtain ⟨k,hk⟩ := he.view
  exact ⟨_,_,_,_,_,_,_,_,_,hk,h.max,fg⟩

namespace StopView
variable (h : StopView σ τ n a q t p b g H m f k)
include h

theorem balance : Balanced σ := h.face.lift_balance h.balanced

theorem rank : τ.Fp.length < σ.Fp.length := by have := h.face.rank;omega

theorem marked_q : f q = none := by
  obtain ⟨_,st,tr⟩ := h.stage
  exact (tr.marks _ (List.mem_append_left _ (st.inputs List.mem_cons_self))).mpr List.mem_cons_self

theorem old (hi : i ∈ k.X) : i ∈ n.X := h.inputs (h.glue.inputs ▸ hi)

theorem gates : k.G = rewrite f H := h.glue.gates.trans h.prog

theorem out' : f n.o = some k.o := by rw [h.glue.out];exact h.out

theorem lift (hb : B ∈ k.G) : ∃ A ∈ H, A.image f = some B :=
  List.mem_filterMap.mp (h.gates ▸ hb : B ∈ rewrite f H)

theorem lower : Below RankClaims τ := h.below.earlier h.rank

theorem obstructed (no : ¬LA k) : Obstructed τ k a := h.eq.obstructed h.lower h.balanced no

theorem not_ports (no : ¬LA k) : ¬AndPorts k :=
  fun hp => no (h.eq.labels_all h.lower (h.below.symmetry _ h.face.clean h.rank) h.balanced hp)

theorem no_block (A) (ha : A ∈ H) : blocked f A = false := by
  apply Bool.eq_false_iff.mpr
  intro eb
  have st := h.action _ ha
  have on := h.kept _ ha
  cases ea : f A.a <;> cases ec : f A.b <;> simp [blocked,Box.step,ea,ec] at eb st <;> grind

theorem no_loss (he : e ∈ n.U) (hr : e ∈ refs H n.o) (ei : f e = some i) : i ∈ refs k.G k.o := by
  rw [h.gates]
  exact h.chain.keep h.live h.action h.no_block h.out' hr (List.mem_cons_of_mem _ he) ei

end StopView

namespace FrontStop
variable (h : FrontStop σ τ n a q t p b g H m f k)
include h

theorem peak : Peak σ n a := ⟨h.toMainCase,h.pack,h.max⟩

theorem other_even (ge : g.reads e) : EvenPort σ n e := h.peak.first_even h.balance h.front ge

end FrontStop

/-! ## The two ways a conjunction can receive a new primary -/

theorem Equality.fixed_even (h : Equality σ n a) (ev : EvenPort σ n q)
    (hx : σ.Dom x) (hy : σ.Dom y) (flip : ∀ i ∈ n.X, xor (n.v x i) (n.v y i) = true) :
    n.v x q = n.v y q := by
  obtain ⟨z,hz,hf,hs⟩ := ev
  have eq : xorDir x z = y := by
    refine h.separates _ (dom_translate hx hz) _ hy ?_
    intro i hi
    have := (h.reads.delta hz hx i hi).trans (hf _ (h.read_real (List.mem_map_of_mem hi)))
    exact Bool.xor_right_inj.mp (this.trans (flip i hi).symm)
  exact eq ▸ hs x hx

/-- If each of two sources can supply at most one name, three names
from these sources must contain a repetition. -/
theorem two_sources {α : Type} {P Q : α → Prop} {x y z : α}
    (p : ∀ {i j}, P i → P j → i = j) (q : ∀ {i j}, Q i → Q j → i = j)
    (hx : P x ∨ Q x) (hy : P y ∨ Q y) (hz : P z ∨ Q z) :
    x = y ∨ x = z ∨ y = z := by
  by_cases same : x = y
  · exact .inl same
  right
  rcases hx with a | b
  · have c := hy.resolve_left (fun d => same (p a d))
    exact hz.imp (p a) (q c)
  have c := hy.resolve_right (fun d => same (q b d))
  exact hz.symm.imp (q b) (p c)

def NewFeed (σ : State145) (n : Net) (q : Nat) (g : Box) (H : Program) (f : Wiring)
    (i : Nat) : Prop := Continuation g H f i ∨ ∃ e, Adjustable σ n q e ∧ f e = some i

namespace StopView
variable (h : StopView σ τ n a q t p b g H m f k)
include h

theorem pair : ∃ y, τ.Dom y ∧ target σ τ.x0 = target σ y ∧
    ∀ i ∈ n.X, xor (n.v τ.x0 i) (n.v y i) = true := by
  obtain ⟨z,hz,hf⟩ := balanced_flip h.face.sub.inst h.balanced
  have hx := h.face.sub.dom _ (base τ)
  have hy := dom_translate (base τ) hz
  have flip (i) (hi : i ∈ n.X) := (h.reads.delta (Shift.lift hz h.face.sub.dom) hx i hi).trans
    (hf _ (h.face.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hi))))
  exact ⟨_,hy,h.flip_answer h.balance hx (h.face.sub.dom _ hy) flip,flip⟩

theorem is_odd (hi : i ∈ k.X) (he : e ∈ refs H n.o) (ei : f e = some i) :
    ¬EvenPort σ n e := by
  intro even
  obtain ⟨y,hy,_,flip⟩ := h.pair
  have eq := h.fixed_even even (h.face.sub.dom _ (base τ)) (h.face.sub.dom _ hy) flip
  have same : n.v τ.x0 i = n.v y i := (h.routed e he i ei).symm.agree (base τ) hy eq
  have := flip i (h.old hi)
  simp [same] at this

theorem change (hi : i ∈ k.X) (he : e ∈ refs H n.o) (ei : f e = some i)
    (he' : e ∈ n.U) (ne : e ≠ i) (ha : AndInput n e) : Adjustable σ n q e := by
  obtain ⟨A,hA,hc,ae⟩ := ha
  have hy : e ∈ n.Y := by
    apply (List.mem_append.mp he').resolve_left
    intro hx
    have hh := h.routed _ he _ ei
    have same := (((h.reads _ hx).2.restrict h.face.sub.dom).symm.trans hh).trans
      ((h.reads _ (h.old hi)).2.restrict h.face.sub.dom)
    have mem (j) (hj : j ∈ n.X) := h.face.clean.normal.realSub _
      (h.face.perm.mem_iff.mp (h.read_real (List.mem_map_of_mem hj)))
    exact ne (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega)) hx (h.old hi)
      (same.name h.face.sub.inst (mem _ hx) (mem _ (h.old hi))))
  have hd : n.d e ≤ 2 := Nat.le_of_not_gt fun le => h.is_odd hi he ei
    (h.branch h.pack hy le hA hc ae (fun no => (no h.balance).elim)).even.2
  refine ⟨fun eq => ?_,h.private_end hy (mem_ports.mpr ⟨ae.refs hA _,he'⟩) hd,
    _,h.old hi,h.shift he' (h.old hi) ne (b := b) (h.cut ▸ h.routed _ he _ ei)⟩
  rw [eq,h.marked_q] at ei
  contradiction

theorem via (max : MaxInputs σ n) (hi : i ∈ k.X) (he : e ∈ refs H n.o) (ei : f e = some i)
    (off : e ∉ n.U) : Continuation g H f i := by
  have hx : i ∈ m.X := h.glue.inputs ▸ hi
  obtain ⟨A,ha,rfl,aq|ag⟩ := (h.path hx he ei).resolve_left off
  · have ne : f A.dst ≠ some A.dst := by
      intro eq
      exact off (Option.some.inj (ei.symm.trans eq) ▸ List.mem_append_left _ (h.old hi))
    obtain ⟨u,au,ui⟩ := (h.step ha ne).2
    have nu : q ≠ u := fun eq => by rw [← eq,h.marked_q,ei] at ui;contradiction
    have ui' := ui.trans ei
    rcases h.path hx (au.refs ha _) ui' with hu|⟨B,hb,rfl,bq|bg⟩
    · have mem (w) (hw : A.reads w) : w ∈ n.U := by
        rcases aq.pair au nu hw with rfl | rfl
        · exact List.mem_append_right _ h.aux
        exact hu
      have left := mem _ (.inl rfl)
      have right := mem _ (.inr rfl)
      have peak : Peak σ n a := ⟨h.toMainCase,h.pack,max⟩
      exact (h.is_odd hi (au.refs ha _) ui' (peak.first_even h.balance
        ⟨h.subG ha,h.pack A (h.subG ha) left right,left,right⟩ au)).elim
    · exact (h.chain.no_loop ha ((h.second ha aq).2 _ hb bq ▸ au)).elim
    exact ⟨_,hb,bg,ui'⟩
  exact ⟨_,ha,ag,ei⟩

theorem corrected (max : MaxInputs σ n) (hi : i ∈ k.X) (ha : A ∈ H)
    (hc : A.conj = true) (ae : A.reads e) (ei : f e = some i) (ne : e ≠ i) :
    NewFeed σ n q g H f i := by
  by_cases hu : e ∈ n.U
  · exact .inr ⟨e,h.change hi (ae.refs ha _) ei hu ne ⟨_,h.subG ha,hc,ae⟩,ei⟩
  exact .inl (h.via max hi (ae.refs ha _) ei hu)

theorem one_reader (hi : Continuation g H f i) (hj : Continuation g H f j) : i = j := by
  obtain ⟨A,ha,ag,ai⟩ := hi
  obtain ⟨B,hb,bg,bj⟩ := hj
  rw [(h.sole ha ag).only B (h.subG hb) bg] at bj
  exact Option.some.inj (ai.symm.trans bj)

theorem two (hi : NewFeed σ n q g H f i) (hj : NewFeed σ n q g H f j)
    (hu : NewFeed σ n q g H f u) : i = j ∨ i = u ∨ j = u := by
  exact two_sources (P := Continuation g H f)
    (Q := fun l => ∃ e, Adjustable σ n q e ∧ f e = some l)
    h.one_reader (fun a b => h.one_extra (.inl a) (.inl b)) hi hj hu

end StopView

/-! ## An unchanged primary at an AND still has a single use -/

namespace StopView
variable (h : StopView σ τ n a q t p b g H m f k)
include h

theorem unique_source (hi : i ∈ k.X) (off : i ∉ n.R.flatten)
    (hu : e ∈ n.U) (he : e ∈ refs H n.o) (ei : f e = some i) : e = i := by
  obtain ⟨l,st,tr⟩ := h.stage
  have hl : Chain l.U H n.o := by rw [← st.output,← st.program];exact st.run.chain
  have el : e ∈ l.U := by
    apply (List.mem_append.mp (hl.cover _ he)).resolve_right
    intro eq
    obtain ⟨A,ha,ae⟩ := mem_ids.mp eq
    exact h.fit.run.chain.sep hu (mem_ids.mpr ⟨_,h.subG ha,ae⟩)
  apply (tr.origin i (h.glue.inputs ▸ hi) e el ei).resolve_right
  rintro ⟨r,hr,_,ir⟩
  exact off (List.mem_flatten.mpr ⟨_,st.rows hr,ir⟩)

theorem no_row (hi : i ∈ k.X) (off : i ∉ n.R.flatten) : m.R.flatten.count i = 0 := by
  obtain ⟨l,st,tr⟩ := h.stage
  have nr : i ∉ l.R.flatten := by
    intro he
    obtain ⟨r,hr,ir⟩ := List.mem_flatten.mp he
    exact off (List.mem_flatten.mpr ⟨_,st.rows hr,ir⟩)
  have im : i ∈ m.X := h.glue.inputs ▸ hi
  have hl := tr.count i im (fun _ hu ei => (tr.origin _ im _ hu ei).resolve_right (by
    rintro ⟨r,hr,_,ir⟩
    exact nr (List.mem_flatten.mpr ⟨_,hr,ir⟩)))
  rw [List.count_eq_zero.mpr nr] at hl
  omega

theorem stayed (hi : i ∈ k.X) (ha : A ∈ H) (ac : A.conj = true)
    (ai : A.reads i) (im : A.image f = some B) :
    k.d i = 1 ∧ ∀ e ∈ refs H n.o, f e = some i → e = i := by
  have old := h.old hi
  have one := (h.ports h.balance _ (h.subG ha) ac _ old ai).1
  obtain ⟨off,sole⟩ := Net.private_reader old one (h.subG ha) ai
  have only (e) (he : e ∈ refs H n.o) (ei : f e = some i) : e = i := by
    refine h.chain.induct_wires (P := fun e => e ∈ refs H n.o → f e = some i → e = i)
      ?_ ?_ e (h.chain.cover _ he) he ei
    · intro u hu hr ui
      rcases List.mem_cons.mp hu with rfl|hu
      · rw [h.marked] at ui;contradiction
      exact h.unique_source hi off hu hr ui
    intro C hc ia ib _ ci
    have ne : f C.dst ≠ some C.dst := fun eq => h.fit.run.chain.sep (List.mem_append_left _ old)
      (mem_ids.mpr ⟨_,h.subG hc,Option.some.inj (eq.symm.trans ci)⟩)
    obtain ⟨w,cw,we⟩ := (h.step hc ne).2
    have wi := we.trans ci
    have read : C.reads i := by
      rcases cw with rfl|rfl
      · exact .inl (ia (box_refs hc _).1 wi).symm
      exact .inr (ib (box_refs hc _).2 wi).symm
    have eq := sole.only C (h.subG hc) read
    subst C
    obtain ⟨ea,eb,_⟩ := Box.of_image im
    have st := h.action _ hc
    exact (ne (by simpa only [Box.step,ea,eb] using st)).elim
  refine ⟨?_,only⟩
  have sub : Sole H n.o i A := ⟨sole.out,fun _ e => sole.only _ (h.subG e)⟩
  have le := sub.bound h.chain ha
    (h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ (h.subG ha))
  have pos := List.count_pos_iff.mpr (h.eq.basic.used _ hi)
  change 0 < k.d i at pos
  have lower := count_rewrite h.out only
  rw [h.glue.degree (List.mem_append_left _ hi),m.degree (List.mem_append_left _ (h.glue.inputs ▸ hi)),
    h.no_row hi off,h.prog] at pos ⊢
  omega

end StopView

end KnuthNet
