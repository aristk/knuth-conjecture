import KnuthConjecture.Network.FiveSample

set_option autoImplicit false

/-! # The linear system and the gates after blocking a primary pair -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m k : Net} {r : Row} {q i j p : Nat} {t : Sig}
    {b : Bool} {f : Wiring} {g A B C : Box} {u w c e l₁ : Nat} {D : Domain} {s : Sig} {α : Int}
    {E : Domain}

def otherFace (σ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (b : Bool) : Domain :=
  fun x => σ.Dom x ∧ (n.d q = 2 → x (a q) = !b)

structure PairFlow (σ τ : State145) (n : Net) (a : Nat → Nat) (q i : Nat)
    (g : Box) (p : Nat) (b : Bool) (k : Net) (f : Wiring) : Prop
    extends PairProjection σ τ n a q i g p b k f where
  top : Peak σ n a
  out : f n.o = some k.o
  holds : Holds (otherFace σ n a q b) n.v k.R
  subset : k.U ⊆ n.U

theorem InputTrace.rows_sub (h : InputTrace D s n m [q] f) : m.R.flatten ⊆ n.R.flatten := by
  obtain ⟨d,rd,_⟩ := h.reduction
  intro l hl
  obtain ⟨r,hr,el⟩ := List.mem_flatten.mp hl
  obtain ⟨r,hm,rfl⟩ := List.mem_map.mp (rd.shape.mem_iff.mp hr)
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp el
  have within (t) (ht : t ∈ n.R.map (omitNames [q])) (j) (hj : j ∈ t) : j ∈ n.R.flatten := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    exact List.mem_flatten.mpr ⟨_,hu,(mem_omit.mp hj).1⟩
  exact rd.closed (fun i => i ∈ n.R.flatten) (fun _ ht _ _ _ _ => within _ ht)
    i (within _ (List.mem_filter.mp hm).1 _ hi)

theorem InputTrace.external_rows (h : InputTrace D s n m [q] f) (run : Runs E t n)
    (off : q ∉ n.R.flatten) :
    Holds E n.v m.R ∧ (∀ i ∈ n.U, i ≠ q → f i = some i) := by
  obtain ⟨d,rd,eq⟩ := h.reduction
  have same : n.R.map (omitNames [q]) = n.R := by
    conv => rhs;rw [← List.map_id n.R]
    apply List.map_congr_left
    intro r hr
    apply List.filter_eq_self.mpr
    intro i hi
    have ne : i ≠ q := fun e => off (List.mem_flatten.mpr ⟨_,hr,e ▸ hi⟩)
    simp [ne]
  rw [same] at rd
  have ident : d = id := by
    funext l
    exact rd.closed (fun i => i = l) (fun r hr len => by have := run.wide _ hr;omega) l rfl
  subst d
  refine ⟨fun r hr => run.holds r ?_,fun i hi ne => eq _ hi (by simp [ne])⟩
  have mem := rd.shape.mem_iff.mp hr
  obtain ⟨r,he,rfl⟩ := List.mem_map.mp mem
  simpa using (List.mem_filter.mp he).1

theorem Equality.retidy (h : Equality σ k a) (opt : Opt σ.Dom (target σ) (Input σ) m)
    (hx : k.X = m.X) (hv : k.v = m.v) (he : Holds E m.v m.R) :
    ∃ l, Equality σ l a ∧ l.X = m.X ∧ l.G = m.G ∧ l.o = m.o ∧ l.v = m.v ∧
      (∀ i ∈ l.X, l.d i = m.d i) ∧ Holds E m.v l.R ∧ l.U ⊆ m.U := by
  obtain ⟨l,hl,hb,price,v,rows,gl⟩ := opt.tidy_track
    (nonconstant h.inst (by have := h.large;omega)) he
  have vp := h.opt.low m opt.run opt.src
  have vp' := opt.low k h.opt.run h.opt.src
  rw [v] at rows
  refine ⟨l,⟨h.inst,h.large,by have := h.price;omega,hl,hb,?_,h.lowerIH,h.rankIH⟩,
    gl.inputs,gl.gates,gl.out,v,?_,rows,gl.sub⟩
  · intro j hj
    rw [Net.port,v,← hv]
    exact h.reads j (hx.symm ▸ (gl.inputs ▸ hj))
  exact fun _ e => gl.degree (List.mem_append_left _ e)

namespace PairProjection
variable (h : PairProjection σ τ n a q i g p b k f)
include h

theorem flow (peak : Peak σ n a) : ∃ l, PairFlow σ τ n a q i g p b l f := by
  let D := otherFace σ n a q b
  have sub (x) (hx : D x) := hx.1
  rcases h.form with ⟨two,m,pr⟩|⟨one,m,l,run,join,pr⟩
  · have fix : Fixed D (n.port q) := (h.prim.same.restrict sub).fixed ⟨!b,fun _ e => e.2 two⟩
    have rows := (pr.trace.transport (h.fit.run.holds.restrict sub)
      (by simpa using fix : ∀ i ∈ [q], Fixed D (n.port i))).1
    rw [← pr.trace.val] at rows
    obtain ⟨l,eq,hx,hg,ho,hv,hd,hl,subU⟩ := h.eq.retidy pr.opt pr.inputs
      (pr.value.trans pr.trace.val.symm) rows
    rw [pr.trace.val] at hl
    have pb : BlockTrace τ n m l a q g f :=
      ⟨pr.trace,pr.opt,eq,hx,hg,hv.trans pr.trace.val,hd,pr.block,pr.single,pr.marks⟩
    refine ⟨l,⟨{ h with eq := eq, form := .inl ⟨two,m,pb⟩ },peak,?_,hl,?_⟩⟩
    · rw [ho];exact pr.trace.output
    intro j hj
    rcases List.mem_append.mp (subU hj) with he|he
    · exact List.mem_append_left _ (mem_omit.mp (pr.trace.inputs ▸ he)).1
    exact h.fit.run.lin.rows _ (pr.trace.rows_sub (pr.trace.run.lin.square.det.mem he))
  have rows := (pr.trace.external_rows (run.restrict sub) join.external).1
  rw [← pr.trace.val] at rows
  obtain ⟨l',eq,hx,hg,ho,hv,hd,hl,subU⟩ := h.eq.retidy pr.opt pr.inputs pr.value rows
  have pj : Projected τ m l l' a g.dst f :=
    ⟨pr.trace,pr.zero,pr.opt,eq,hx,hv,hg,ho,hd⟩
  rw [pr.trace.val,join.val] at hl
  refine ⟨l',⟨{h with eq := eq, form := .inr ⟨one,m,l,run,join,pj⟩},peak,?_,hl,?_⟩⟩
  · rw [ho,← join.out];exact pr.trace.output
  intro j hj
  rcases List.mem_append.mp (subU hj) with he|he
  · obtain ⟨hm,ne⟩ := mem_omit.mp (show j ∈ omitNames [g.dst] m.X from pr.trace.inputs ▸ he)
    exact List.mem_append_left _ (join.old hm (by simpa using ne)).1
  apply h.fit.run.lin.rows
  rw [← join.rows]
  exact pr.trace.rows_sub (pr.trace.run.lin.square.det.mem he)

theorem signs (he : e ∈ τ.Re) : τ.sign e = σ.sign e := by
  rw [h.chart] at he ⊢
  exact primary_sign h.inst h.free h.prim.real h.prim.odd b he

theorem five (hf : IndependentFour τ u j w c) (mem : a i ∈ [u,j,w,c]) :
    ∃ W, FiveSigns σ τ [u,j,w,c] W (a q) (a i) (!(xor (σ.sign (a q)) b)) := by
  obtain ⟨W,hw⟩ := hf.group
  have len := h.perm.length_eq
  rw [List.length_cons] at len
  have rank := h.cut.rank
  have price := h.cut.price
  have := h.index
  have := h.big
  have := Nat.le_trans h.six (Nat.le_trans h.span.length h.read_count)
  refine ⟨W,h.inst,h.cut.clean,hw,h.perm.trans (hw.cons _),⟨_,_,_,_,rfl,hf⟩,
    mem,by simpa using h.cut.cut,h.translate,fun _ he => h.signs he,?_,h.balanced,price,
    by omega,by omega,by omega,(h.below.earlier (τ := τ) (by omega)).sharp⟩
  simpa using h.sign_q.bias_eq

end PairProjection

/-! ## Tracking the surviving gates and reads after a pair is blocked -/

namespace PairFlow
variable (h : PairFlow σ τ n a q i g p b k f)
include h

theorem first : FirstAnd n g := by
  have mem (e) (he : g.reads e) : e ∈ n.U := by
    rcases h.arg.pair h.partner h.ne he with rfl|rfl
    · exact List.mem_append_left _ h.prim.input
    exact List.mem_append_left _ h.other
  exact ⟨h.gate,h.conj,mem _ (.inl rfl),mem _ (.inr rfl)⟩

theorem chain : Chain (g.dst :: n.U) (n.G.erase g) n.o := h.fit.run.chain.cut_gate h.gate

theorem live : Live (n.G.erase g) n.o := h.first.live h.fit.run h.basic.live

theorem sub (ha : A ∈ n.G.erase g) : A ∈ n.G :=
  (List.perm_cons_erase h.gate).mem_iff.mpr (List.mem_cons_of_mem _ ha)

theorem off (ha : A ∈ n.G.erase g) : A ≠ g :=
  fun eq => h.fit.run.chain.gates_nd.not_mem_erase (eq ▸ ha)

theorem marked : f g.dst = none := by
  rcases h.form with ⟨_,_,pr⟩|⟨_,m,_,_,join,pr⟩
  · have := pr.block;simp [blocked] at this;exact this.1
  exact (pr.trace.marks _ (List.mem_append_left _ (show g.dst ∈ m.X by simp [join.inputs]))).mpr
    (by simp)

theorem gates : k.G.Perm (rewrite f (n.G.erase g)) := by
  rcases h.form with ⟨_,_,pr⟩|⟨_,_,_,_,join,pr⟩
  · have mq := (pr.trace.marks q (List.mem_append_left _ h.prim.input)).mpr (by simp)
    have no : g.image f = none := by rcases h.arg with eq|eq <;> rw [eq] at mq <;> simp [Box.image,mq]
    rw [pr.gates,pr.trace.prog]
    simpa [no,rewrite] using ((List.perm_cons_erase h.gate).filterMap (fun C => C.image f))
  rw [pr.gates,pr.trace.prog]
  exact ((join.prog.symm.trans (List.perm_cons_erase h.gate)).cons_inv).filterMap _

theorem action : Action f (n.G.erase g) := by
  intro C hc
  rcases h.form with ⟨_,_,pr⟩|⟨_,_,_,_,join,pr⟩
  · exact pr.trace.action _ (h.sub hc)
  exact pr.trace.action _ ((List.mem_cons.mp (join.prog.mem_iff.mp (h.sub hc))).resolve_left (h.off hc))

theorem kept (A) (ha : A ∈ n.G.erase g) : f A.dst ≠ none := by
  have hm := mem_ids.mpr ⟨_,h.sub ha,rfl⟩
  rcases h.form with ⟨_,_,pr⟩|⟨_,m,_,run,join,pr⟩
  · intro no
    rcases List.mem_cons.mp (pr.marks _ (List.mem_append_right _ hm) no) with eq|eq
    · exact h.fit.run.chain.sep (eq.symm ▸ List.mem_append_left _ h.prim.input) hm
    exact h.off ha (h.fit.run.chain.same_gate (h.sub ha) h.gate (List.mem_singleton.mp eq))
  have ap : Apart [g.dst] m.G := fun _ hM ea eb =>
    h.opt.different (nonconstant h.inst (by have := h.big;omega)) _
      (join.prog.mem_iff.mpr (List.mem_cons_of_mem _ hM))
      ((List.mem_singleton.mp ea).trans (List.mem_singleton.mp eb).symm)
  exact run.chain.no_internal pr.trace.action ap (fun _ hu => (pr.trace.marks _ hu).mp)
    pr.zero _ (mem_ids.mpr ⟨_,(List.mem_cons.mp
      (join.prog.mem_iff.mp (h.sub ha))).resolve_left (h.off ha),rfl⟩)

theorem marks (he : e ∈ refs (n.G.erase g) n.o) (ef : f e = none) : e = q ∨ e = g.dst := by
  rcases h.form with ⟨_,_,pr⟩|⟨_,m,_,run,join,pr⟩
  · have mem := (refs_perm (List.perm_cons_erase h.gate) n.o).mem_iff.mpr
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
    simpa using pr.marks _ (h.fit.run.chain.cover _ mem) ef
  have mem : e ∈ refs m.G m.o := by
    rw [join.out]
    exact (refs_perm ((List.perm_cons_erase h.gate).symm.trans join.prog).cons_inv n.o).mem_iff.mp he
  rcases List.mem_append.mp (run.chain.cover _ mem) with hu|hid
  · exact .inr (List.mem_singleton.mp ((pr.trace.marks _ hu).mp ef))
  obtain ⟨C,hc,rfl⟩ := mem_ids.mp hid
  exact (h.kept C (((List.perm_cons_erase h.gate).symm.trans join.prog).cons_inv.mem_iff.mpr hc)
    ef).elim

theorem lift (hb : B ∈ k.G) : ∃ A ∈ n.G.erase g, A.image f = some B :=
  List.mem_filterMap.mp (h.gates.mem_iff.mp hb)

/-! ## Which old wires can feed a primary port of the projected network -/

theorem erased (hc : C ∈ n.G) (ne : C ≠ g) : C ∈ n.G.erase g :=
  (List.mem_cons.mp ((List.perm_cons_erase h.gate).mem_iff.mp hc)).resolve_left ne

theorem relay_count (ei : f e = some j) :
    (refs (n.G.erase g) n.o).count e ≤ (refs k.G k.o).count j := by
  rw [(refs_perm h.gates _).count_eq]
  exact h.chain.relay_count h.live h.action h.kept h.out ei

theorem no_row (hj : j ∈ k.X) (off : j ∉ n.R.flatten) : k.R.flatten.count j = 0 := by
  have cmp {m l} {r : Nat} (tr : InputTrace τ.Dom (target τ) m l [r] f)
      (hx : k.X = l.X) (deg : k.d j = l.d j) (hg : k.G = l.G) (ho : k.o = l.o)
      (hr : m.R = n.R) : k.R.flatten.count j = 0 := by
    have le := tr.count j (hx ▸ hj) (fun _ hu ei =>
      (tr.origin _ (hx ▸ hj) _ hu ei).resolve_right (by
        rintro ⟨r,hr',_,ir⟩
        exact off (List.mem_flatten.mpr ⟨_,hr ▸ hr',ir⟩)))
    rw [k.degree (List.mem_append_left _ hj),l.degree (List.mem_append_left _ (hx ▸ hj)),hg,ho] at deg
    rw [hr,List.count_eq_zero.mpr off] at le
    omega
  rcases h.form with ⟨_,_,pr⟩|⟨_,_,_,_,join,pr⟩
  · exact cmp pr.trace pr.inputs (pr.degree _ hj) pr.gates (Option.some.inj
      (h.out.symm.trans pr.trace.output)) rfl
  exact cmp pr.trace pr.inputs (pr.degree _ hj) pr.gates pr.output join.rows

theorem rejoined {r : Net} (join : Joined n r g q i)
    (he : e ∈ refs (n.G.erase g) n.o) : e ∈ refs r.G r.o := by
  rw [join.out]
  exact (refs_perm ((List.perm_cons_erase h.gate).symm.trans join.prog).cons_inv n.o).mem_iff.mp he

theorem inlet (he : e ∈ n.U) (hr : e ∈ refs (n.G.erase g) n.o) (ej : f e = some j) :
    j ∈ k.U ∧ (e = j ∨ ∃ r ∈ n.R, r.Perm [q,e,j]) ∧
      Same (otherFace σ n a q b) (n.port e) (n.port j) := by
  have mem : j ∈ k.U ++ ids k.G := h.eq.opt.run.chain.cover _ (List.count_pos_iff.mp
    (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hr) (h.relay_count ej)))
  rcases h.form with ⟨two,m,pr⟩|⟨_,m,l,run,join,pr⟩
  · have arr := pr.trace.arrives _ he _ ej
    rw [pr.gates] at mem
    refine ⟨(List.mem_append.mp mem).resolve_right (pr.trace.run.chain.sep arr),
      Classical.or_iff_not_imp_left.mpr (pr.trace.pair_orig h.basic (h.opt.no_pair
        (nonconstant h.inst (by have := h.big;omega)) h.basic.normal) he ej),?_⟩
    have sub (x) (hx : otherFace σ n a q b x) := hx.1
    have fixed : Fixed (otherFace σ n a q b) (n.port q) :=
      (h.prim.same.restrict sub).fixed ⟨!b,fun _ e => e.2 two⟩
    have tr := (pr.trace.transport (h.fit.run.holds.restrict sub) (by simpa using fixed)).2 _ he
    rw [ej] at tr
    exact tr
  have hu : e ∈ m.U := by
    apply (List.mem_append.mp (run.chain.cover _ (h.rejoined join hr))).resolve_right
    intro hid
    obtain ⟨_,hc,rfl⟩ := mem_ids.mp hid
    exact h.fit.run.chain.sep he (mem_ids.mpr ⟨_,join.prog.mem_iff.mpr
      (List.mem_cons_of_mem _ hc),rfl⟩)
  have arr := pr.trace.arrives _ hu _ ej
  rw [pr.gates] at mem
  have ee := (pr.trace.external_rows run join.external).2 _ hu
    (fun eq => join.fresh (eq ▸ he))
  obtain rfl := Option.some.inj (ee.symm.trans ej)
  exact ⟨(List.mem_append.mp mem).resolve_right (pr.trace.run.chain.sep arr),.inl rfl,.refl _ _⟩

/-! ## The two possible relays into a projected wire -/

theorem repeat_of_ref (hr : q ∈ refs (n.G.erase g) n.o) : n.d q = 2 := by
  have := List.count_pos_iff.mpr hr
  have hq := (h.degrees h.prim.input).2
  have hd := n.degree (List.mem_append_left n.Y h.prim.input)
  rw [(refs_perm (List.perm_cons_erase h.gate) _).count_eq,refs,List.count_cons,List.count_cons] at hd
  rcases h.arg with eq|eq <;> simp only [beq_iff_eq,← eq,ite_true] at hd <;> omega

theorem mark_q (hr : q ∈ refs (n.G.erase g) n.o) : f q = none := by
  rcases h.form with ⟨_,_,pr⟩|⟨one,_⟩
  · exact (pr.trace.marks _ (List.mem_append_left _ h.prim.input)).mpr (by simp)
  have := h.repeat_of_ref hr;omega

theorem destination (ha : A ∈ n.G.erase g) (im : A.image f = some B) :
    f A.dst = some A.dst := by
  obtain ⟨ea,eb,_⟩ := Box.of_image im
  simpa only [Box.step,ea,eb] using h.action _ ha

theorem relay {p' : Nat} (ha : A ∈ n.G.erase g) (ar : A.reads p') (hr : f p' = none) (ai : f A.dst = some l₁) :
    ∃ e, Relay (n.G.erase g) f A p' e l₁ := by
  obtain ⟨e,ae,ne⟩ := h.partner_input (h.sub ha) ar
  refine ⟨_,ha,ar,ae,ne.symm,?_,ai⟩
  have st := h.action _ ha
  rcases Box.inputs ar ae ne.symm with ⟨a,b⟩|⟨b,a⟩ <;>
    cases eq : f e <;> simp [Box.step,a,b,hr,eq,ai] at st ⊢ <;> grind

theorem passes {p' : Nat} (ha : A ∈ n.G.erase g) (ar : A.reads p') (hr : f p' = none) (ae : A.reads e)
    (ne : p' ≠ e) : f A.dst = f e := by
  obtain ⟨l₁,hi⟩ := Option.ne_none_iff_exists'.mp (h.kept _ ha)
  obtain ⟨w,hw⟩ := h.relay ha ar hr hi
  rw [ar.eq ae hw.arg ne hw.ne,hw.send,hi]

theorem source (hr : e ∈ refs (n.G.erase g) n.o) (ei : f e = some l₁) :
    (e ∈ n.U ∧ l₁ ∈ k.U) ∨ (e = l₁ ∧ l₁ ∈ ids k.G) ∨
    (∃ A u, A.dst = e ∧ Relay (n.G.erase g) f A q u l₁) ∨
    ∃ A u, A.dst = e ∧ Relay (n.G.erase g) f A g.dst u l₁ := by
  rcases List.mem_append.mp (h.chain.cover _ hr) with hu|hid
  · rcases List.mem_cons.mp hu with rfl | hu
    · rw [h.marked] at ei;contradiction
    exact .inl ⟨hu,(h.inlet hu hr ei).1⟩
  obtain ⟨A,ha,rfl⟩ := mem_ids.mp hid
  right
  by_cases mark : ∃ w, A.reads w ∧ f w = none
  · obtain ⟨w,aw,ew⟩ := mark
    obtain ⟨u,relay⟩ := h.relay ha aw ew ei
    rcases h.marks (aw.refs ha _) ew with rfl|rfl
    · exact .inr (.inl ⟨_,_,rfl,relay⟩)
    exact .inr (.inr ⟨_,_,rfl,relay⟩)
  have ex (w) (aw : A.reads w) := Option.ne_none_iff_exists'.mp
    (show f w ≠ none from fun e => mark ⟨_,aw,e⟩)
  obtain ⟨c,ea⟩ := ex _ (.inl rfl)
  obtain ⟨d,eb⟩ := ex _ (.inr rfl)
  have im : A.image f = some {A with a := c,b := d} := by simp [Box.image,ea,eb]
  have eq := Option.some.inj ((h.destination ha im).symm.trans ei)
  exact .inl ⟨eq,mem_ids.mpr ⟨_,h.gates.mem_iff.mpr ( List.mem_filterMap.mpr ⟨_,ha,im⟩),eq⟩⟩

theorem only (he : Continuation g (n.G.erase g) f e)
    (hj : Continuation g (n.G.erase g) f j) : e = j := by
  obtain ⟨_,ha,ag,ae⟩ := he
  obtain ⟨_,hb,bg,bj⟩ := hj
  obtain rfl := (sole_of_count (h.sub ha) ag h.single).only _ (h.sub hb) bg
  exact Option.some.inj (ae.symm.trans bj)

theorem second (ha : A ∈ n.G.erase g) (aq : A.reads q) :
    A.conj = false ∧ q ∉ n.R.flatten ∧
    ∀ B ∈ n.G.erase g, B.reads q → B = A := by
  have used := Net.two_uses h.gate h.arg (h.sub ha) aq (h.off ha).symm
    (List.mem_append_left _ h.prim.input) (h.degrees h.prim.input).2
  exact ⟨Bool.eq_false_iff.mpr (fun ac => h.off ha
    (h.and_unique h.prim.input h.gate h.conj h.arg (h.sub ha) ac aq)),
    used.1,fun _ hb bq => (used.2.2 _ (h.sub hb) bq).resolve_left (h.off hb)⟩

end PairFlow

end KnuthNet
