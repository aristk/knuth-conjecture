import KnuthConjecture.Network.ExtraFlip

set_option autoImplicit false

/-! # Blocking one of two primary inputs of a first AND -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n k : Net} {y : Bits} {r : Row} {q i p : Nat}
    {b : Bool} {f : Wiring} {g C : Box} {e : Nat} {s : Sig} {χ : Bits → Bits}

structure ActiveChart (σ ρ : State145) (i : Nat) (b : Bool) (s : Sig) (χ : Bits → Bits) : Prop where
  inst : Inst37 ρ
  rank : ρ.Fp.length = σ.Fp.length
  price : phi11 ρ = phi11 σ
  names : ∀ j ∈ σ.Re, j ∈ ρ.S
  input : Same ρ.Dom s (coord i)
  point : ∀ x, ρ.Dom x → σ.Dom (χ x)
  active : ∀ x, ρ.Dom x → χ x i = !b
  sample : ∀ x, ρ.Dom x → ∀ j ∈ σ.Re, j ≠ i → χ x j = xor (x j) (s x)
  target_eq : ∀ x, ρ.Dom x → target ρ x = target σ (χ x)
  disjoint : ∀ x y, σ.Dom x → σ.Dom y → x i = !b → y i = !b →
    (∀ j ∈ σ.Re, j ≠ i → x j ≠ y j) → target σ x = true → target σ y = false

namespace RepeatedAnd
variable (h : RepeatedAnd σ τ n a q g p b)
include h

theorem extension : ∃ ρ s χ, ActiveChart σ ρ (a q) b s χ := by
  let η := cut11 σ (input11 (a q)) p (!b)
  have cut : IsolatedCut σ η (a q) (xor (σ.sign (a q)) (!b)) :=
    (isolated_of_free h.free h.prim.real).primary h.inst h.prim.real (by have := h.big;omega)
      h.prim.pivot h.prim.odd (!b)
  have face : Face σ η (input11 (a q)) (!b) := Face.cut h.inst h.free
    (coordinateEvaluation_boolLinear _) h.prim.pivot h.prim.odd cut.clean
  have eq (x) (hx : η.Dom x) : target η x = target σ x :=
    (face.sub.inst.pre.output hx).symm.trans ((face.sub.target x hx).trans
      (h.fit.inst.pre.output (face.sub.dom x hx)))
  let d := xor (σ.sign (a q)) b
  have bias_eq : bias η % 3 = signZ d % 3 := by
    have hc : bias η % 3 = (bias σ + wt37 σ.sign (a q) * signZ (!b)) % 3 :=
      primary_coefficient h.fit.inst h.prim.real h.prim.pivot h.prim.odd (!b)
    have he := h.sign.bias_eq
    cases b <;> cases hs : σ.sign (a q) <;> simp [wt37,hs,d,signZ] at hc he ⊢ <;> omega
  have active (x) (hx : η.Dom x) : x (a q) = !b := ((face.dom _).mp hx).2
  obtain ⟨ρ,hs⟩ := adjoin cut.clean (show a q ∉ η.Re from fun e => ((cut.real _).mp e).2 rfl)
    ⟨!b,active⟩ d 0
  have hh : phi11 ρ = phi11 σ := by rw [hs.price cut.clean,cut.price];omega
  let s : Sig := fun x => xor (x (a q)) (η.x0 (a q))
  obtain ⟨z,hz,zq,flip⟩ := h.sign.flip
  let χ := fun x => xorDir (projectAt η (a q) x) (toggleBit z (s x))
  have sub (x) (hx : ρ.Dom x) : η.Dom (χ x) :=
    dom_translate (hs.project _ hx) (toggle_shift (cut.cut.shift.mpr ⟨hz,zq⟩) _)
  have sample (x) (i) (hi : i ∈ σ.Re) (ne : i ≠ a q) : χ x i = xor (x i) (s x) := by
    simp [χ,xorDir,projectAt,ne,toggleBit,flip i hi ne]
  refine ⟨ρ,s,χ,hs.clean (by have := h.big;omega),hs.rank.trans cut.rank,hh,?_,?_,
    fun _ e => face.sub.dom _ (sub _ e),fun _ e => active _ (sub _ e),
    fun _ _ => sample _,?_,?_⟩
  · intro j hj
    rw [hs.names,List.mem_cons,cut.real]
    exact Classical.or_iff_not_imp_left.mpr fun ne => ⟨hj,ne⟩
  · exact Same.of_phase (b := η.x0 (a q)) (fun _ _ => Bool.xor_comm _ _)
  · intro x hx
    apply Eq.trans _ (eq _ (sub x hx))
    exact hs.select (inst11_of_inst37 cut.clean) bias_eq (fun _ hi =>
      sample x _ ((cut.real _).mp hi).1 ((cut.real _).mp hi).2)
  intro x y hx hy xq yq diff hit
  have tx := (face.dom x).mpr ⟨hx,xq⟩
  have ty := (face.dom y).mpr ⟨hy,yq⟩
  rw [← eq x tx] at hit
  rw [← eq y ty]
  exact disjoint_complements (inst11_of_inst37 cut.clean)
    (by rw [bias_eq];cases d <;> decide)
    (fun _ e => diff _ ((cut.real _).mp e).1 ((cut.real _).mp e).2) hit

end RepeatedAnd

/-! ## The exact section at an AND on two primary inputs -/

structure PairProjection (σ τ : State145) (n : Net) (a : Nat → Nat) (q i : Nat)
    (g : Box) (p : Nat) (b : Bool) (k : Net) (f : Wiring) : Prop
    extends ExactBlock σ τ n a q p b where
  other : i ∈ n.X
  ne : q ≠ i
  gate : g ∈ n.G
  conj : g.conj = true
  arg : g.reads q
  partner : g.reads i
  fixed : Fixed τ.Dom (n.port g.dst)
  free_after : TriangleFree τ
  eq : Equality τ k a
  form : (n.d q = 2 ∧ ∃ m, BlockTrace τ n m k a q g f) ∨
    (n.d q = 1 ∧ ∃ m l, Runs σ.Dom (target σ) m ∧ Joined n m g q i ∧ Projected τ m l k a g.dst f)

theorem Peak.projection (h : Peak σ n a) (fg : FirstAnd n g) (gq : g.reads q) (gi : g.reads i)
    (ne : q ≠ i) : ∃ τ p b k f, PairProjection σ τ n a q i g p b k f := by
  have hq := h.first_input h.unbalanced fg gq
  have hi := h.first_input h.unbalanced fg gi
  obtain ⟨de,τ,p,b,bl,fix,free⟩ := h.paired hq hi ne fg.gate fg.conj gq gi
  by_cases two : n.d q = 2
  · have rp : RepeatedAnd σ τ n a q g p b :=
      ⟨h.toMainCase,bl.prim,two,fg.gate,fg.conj,gq,bl.chart,fix⟩
    obtain ⟨_,_,_,pr⟩ := rp.project
    exact ⟨_,_,_,_,_,bl,hi,ne,fg.gate,fg.conj,gq,gi,fix,free,pr.eq,.inl ⟨two,_,pr⟩⟩
  have one : n.d q = 1 := by have := h.degrees hq;omega
  have pv : PrivateAnd σ τ n a q i g p b :=
    ⟨h.toMainCase,bl.prim,hi,ne.symm,one,de.symm.trans one,fg.gate,fg.conj,gq,gi,bl.chart,fix⟩
  obtain ⟨_,_,_,_,run,_,join,pr⟩ := pv.project
  exact ⟨_,_,_,_,_,bl,hi,ne,fg.gate,fg.conj,gq,gi,fix,free,pr.eq,.inr ⟨one,_,_,run,join,pr⟩⟩

namespace PairProjection
variable (h : PairProjection σ τ n a q i g p b k f)
include h

theorem sign_q : BlockingSign σ (a q) (xor (σ.sign (a q)) b) := h.sign h.free_after

theorem balanced : Balanced τ := h.aligned.balanced h.cut.clean h.free_after

theorem degree_eq : n.d q = n.d i :=
  (h.paired h.prim.input h.other h.ne h.gate h.conj h.arg h.partner).1

theorem repeated (two : n.d q = 2) : RepeatedAnd σ τ n a q g p b :=
  ⟨h.toMainCase,h.prim,two,h.gate,h.conj,h.arg,h.chart,h.fixed⟩

theorem single_use (one : n.d q = 1) : PrivateAnd σ τ n a q i g p b :=
  ⟨h.toMainCase,h.prim,h.other,h.ne.symm,one,h.degree_eq.symm.trans one,h.gate,h.conj,h.arg,
    h.partner,h.chart,h.fixed⟩

theorem old (he : e ∈ k.X) : e ∈ n.X ∧ e ≠ q := by
  rcases h.form with ⟨_,_,pr⟩|⟨_,_,_,_,join,pr⟩
  · exact ⟨(RepeatedAnd.old pr he).1,(RepeatedAnd.old pr he).2.symm⟩
  obtain ⟨he,ne⟩ := pr.primary he
  exact (join.old he ne.symm).imp_right And.left

theorem val : k.v = n.v := by
  rcases h.form with ⟨_,_,pr⟩|⟨_,_,_,_,join,pr⟩
  · exact pr.value
  exact pr.value.trans (pr.trace.val.trans join.val)

theorem single : (refs n.G n.o).count g.dst = 1 := by
  rcases h.form with ⟨two,_⟩|⟨one,m,_,_,join,pr⟩
  · exact (h.repeated two).single
  have d := (h.single_use one).private_output join pr
  have mem : g.dst ∈ m.X := by simp [join.inputs]
  rw [m.degree (List.mem_append_left _ mem),join.out,List.count_eq_zero.mpr join.external,
    Nat.zero_add] at d
  have ne := not_or.mp (h.fit.run.chain.no_self h.gate)
  rw [(refs_perm join.prog _).count_eq,refs]
  simp [Ne.symm ne.1,Ne.symm ne.2,d]

theorem varies (hc : C ∈ n.G) (cg : C.reads g.dst) : ¬Fixed τ.Dom (n.port C.dst) := by
  have ne : C ≠ g := fun e => h.fit.run.chain.no_self h.gate (e ▸ cg)
  intro fix
  rcases h.form with ⟨two,_,pr⟩|⟨_,m,_,run,join,pr⟩
  · have mg : f g.dst = none := by have := pr.block;simp [blocked] at this;exact this.1
    exact ne ((h.repeated two).internal pr _ hc (pr.trace.force _ hc (cg.marked mg) fix))
  have cm := (List.mem_cons.mp (join.prog.mem_iff.mp hc)).resolve_left ne
  have mem : g.dst ∈ m.X := by simp [join.inputs]
  have mg := (pr.trace.marks _ (List.mem_append_left _ mem)).mpr (by simp)
  have fz := pr.trace.force C cm (cg.marked mg) (by rw [join.val];exact fix)
  have ap : Apart [g.dst] m.G := fun _ hM ea eb =>
    h.opt.different (nonconstant h.inst (by have := h.big;omega)) _
      (join.prog.mem_iff.mpr (List.mem_cons_of_mem _ hM))
      ((List.mem_singleton.mp ea).trans (List.mem_singleton.mp eb).symm)
  exact run.chain.no_internal pr.trace.action ap (fun _ hu => (pr.trace.marks _ hu).mp)
    pr.zero _ (mem_ids.mpr ⟨_,cm,rfl⟩) fz

end PairProjection

/-! ## Lifting the complement from the four-unit primary section -/

structure PairLabels (σ τ : State145) (n : Net) (a : Nat → Nat) (q i : Nat)
    (g : Box) (p : Nat) (b : Bool) (k : Net) (f : Wiring) (y : Bits) : Prop
    extends PairProjection σ τ n a q i g p b k f where
  la : LA k
  other_point : τ.Dom y
  same : target σ τ.x0 = target σ y
  flip : ∀ i ∈ n.X, i ≠ q → faceLabel τ n y i = true

namespace PairProjection
variable (h : PairProjection σ τ n a q i g p b k f)
include h

theorem real_ne (he : e ∈ n.X) (ne : e ≠ q) : a e ≠ a q :=
  fun eq => ne (h.reads.injective h.opt (nonconstant h.inst (by have := h.big;omega))
    he h.prim.input eq)

theorem labels (la : LA k) : ∃ y, PairLabels σ τ n a q i g p b k f y := by
  obtain ⟨y,hy,eq,flip⟩ := complement (inst11_of_inst37 h.cut.clean) h.balanced (base τ)
  refine ⟨_,h,la,hy,(sub_target h.fit.inst h.face.sub).symm.agree (base τ) hy eq,?_⟩
  intro l hl ne
  have he := (h.reads _ hl).2.diff (h.face.sub.dom _ (base τ)) (h.face.sub.dom _ hy)
  apply he.trans
  have real := (h.cut.real _).mpr ⟨h.read_real (List.mem_map_of_mem hl),h.real_ne hl ne⟩
  simp [coord,flip _ real]

theorem retained (hc : C ∈ n.G) (ne : C ≠ g) (cq : ¬C.reads q) (cg : ¬C.reads g.dst) :
    ∃ B ∈ k.G, C.image f = some B ∧
      ∀ e, C.reads e → ∀ u, f e = some u → Same τ.Dom (n.port e) (n.port u) := by
  rcases h.form with ⟨_,_,pr⟩|⟨_,m,l,run,join,pr⟩
  · have nz (e) (ce : C.reads e) : f e ≠ none := by
      intro ef
      rcases List.mem_cons.mp (pr.marks _ (h.fit.run.chain.cover _ (ce.refs hc _)) ef) with he|he
      · exact cq (he ▸ ce)
      exact cg ((List.mem_singleton.mp he) ▸ ce)
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp (nz _ (.inl rfl))
    obtain ⟨w,hw⟩ := Option.ne_none_iff_exists'.mp (nz _ (.inr rfl))
    have im : C.image f = some {C with a := j,b := w} := by simp [Box.image,hj,hw]
    refine ⟨_,?_,im,?_⟩
    · rw [pr.gates,pr.trace.prog];exact List.mem_filterMap.mpr ⟨_,hc,im⟩
    intro e ce u eu
    have := pr.trace.faithful _ (h.fit.run.chain.cover _ (ce.refs hc _))
    rw [eu] at this
    exact this
  have sub : m.G ⊆ n.G := fun _ hM => join.prog.mem_iff.mpr (List.mem_cons_of_mem _ hM)
  have cm := (List.mem_cons.mp (join.prog.mem_iff.mp hc)).resolve_left ne
  obtain ⟨u,w,hu,hw,mem⟩ := pr.trace.image run.chain
    (fun _ hM => h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ (sub hM)) pr.zero cm cg
  refine ⟨_,pr.gates.symm ▸ mem,by simp [Box.image,hu,hw],?_⟩
  intro e ce j ej
  have := pr.trace.faithful _ (run.chain.cover _ (ce.refs cm _))
  rw [ej,join.val] at this
  exact this

end PairProjection

namespace PairLabels
variable (h : PairLabels σ τ n a q i g p b k f y)
include h

theorem start : σ.Dom τ.x0 := h.face.sub.dom _ (base τ)
theorem finish : σ.Dom y := h.face.sub.dom _ h.other_point

theorem output : faceLabel τ n y n.o = false :=
  (h.fit.run.result.diff h.start h.finish).symm.trans (by rw [h.same,Bool.xor_self])

theorem zeros (hr : r ∈ n.R) : parityOver r (faceLabel τ n y) = false :=
  h.fit.run.holds.diff h.start h.finish hr

theorem zero_q : faceLabel τ n y q = false := by
  have fix : Fixed τ.Dom (n.port q) := h.chart.symm ▸ h.prim.fixed b
  have eq : n.v τ.x0 q = n.v y q := fix.eq (base _) h.other_point
  simp [faceLabel,xorDir,eq]

theorem zero_gate : faceLabel τ n y g.dst = false := by
  have eq : n.v τ.x0 g.dst = n.v y g.dst := h.fixed.eq (base _) h.other_point
  simp [faceLabel,xorDir,eq]

theorem valid (hc : C ∈ n.G) (ne : C ≠ g) (cg : ¬C.reads g.dst) :
    C.valid (faceLabel τ n y) := by
  apply Box.valid_of_diff (h.fit.run.sound _ hc) h.start h.finish
  intro cc
  obtain ⟨w,lab,hw,_⟩ := h.la
  have diff := lab.diff h.eq.fit.run (base τ) h.other_point (fun l hl => by
    rw [h.val,hw l hl];exact h.flip _ (h.old hl).1 (h.old hl).2)
  have cq : ¬C.reads q := fun cq => ne
    (h.and_unique h.prim.input h.gate h.conj h.arg hc cc cq)
  obtain ⟨B,hb,im,he⟩ := h.retained hc ne cq cg
  have ok : B.valid w := lab.gates _ hb
  have same (e) (ce : C.reads e) : n.v τ.x0 e = n.v y e := by
    obtain ⟨l,el⟩ := Option.ne_none_iff_exists'.mp (Box.reads.stays im ce)
    have bl := Box.reads.push im ce el
    have eq := diff _ (h.eq.fit.run.chain.cover _ (bl.refs hb _))
    rw [h.val] at eq
    exact bxor_false145 ((he _ ce _ el).diff (base τ) h.other_point |>.trans
      (eq.trans (ok.input_zero ((Box.of_image im).2.2.2.symm.trans cc) bl)))
  exact ⟨same _ (.inl rfl),same _ (.inr rfl)⟩

end PairLabels

end KnuthNet
