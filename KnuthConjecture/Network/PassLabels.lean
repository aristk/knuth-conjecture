import KnuthConjecture.Network.PrimaryEnd

set_option autoImplicit false

/-! # Lifting labels through a transmitting comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {a : Nat → Nat} {n m : Net} {I J : Rows} {r : Row} {q i p : Nat}
    {t : Sig} {b : Bool} {f : Wiring} {g A : Box} {u e : Nat} {s₁ : Row}

structure PassGate (σ τ : State145) (n : Net) (a : Nat → Nat) (q : Nat) (g : Box)
    (e : Nat) (r : Row) (t : Sig) (p : Nat) (b : Bool) (s₁ : Row) (m : Net) (f : Wiring) : Prop
    extends PrivateGate σ n a q g e r where
  pack : Packed n
  aux : AuxFace σ n a q t p
  cut : τ = cut11 σ t p b
  sum : Colliding σ n q
  balanced : Balanced σ
  balanced' : Balanced τ
  clean : Inst37 τ
  fee : phi11 τ = phi11 σ - 4
  turn : PivotRow n q s₁
  tr : InputTrace τ.Dom (target τ) (n.dropPivot q s₁) m [q] f
  zero : bonus f n.G n.o = 0
  opt' : Opt τ.Dom (target τ) (Input τ) m
  price' : phi11 τ = (m.price : Int) + 6
  active : Same τ.Dom (n.port g.dst) (n.port e)

theorem PrivateGate.transmit (h : PrivateGate σ n a q g e r)
    (pack : Packed n) (hs : SupportRows n q I J) (hr : s₁ ∈ I) (hw : 4 ≤ saving n q s₁)
    (sum : Colliding σ n q) : ∃ τ t p b m f, PassGate σ τ n a q g e r t p b s₁ m f := by
  have aq : AndInput n q := ⟨_,h.gate.gate,h.gate.conj,h.left⟩
  have hb := h.collision_balance hs hr hw aq sum
  obtain ⟨i,j,p,hf,pair⟩ := h.comparison_form hs.aux sum
  have hp := mem_ports.mpr ⟨h.left.refs h.gate.gate n.o,List.mem_append_right n.X hs.aux⟩
  obtain ⟨b,hb'⟩ := hf.light_comparison hs hr hw hp pair
  let τ := cut11 σ (xor11 i j) p b
  have hc : Inst37 τ := (hf.direct (b := b) hs hr (by omega) (by omega)).2
  have face := Face.cut h.inst h.free hf.linear hf.pivot hf.odd hc
  have hh : cost11 σ (xor11 i j) p b ≤ 6 := by omega
  have fee : phi11 τ = phi11 σ - 4 := by change phi11 σ - phi11 τ = 4 at hb';omega
  have bal : Balanced τ := by
    have diff := pair.pivot hf.pivot hf.odd
    by_cases hj : j ∈ τ.Re
    · have swap : xor11 j i = xor11 i j := by funext x;exact Bool.xor_comm _ _
      suffices cmp : KnuthChart.Comparison σ τ j i p b from cmp.balanced.mpr hb
      refine ⟨by rw [swap];exact face,pair.right,pair.left,hf.pivot,diff.symm,by rw [swap],fee,?_⟩
      intro hi
      exact pair.ne hf.pivot hf.odd ((same_of_col face.sub.inst (pair.equal hf.pivot hf.odd)).name
        face.sub.inst (hc.normal.realSub _ hi) (hc.normal.realSub _ hj))
    exact (show KnuthChart.Comparison σ τ i j p b from
      ⟨face,pair.left,pair.right,hf.pivot,diff,rfl,fee,hj⟩).balanced.mpr hb
  have pv := hs.pivot h.fit.run hr
  obtain ⟨m,f,tr,fit,hx,paid⟩ := hf.trace pv hh
  have := h.big
  have := h.price
  have : τ.Fp.length + 1 = σ.Fp.length := hf.rank b
  obtain ⟨eq,opt⟩ := h.on_shadow (τ := τ) face.sub hc (by omega) (by omega) (by intro;omega) fit.run
    tr.val (by rw [hx];exact fun _ e => (mem_omit.mp e).1) (by omega)
  refine ⟨_,_,_,_,_,_,h,pack,hf,rfl,sum,hb,bal,hc,fee,pv,tr,by omega,opt,eq,?_⟩
  have op := h.op (t := n.port e) (by intro x y _ _ _;rfl)
  apply ((op.restrict face.sub.dom).fixed_left (hf.fixed b)).resolve_left
  intro fix
  have := hf.block_price pv h.gate.gate h.left fix hh
  omega

namespace PassGate
variable (h : PassGate σ τ n a q g e r t p b s₁ m f)
include h

theorem left_and : AndInput n q := ⟨_,h.gate.gate,h.gate.conj,h.left⟩

theorem sole : Sole n.G n.o q g := by
  obtain ⟨_,pe⟩ := h.private_sum h.aux.aux h.left_and h.sum
  apply sole_of_count h.gate.gate h.left
  have eq := pe.port
  rw [Net.P,count_ports (show q ∈ n.U from List.mem_append_right _ h.aux.aux)] at eq
  exact eq

theorem sub : Sub σ τ := by rw [h.cut];exact h.aux.sub _

theorem rank : τ.Fp.length < σ.Fp.length := by
  rw [h.cut]
  have := h.aux.rank b
  omega

theorem inputs : m.X ⊆ n.X := by
  intro i hi
  rw [h.tr.inputs] at hi
  obtain ⟨he,off⟩ := mem_omit.mp hi
  exact (mem_omit.mp ((List.mem_cons.mp he).resolve_left (fun eq => off (by simp [eq])))).1

theorem arm (hy : u ∈ n.Y) (hu : AndInput n u) (hi : i ∈ n.X)
    (hs : Same τ.Dom (n.port u) (n.port i)) : False := by
  have he : u ∈ n.U := List.mem_append_right _ hy
  have val := h.aux.shift he hi (fun e => h.fit.run.lin.out hy (e.symm ▸ hi)) (b := b) (h.cut ▸ hs)
  have change (z) (hz : Shift σ z) (all : ∀ l ∈ σ.Re, z l = true)
      (st : Steady σ n z u) : False := by
    have hx := base σ
    have hy := dom_translate hx hz
    have eq := val.symm.agree hx hy (st _ hx)
    obtain ⟨i₁,h₁,i₂,h₂,eq'⟩ := h.sum
    have same : n.v σ.x0 q = n.v (xorDir σ.x0 z) q := eq'.agree hx hy (by
      simp [xor11,xorDir,all _ h₁,all _ h₂])
    rw [same,Bool.xor_right_inj] at eq
    have diff := (h.reads.delta hz hx _ hi).trans (all _ (h.read_real (List.mem_map_of_mem hi)))
    simp [eq] at diff
  have ne : u ≠ q := by
    rintro rfl
    obtain ⟨z,hz,all,st⟩ := h.even_of_sum h.balanced h.sum
    exact change z hz all st
  obtain ⟨A,ha,hc,au⟩ := hu
  by_cases hd : 3 ≤ n.d u
  · obtain ⟨z,hz,all,st⟩ := (h.branch h.pack hy hd ha hc au
      (fun no => (no h.balanced).elim)).even.2
    exact change z hz all st
  obtain ⟨s,us⟩ := h.private_end hy (mem_ports.mpr ⟨au.refs ha _,he⟩) (by omega)
  obtain ⟨_,qs⟩ := h.private_sum h.aux.aux h.left_and h.sum
  have off := us.separate h.fit.run h.aux.aux qs.single ne
  obtain ⟨_,k,hk,mv,mg,up⟩ := us.grow h.toMainCase h.aux.aux ne hi val
  obtain ⟨hy,deg⟩ := up (.inr off)
  rw [List.count_eq_zero.mpr off,qs.degree] at deg
  refine hk.no_branch_sum hy (by omega) ?_ ?_
  · unfold AndInput;rw [mg.gates];exact h.left_and
  unfold Colliding Net.port
  rw [mv]
  exact h.sum

end PassGate

/-! ## A private comparison preserves the primary ports of conjunctions -/

namespace PassGate
variable (h : PassGate σ τ n a q g e r t p b s₁ m f)
include h

local notation "N" => n.dropPivot q s₁

theorem chain : Chain (N).U n.G n.o := (h.turn.drop h.fit.run).chain

theorem different : ∀ A ∈ n.G, A.a ≠ A.b :=
  h.opt.different (nonconstant h.inst (by have := h.big;omega))

theorem image (ha : A ∈ n.G) (ne : A ≠ g) :
    ∃ i j, f A.a = some i ∧ f A.b = some j ∧ {A with a := i, b := j} ∈ m.G :=
  h.tr.image h.chain h.different h.zero ha (fun e => ne (h.sole.only A ha e))

theorem original (ha : A ∈ n.G) (hc : A.conj = true) (au : A.reads u)
    (hi : i ∈ m.X) (fi : f u = some i) : u = i := by
  have hh := h.chain.cover _ (au.refs ha _)
  have he := h.tr.faithful _ hh
  rw [fi] at he
  change Same τ.Dom (n.port u) (n.port i) at he
  rcases List.mem_append.mp hh with hu | hu
  · rcases List.mem_append.mp hu with hx | hy
    · have off : u ∉ [q] := fun eq => by
        have := (h.tr.marks _ (List.mem_append_left _ hx)).mpr eq
        rw [fi] at this;contradiction
      have ux : u ∈ m.X := h.tr.inputs.symm ▸ mem_omit.mpr ⟨hx,off⟩
      exact Option.some.inj ((h.tr.identity _ ux).symm.trans fi)
    exact (h.arm (List.mem_of_mem_erase hy) ⟨_,ha,hc,au⟩ (h.inputs hi) he).elim
  obtain ⟨B,hb,rfl⟩ := mem_ids.mp hu
  by_cases eq : B = g
  · subst B
    exact (h.arm h.exit.aux ⟨_,h.gate.gate,h.gate.conj,h.right⟩ (h.inputs hi)
      (h.active.symm.trans he)).elim
  obtain ⟨j,l,ea,eb,_⟩ := h.image hb eq
  have st := h.tr.action B hb
  simp only [Box.step,ea,eb,fi,Option.some.injEq] at st
  exact st.symm

theorem degree (ha : A ∈ n.G) (hc : A.conj = true) (ai : A.reads i)
    (hi : i ∈ m.X) : m.d i ≤ 1 := by
  have hx := h.inputs hi
  have one := (h.ports h.balanced A ha hc i hx ai).1
  have off := (Net.private_reader hx one ha ai).1
  have safe : ¬Contact N q i := by
    rintro (⟨s,hs,_,_,is⟩|⟨B,hb,bq,bi⟩)
    · exact off (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hs,is⟩)
    have eq := h.sole.only B hb bq
    subst B
    rcases h.left.pair h.right h.ne bi with rfl | rfl
    · exact h.fit.run.lin.out h.aux.aux hx
    exact h.fit.run.lin.out h.exit.aux hx
  have le := h.tr.degree_of_width h.chain
    (fun s hs => (single_width h.basic q _ (List.mem_of_mem_erase hs)).2)
    h.different h.zero hi safe
  have hu : i ∈ (N).U := List.mem_append_left _ (h.tr.marked_off hi).1
  have eq : (N).d i = (n.turn q s₁).d i := by
    rw [(N).degree hu,(n.turn q s₁).degree (List.mem_append_left _ (List.mem_cons_of_mem _ hx))]
    rfl
  have := h.turn.count (List.mem_append_left _ hx)
  omega

theorem ports' : AndPorts m := by
  intro B hb hc i hi bi
  obtain ⟨A,ha,im⟩ := List.mem_filterMap.mp (h.tr.prog ▸ hb : B ∈ rewrite f n.G)
  have ac := (Box.of_image im).2.2.2.trans hc
  obtain ⟨u,au,ui⟩ := Box.reads.preimage im bi
  have eq := h.original ha ac au hi ui
  subst u
  constructor
  · have := h.degree ha ac au hi
    have := List.count_pos_iff.mpr (bi.refs hb m.o)
    rw [m.degree (List.mem_append_left _ hi)] at *
    omega
  intro j hj bj
  obtain ⟨u,ar,uj⟩ := Box.reads.preimage im bj
  have eq := h.original ha ac ar hj uj
  subst u
  exact (h.ports h.balanced A ha ac i (h.inputs hi) au).2 _ (h.inputs hj) ar

/-! ## Lifting complementary labels through a transmitting comparison -/

theorem labelled : ∃ k, LA k ∧ Runs τ.Dom (target τ) k ∧ k.X ⊆ n.X ∧ k.G = m.G ∧ k.v = n.v := by
  have high : 16 ≤ phi11 τ := by have := h.big;have := h.fee;omega
  obtain ⟨k,opt,basic,pk,vk,_,gl⟩ :=
    h.opt'.tidy_track (nonconstant h.clean (by omega)) h.opt'.run.holds
  obtain ⟨d,hd⟩ := opt.src.reads
  have ih := h.below.earlier h.rank
  have eq : Equality τ k d :=
    ⟨h.clean,by omega,by have := h.price';omega,opt,basic,hd,ih.lower,ih.lower.fullRank⟩
  refine ⟨k,eq.labels_all ih (h.below.symmetry _ h.clean h.rank) h.balanced' ?_,
    opt.run,by rw [gl.inputs];exact h.inputs,gl.gates,vk.trans h.tr.val⟩
  intro A ha hc i hi ai
  rw [gl.gates] at ha
  have hp := h.ports' A ha hc i (gl.inputs ▸ hi) ai
  exact ⟨(gl.degree (List.mem_append_left _ hi)).trans hp.1,by rw [gl.inputs];exact hp.2⟩

theorem pair : ∃ y, τ.Dom y ∧ target σ τ.x0 = target σ y ∧
    ∀ i ∈ n.X, xor (n.v τ.x0 i) (n.v y i) = true := by
  have hx := h.sub.dom _ (base τ)
  obtain ⟨y,hy,eq,flip⟩ := complement h.fit.inst h.balanced hx
  refine ⟨y,?_,eq,fun i hi => ((h.reads _ hi).2.diff hx hy).trans ?_⟩
  · have hc : Face σ τ t b := by
      have ht := h.clean
      rw [h.cut] at ht ⊢
      exact Face.cut h.inst h.free h.aux.linear h.aux.pivot h.aux.odd ht
    obtain ⟨i,hi,j,hj,sum⟩ := h.sum
    refine (hc.dom _).mpr ⟨hy,?_⟩
    exact ((h.aux.value.symm.trans sum).agree hy hx (by
      simp [xor11,flip _ hi,flip _ hj])).trans ((hc.dom _).mp (base τ)).2
  simp [coord,flip _ (h.read_real (List.mem_map_of_mem hi))]

theorem impossible : False := by
  obtain ⟨k,⟨w,hw,input,_⟩,run,hx,hg,hv⟩ := h.labelled
  obtain ⟨y,hy,eq,flip⟩ := h.pair
  have hx' := h.sub.dom _ (base τ)
  have hy' := h.sub.dom _ hy
  let v := xorDir (n.v τ.x0) (n.v y)
  have diff := hw.diff run (base τ) hy (fun i hi => by rw [hv,input i hi];exact flip i (hx hi))
  have part : PartialLabels n v (· = g) := by
    refine ⟨flip,(h.fit.run.result.diff hx' hy').symm.trans (by rw [eq,Bool.xor_self]),
      fun _ e => h.fit.run.holds.diff hx' hy' e,?_⟩
    intro A ha ne
    apply Box.valid_of_diff (h.fit.run.sound _ ha) hx' hy'
    intro hc
    obtain ⟨j,l,ea,eb,hm⟩ := h.image ha ne
    have hk : {A with a := j, b := l} ∈ k.G := hg.symm ▸ hm
    obtain ⟨hj,hl⟩ := (hw.gates _ hk).2 hc
    obtain ⟨rj,rl⟩ := box_refs hk k.o
    have same (u i) (hu : u ∈ refs n.G n.o) (fi : f u = some i) (hi : i ∈ refs k.G k.o)
        (he : w i = false) : n.v τ.x0 u = n.v y u := by
      have heq := bxor_false145 ((diff _ (run.chain.cover _ hi)).trans he)
      rw [hv] at heq
      have hf := h.tr.faithful _ (h.chain.cover _ hu)
      rw [fi] at hf
      exact hf.agree (base τ) hy heq
    exact ⟨same _ _ (box_refs ha n.o).1 ea rj hj,same _ _ (box_refs ha n.o).2 eb rl hl⟩
  obtain ⟨A,_,rfl,bad⟩ := h.defect h.balanced part
  have fixed : Fixed τ.Dom (n.port q) := h.cut.symm ▸ h.aux.fixed b
  have even : v q = false := by
    have he : n.v τ.x0 q = n.v y q := fixed.eq (base τ) hy
    simp [v,xorDir,he]
  have pass : v A.dst = v e := h.active.diff (base τ) hy
  have odd : v e = true := by
    apply Classical.byContradiction
    intro no
    apply bad
    apply Box.valid_of_diff (h.fit.run.sound _ h.gate.gate) hx' hy'
    have ok (i) (hi : A.reads i) : n.v τ.x0 i = n.v y i := by
      rcases h.left.pair h.right h.ne hi with rfl | rfl
      · exact fixed.eq (base τ) hy
      exact bxor_false145 (Bool.eq_false_iff.mpr no)
    exact fun _ => ⟨ok _ (.inl rfl),ok _ (.inr rfl)⟩
  exact h.one_defect h.balanced part h.gate.gate h.gate.conj h.left h.right even odd (pass.trans odd)

end PassGate

theorem PrivateGate.no_sum (h : PrivateGate σ n a q g e r)
    (pack : Packed n) (hs : SupportRows n q I J) (hr : s₁ ∈ I) (hw : 4 ≤ saving n q s₁) :
    ¬Colliding σ n q := by
  intro sum
  obtain ⟨_,_,_,_,_,_,pass⟩ := h.transmit pack hs hr hw sum
  exact pass.impossible

#print axioms PrivateGate.no_sum

end KnuthNet
