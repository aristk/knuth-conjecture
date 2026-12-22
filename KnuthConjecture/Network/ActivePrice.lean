import KnuthConjecture.Network.XorIdentities
import KnuthConjecture.Network.PairProjection

set_option autoImplicit false

/-! # The reader that obstructs the lifted labelling -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ ρ : State145} {a : Nat → Nat} {n k : Net} {v : Values} {x y z : Bits} {q i j p : Nat}
    {b : Bool} {f : Wiring} {g A C : Box} {u : Nat} {H : Program} {o : Nat} {D : Domain} {s : Sig}
    {δ ε θ : Bool} {χ : Bits → Bits}

structure ActiveReader (σ τ : State145) (n : Net) (a : Nat → Nat) (q i : Nat)
    (g : Box) (p : Nat) (b : Bool) (k : Net) (f : Wiring) (y : Bits) (A : Box) (j : Nat) :
    Prop extends PairLabels σ τ n a q i g p b k f y where
  reader : A ∈ n.G
  ac : A.conj = true
  ag : A.reads g.dst
  aj : A.reads j
  diff : g.dst ≠ j
  odd : faceLabel τ n y j = true
  odd_gate : faceLabel τ n y A.dst = true

namespace PairProjection
variable (h : PairProjection σ τ n a q i g p b k f)
include h

theorem transmission : ∃ δ ε, ∀ x, σ.Dom x → n.v x g.dst =
    xor δ (xor b (x (a q)) && xor ε (n.v x i)) := by
  obtain ⟨α,ε,δ,ph⟩ := Box.and_phases (h.fit.run.sound _ h.gate) h.conj h.arg h.partner h.ne
  obtain ⟨u,hu⟩ := h.prim.same.phase
  have act (x) (hx : σ.Dom x) : xor α (n.v x q) = xor (xor α u) (x (a q)) := by
    rw [show n.v x q = xor u (x (a q)) from hu x hx,Bool.xor_assoc]
  have eq : xor α u = b := by
    apply bxor_false145
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨y,hy,_,flip⟩ := complement (inst11_of_inst37 h.cut.clean) h.balanced (base τ)
    have hl := h.face.sub.dom _ (base τ)
    have hr := h.face.sub.dom _ hy
    have e : n.v τ.x0 g.dst = n.v y g.dst := h.fixed.eq (base τ) hy
    have tx : τ.x0 (a q) = b := ((h.face.dom _).mp (base τ)).2
    have ty : y (a q) = b := ((h.face.dom _).mp hy).2
    rw [ph _ hl,ph _ hr,act _ hl,act _ hr,tx,ty,on,Bool.true_and,Bool.true_and] at e
    have ei := Bool.xor_right_inj.mp (Bool.xor_right_inj.mp e)
    have := (h.reads _ h.other).2.diff hl hr
    change xor (n.v τ.x0 i) (n.v y i) = _ at this
    have hi := (h.cut.real _).mpr ⟨h.read_real (List.mem_map_of_mem h.other),h.real_ne h.other h.ne.symm⟩
    simp [coord,flip _ hi,ei] at this
  exact ⟨δ,ε,fun x hx => by rw [ph x hx,act x hx,eq]⟩

end PairProjection

namespace PairLabels
variable (h : PairLabels σ τ n a q i g p b k f y)
include h

theorem transmits (hc : C ∈ n.G) (cg : C.reads g.dst) (cj : C.reads j) (ne : g.dst ≠ j) :
    Same τ.Dom (n.port C.dst) (n.port j) := by
  have op : Op τ.Dom C.conj (n.port g.dst) (n.port j) (n.port C.dst) := by
    have ok := (h.fit.run.sound _ hc).restrict h.face.sub.dom
    unfold Box.ok at ok
    rcases Box.inputs cg cj ne with ⟨eq,eq'⟩|⟨eq,eq'⟩ <;> rw [eq,eq'] at ok
    · exact ok
    exact ok.swap
  exact (op.fixed_left h.fixed).resolve_left (h.varies hc cg)

theorem split :
    (∀ C ∈ n.G, C ≠ g → C.valid (faceLabel τ n y)) ∨
    ∃ A j, ActiveReader σ τ n a q i g p b k f y A j := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no C hc ne
  by_cases cg : C.reads g.dst
  · obtain ⟨j,cj,nj⟩ := cg.other
      (h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ hc)
    have eq : faceLabel τ n y C.dst = faceLabel τ n y j :=
      (h.transmits hc cg cj nj.symm).diff (base τ) h.other_point
    apply Box.valid_of_diff (h.fit.run.sound _ hc) h.start h.finish
    intro cc
    have even : faceLabel τ n y j = false := Bool.eq_false_iff.mpr fun odd =>
      no ⟨_,_,h,hc,cc,cg,cj,nj.symm,odd,eq.trans odd⟩
    have both (e) (ce : C.reads e) : n.v τ.x0 e = n.v y e := by
      rcases cg.pair cj nj.symm ce with e'|e'
      · rw [e'];exact bxor_false145 h.zero_gate
      rw [e'];exact bxor_false145 even
    exact ⟨both _ (.inl rfl),both _ (.inr rfl)⟩
  exact h.valid hc ne cg

theorem inlet (hx : σ.Dom x) (hz : σ.Dom z) (eq : x (a q) = z (a q))
    (hf : ∀ l ∈ σ.Re, l ≠ a q → x l ≠ z l) :
    ∀ l ∈ n.U, xor (n.v x l) (n.v z l) = faceLabel τ n y l := by
  apply h.fit.run.lin.unique (x := xorDir (n.v x) (n.v z)) _
    (fun _ hr => (h.fit.run.holds.diff hx hz hr).trans (h.zeros hr).symm)
  intro l hl
  apply ((h.reads _ hl).2.diff hx hz).trans
  by_cases ne : l = q
  · subst l;simp [coord,eq,h.zero_q]
  have hn := hf _ (h.read_real (List.mem_map_of_mem hl)) (h.real_ne hl ne)
  simp [coord,Bool.eq_not_of_ne hn,h.flip l hl ne]

end PairLabels

/-! ## The complement calculation before and after the reader -/

namespace ActiveReader
variable (h : ActiveReader σ τ n a q i g p b k f y A j)
include h

theorem sole : Sole n.G n.o g.dst A := sole_of_count h.reader h.ag h.single

theorem neq : A ≠ g := fun eq => h.fit.run.chain.no_self h.gate (eq ▸ h.ag)

theorem normal :
    ∃ ε θ δ d, (∀ x, σ.Dom x → n.v x g.dst =
      xor d (xor b (x (a q)) && xor ε (n.v x i))) ∧
      ∀ x, σ.Dom x → n.v x A.dst =
      xor δ ((!(xor b (x (a q)) && xor ε (n.v x i))) && xor θ (n.v x j)) := by
  obtain ⟨d,ε,ph⟩ := h.transmission
  obtain ⟨u,θ,δ,pa⟩ := Box.and_phases (h.fit.run.sound _ h.reader) h.ac h.ag h.aj h.diff
  have ne : u ≠ d := by
    intro eq
    apply h.varies h.reader h.ag
    refine ⟨δ,fun x hx => ?_⟩
    have xi : x (a q) = b := ((h.face.dom _).mp hx).2
    change n.v x A.dst = _
    rw [pa _ (h.face.sub.dom _ hx),ph _ (h.face.sub.dom _ hx),xi,eq]
    simp
  refine ⟨ε,θ,δ,d,ph,fun x hx => ?_⟩
  rw [pa _ hx,ph _ hx,Bool.eq_not_of_ne ne]
  simp

theorem rest (hc : C ∈ n.G) (cg : C ≠ g) (ca : C ≠ A) :
    C.valid (faceLabel τ n y) :=
  h.valid hc cg (fun cg => ca (h.sole.only C hc cg))

theorem propagate (hx : σ.Dom x) (hz : σ.Dom z)
    (hi : ∀ l ∈ n.U, xor (n.v x l) (n.v z l) = faceLabel τ n y l) :
    xor (n.v x j) (n.v z j) = true ∧
    (xor (n.v x A.dst) (n.v z A.dst) = true → target σ x = target σ z) := by
  let w : Bits := fun l => if l = g.dst then xor (n.v x l) (n.v z l) else faceLabel τ n y l
  let H := n.G.erase g
  have ch : Chain (g.dst :: n.U) H n.o := h.fit.run.chain.cut_gate h.gate
  have snd : Sound σ.Dom n.v H := fun _ hc => h.fit.run.sound _ (List.mem_of_mem_erase hc)
  have old {C : Box} (hc : C ∈ H) : C ∈ n.G ∧ C ≠ g :=
    ⟨List.mem_of_mem_erase hc,by rintro rfl;exact h.fit.run.chain.gates_nd.not_mem_erase hc⟩
  have keep (C) (hc : C ∈ H) (ne : C ≠ A) : C.valid w := by
    have ⟨hm,cg⟩ := old hc
    have nd : C.dst ≠ g.dst := fun eq => cg (h.fit.run.chain.same_gate hm h.gate eq)
    have off := not_or.mp (show ¬C.reads g.dst from fun ce => ne (h.sole.only _ hm ce))
    simpa [Box.valid,w,nd,Ne.symm off.1,Ne.symm off.2] using h.rest hm cg ne
  have input (l) (hl : l ∈ g.dst :: n.U) : xor (n.v x l) (n.v z l) = w l := by
    by_cases ne : l = g.dst
    · simp [w,ne]
    rw [show w l = faceLabel τ n y l from ite_eq_right ne]
    exact hi _ ((List.mem_cons.mp hl).resolve_left ne)
  have ha : A ∈ H := (List.mem_erase_of_ne h.neq).mpr h.reader
  have nj : w j = true := (ite_eq_right (Ne.symm h.diff) : w j = faceLabel τ n y j).trans h.odd
  refine ⟨(ch.before_label snd hx hz input ha keep _ h.aj).trans nj,?_⟩
  intro step
  have na : A.dst ≠ g.dst := fun eq => h.neq (h.fit.run.chain.same_gate h.reader h.gate eq)
  have wa : w A.dst = true := (ite_eq_right na : w A.dst = faceLabel τ n y A.dst).trans h.odd_gate
  have wo : w n.o = false := (ite_eq_right h.sole.out.symm : w n.o = faceLabel τ n y n.o).trans h.output
  apply bxor_false145
  apply (h.fit.run.result.diff hx hz).trans
  apply Eq.trans _ wo
  apply (ch.cut_gate ha).diff (fun _ hc => snd _ (List.mem_of_mem_erase hc)) hx hz w
  · intro l hl
    rcases List.mem_cons.mp hl with rfl|e
    · exact step.trans wa.symm
    exact input _ e
  intro C hc
  exact keep _ (List.mem_of_mem_erase hc) (by rintro rfl;exact ch.gates_nd.not_mem_erase hc)

theorem matched {χ : Bits → Bits} (ch : ActiveChart σ ρ (a q) b s χ)
    (ph : ∀ x, σ.Dom x → n.v x A.dst =
      xor δ ((!(xor b (x (a q)) && xor ε (n.v x i))) && xor θ (n.v x j)))
    (hx : σ.Dom x) (hb : x (a q) = !b) (hit : target σ x = true) :
    xor ε (n.v x i) = xor θ (n.v x j) := by
  obtain ⟨v,hv,vq,flip⟩ := h.sign_q.flip
  let z := xorDir x v
  have hz : σ.Dom z := dom_translate hx hv
  have eq : z (a q) = x (a q) := by simp [z,xorDir,vq]
  have diff (l) (hl : l ∈ σ.Re) (ne : l ≠ a q) : x l ≠ z l := by simp [z,xorDir,flip l hl ne]
  have hu := h.inlet hx hz eq.symm diff
  have vi := (hu _ (List.mem_append_left _ h.other)).trans (h.flip _ h.other h.ne.symm)
  obtain ⟨vj,res⟩ := h.propagate hx hz hu
  apply Classical.byContradiction
  intro ne
  have step : xor (n.v x A.dst) (n.v z A.dst) = true := by
    rw [ph _ hx,ph _ hz,eq,hb]
    simp only [Bool.xor_not, Bool.xor_self,Bool.not_false,Bool.true_and]
    have swap (d e t i j u v : Bool) (x : xor i u = true) (y : xor j v = true)
        (different : xor e i ≠ xor t j) :
        xor (xor d (!(xor e i) && xor t j)) (xor d (!(xor e u) && xor t v)) = true := by
      rw [xor_cancel_phase,Bool.eq_not_of_ne ((xor_diff _ _).mp x).symm,
        Bool.eq_not_of_ne ((xor_diff _ _).mp y).symm,Bool.xor_not,Bool.xor_not,
        Bool.eq_not_of_ne different]
      simp
    exact swap _ _ _ _ _ _ _ vi vj ne
  exact Bool.false_ne_true ((ch.disjoint _ _ hx hz hb (eq.trans hb) diff hit).symm.trans
    ((res step).symm.trans hit))

end ActiveReader

/-! ## The remaining use of the fixed input saves one gate -/

theorem Runs.used_fixed (run : Runs D s n) (ho : ¬Fixed D s)
    (hq : q ∈ n.X) (hd : q ∈ n.L) (fixed : Fixed D (n.port q))
    (wide : ∀ r ∈ n.R, 2 ≤ (omitNames [q] r).length) :
    ∃ k, Runs D s k ∧ k.X ⊆ omitNames [q] n.X ∧ k.v = n.v ∧ k.price + 2 ≤ n.price := by
  by_cases live : Live n.G n.o
  · obtain ⟨k,_,pr⟩ := run.trace_inputs live ho (M := [q]) (by simp [hq]) (by simp)
      (by simpa) wide
    have := pr.price
    have pos : 0 < n.d q := List.count_pos_iff.mpr hd
    simp at this
    exact ⟨_,pr.run,by rw [pr.inputs];exact List.Subset.refl _,pr.val,by omega⟩
  obtain ⟨G,sub,len,hc⟩ := run.chain.dead live
  let m := {n with G := G}
  have hm : Runs D s m := ⟨run.lin.program_ports _ _,run.holds,run.wide,hc,
    fun _ e => run.sound _ (sub.subset e),run.result⟩
  obtain ⟨k,hk,hx,hv,hp⟩ := hm.delete_fixed ho (X := [q]) (by simp [m,hq]) (by simp)
    (by simpa [m,Net.port] using fixed)
  refine ⟨_,hk,hx,hv,?_⟩
  simp only [Net.price,Net.gates,m,List.length_cons,List.length_nil] at hp ⊢
  omega

namespace PairLabels
variable (h : PairLabels σ τ n a q i g p b k f y)
include h

theorem remaining (two : n.d q = 2) :
    q ∈ n.R.flatten ∨ ∃ C ∈ n.G, C ≠ g ∧ C.reads q := by
  apply Classical.or_iff_not_imp_left.mpr
  intro off
  apply Classical.byContradiction
  intro no
  have one : Sole n.G n.o q g := by
    refine ⟨?_,fun C hc cq => Classical.byContradiction fun ne => no ⟨_,hc,ne,cq⟩⟩
    intro eq
    have fix : Fixed τ.Dom (n.port q) := h.chart.symm ▸ h.prim.fixed b
    exact nonconstant h.cut.clean (by have := h.big;have := h.cut.price;omega)
      (((sub_target h.fit.inst h.face.sub).trans
        (h.fit.run.result.restrict h.face.sub.dom)).fixed (eq ▸ fix))
  have := one.bound h.fit.run.chain h.gate
    (h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ h.gate)
  rw [n.degree (List.mem_append_left _ h.prim.input),List.count_eq_zero.mpr off] at two
  omega

theorem improve (two : n.d q = 2) (ch : ActiveChart σ ρ (a q) b s χ)
    (fresh : u ∉ n.U) (hc : Chain (u :: n.U) H o) (snd : Sound ρ.Dom v H)
    (out : Same ρ.Dom (target ρ) (wire v o)) (len : H.length ≤ n.G.length)
    (keep : ∀ C ∈ n.G, C ≠ g → C.reads q → C ∈ H)
    (input : Same ρ.Dom (wire v u) s)
    (val : ∀ l ∈ n.U, wire v l = wire (adjust n.v (faceLabel τ n y) χ s) l) : False := by
  let m := {n with X := u::n.X, G := H, o := o, v := v}
  have lin := h.fit.run.lin
  have rows : Holds ρ.Dom v n.R := by
    have old : Holds ρ.Dom (adjust n.v (faceLabel τ n y) χ s) n.R := by
      intro r hr
      obtain ⟨d,hd⟩ := h.fit.run.holds r hr
      refine ⟨d,fun x hx => ?_⟩
      have eq : parityOver r (n.v (χ x)) = d := hd _ (ch.point _ hx)
      unfold par adjust
      cases s x <;> simp [parityOver_xor,h.zeros hr,eq]
    exact old.congr (fun _ hl => by rw [val _ (lin.rows _ hl)];exact Same.refl _ _)
  have run : Runs ρ.Dom (target ρ) m := by
    refine ⟨⟨List.nodup_cons.mpr ⟨fresh,lin.names⟩,fun _ e => List.mem_cons_of_mem _ (lin.rows _ e),
      fun _ e => (mem_ports.mp e).2,lin.square⟩,rows,h.fit.run.wide,hc,snd,out⟩
  have hq : q ∈ m.X := List.mem_cons_of_mem _ h.prim.input
  have used : q ∈ m.L := by
    rcases h.remaining two with hr|⟨C,hm,ne,cq⟩
    · exact List.mem_append_left _ hr
    exact List.mem_append_right _ (mem_ports.mpr ⟨cq.refs (keep _ hm ne cq) o,List.mem_append_left _ hq⟩)
  have fix : Fixed ρ.Dom (m.port q) := by
    change Fixed ρ.Dom (wire v q)
    rw [val _ (List.mem_append_left _ h.prim.input)]
    have eq : wire (adjust n.v (faceLabel τ n y) χ s) q = n.port q ∘ χ := by
      funext x;simp [adjust,wire,h.zero_q,Net.port]
    rw [eq]
    exact (h.prim.same.sample ch.point).fixed ⟨!b,ch.active⟩
  have nc := nonconstant ch.inst (by rw [ch.price];have := h.big;omega)
  obtain ⟨l,hl,hx,hv,hp⟩ := run.used_fixed nc hq used fix
    (fun _ e => (single_width h.basic q _ e).1)
  have read : Sources ρ.Dom (Input ρ) l := by
    constructor
    intro e he
    obtain ⟨hm,ne⟩ := mem_omit.mp (hx he)
    rw [Net.port,hv]
    change ∃ t, Input ρ t ∧ Same ρ.Dom (wire v e) t
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨_,⟨_,ch.names _ h.prim.real,rfl⟩,input.trans ch.input⟩
    have neq : e ≠ q := by simpa using ne
    have real := h.read_real (List.mem_map_of_mem hm)
    refine ⟨_,⟨_,ch.names _ real,rfl⟩,?_⟩
    rw [val _ (List.mem_append_left _ hm)]
    obtain ⟨d,hd⟩ := (h.reads _ hm).2.phase
    apply Same.of_phase (b := d)
    intro x hxx
    have eq : n.v (χ x) e = xor d (χ x (a e)) := hd _ (ch.point _ hxx)
    simp [wire,adjust,h.flip _ hm neq,eq,ch.sample _ hxx _ real (h.real_ne hm neq),coord]
  have low : Below RankClaims ρ := fun _ h' hr => h.below _ h' (by rw [ch.rank] at hr;exact hr)
  have high := h.six
  have price := h.price
  have rank := ch.rank
  have ph := ch.price
  have le : m.price ≤ n.price + 1 := by simp only [Net.price,Net.gates,m,List.length_cons];omega
  obtain ⟨_,rd⟩ := read.reads
  rcases low.current_lower ch.inst _ (rd.fit (inst11_of_inst37 ch.inst) hl) with hi|⟨ex,_⟩
  · omega
  have := ex.rank
  omega

end PairLabels

end KnuthNet
