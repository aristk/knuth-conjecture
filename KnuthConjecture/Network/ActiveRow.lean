import KnuthConjecture.Network.PrivateGate

set_option autoImplicit false

/-! # Rewriting an equation on the transmitting side -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n m : Net} {X : List Nat} {r : Row} {q i : Nat} {t : Sig}
    {b : Bool} {g : Box} {e : Nat} {s : Sig} {r₂ : Row} {l : Net} {α : Int}

def Net.recast (n : Net) (e : Nat) (r X : Row) : Net :=
  {n with R := (e::X) :: n.R.erase r, v := extend n.v e (par n.v X)}

theorem Net.recast_at (ne : i ≠ e) : (n.recast e r X).port i = n.port i := by
  funext x;simp [Net.port,recast,wire,extend,ne]

theorem Net.recast_self : (n.recast e r X).port e = par n.v X := by
  funext x;simp [Net.port,recast,wire,extend]

namespace PrivateGate
variable (h : PrivateGate σ n a q g e r)
include h

theorem runs (sub : X ⊆ n.U) (off : e ∉ X)
    (same : OnLevel σ.Dom (n.port q) (n.port e) (par n.v X)) :
    Runs σ.Dom (target σ) (n.recast e r X) := by
  have pre := h.fit.run
  have pe := h.exit
  have short := h.short sub off same
  have eu : e ∈ n.U := List.mem_append_right _ pe.aux
  have once := pe.port
  rw [Net.P,count_ports eu] at once
  have sole := sole_of_count h.gate.gate h.right once
  have never (C) (hh : C ∈ n.G) : C.dst ≠ e :=
    fun ex => pre.chain.sep eu (mem_ids.mpr ⟨_,hh,ex⟩)
  have sq := (pe.pivot pre).minor.prepend
    (fun hx => (pre.lin.square.cols.mem_erase_iff.mp hx).1 rfl) off pe.outside
  have rows : (n.recast e r X).R.flatten ⊆ n.U := by
    intro i hi
    rcases List.mem_append.mp (show i ∈ (e::X) ++ (n.R.erase r).flatten by
      simpa [Net.recast] using hi) with hi|hi
    · rcases List.mem_cons.mp hi with rfl|hi
      · exact eu
      exact sub hi
    obtain ⟨s,hs,hh⟩ := List.mem_flatten.mp hi
    exact pre.lin.rows _ (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hs,hh⟩)
  let v := (n.recast e r X).v
  have eq (i) (hi : i ≠ e) : wire v i = n.port i := Net.recast_at hi
  refine ⟨⟨pre.lin.names,fun _ e => rows e,pre.lin.ports,
      sq.permCols (List.perm_cons_erase pe.aux).symm⟩,?_,?_,pre.chain,?_,?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · refine ⟨false,fun x _ => ?_⟩
      change xor (v x e) (parityOver X (v x)) = false
      rw [show v x e = parityOver X (n.v x) from congrFun Net.recast_self x,
        par_congr (x := v x) (y := n.v x) (r := X) (fun i hi =>
          congrFun (eq i (fun t => off (t ▸ hi))) x),Bool.xor_self]
    have old : Holds σ.Dom n.v (n.R.erase r) := pre.holds.subset (fun _ t => List.mem_of_mem_erase t)
    exact old.congr (w := v) (fun l hl => Same.of_eq (fun _ _ =>
      congrFun (eq _ (fun t => pe.outside (t ▸ hl))) _)) s hs
  · intro s hs
    rcases List.mem_cons.mp hs with rfl|hs
    · rw [List.length_cons];omega
    exact pre.wide _ (List.mem_of_mem_erase hs)
  · intro C hh
    by_cases id : C = g
    · subst C
      change g.ok _ v
      rw [Box.ok,h.gate.conj,eq _ (never g hh)]
      have op : Op σ.Dom true (n.port q) (wire v e) (n.port g.dst) := by
        rw [show wire v e = par n.v X from Net.recast_self];exact h.op same
      rcases Box.inputs h.left h.right h.ne with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rw [ha,hb,eq _ h.ne]
      · exact op
      exact op.swap
    have no := not_or.mp (show ¬C.reads e from fun t => id (sole.only _ hh t))
    exact (pre.sound _ hh).change (fun x _ => congrFun (eq _ (Ne.symm no.1)) x)
      (fun x _ => congrFun (eq _ (Ne.symm no.2)) x) (fun x _ => congrFun (eq _ (never _ hh)) x)
  change Same _ _ ((n.recast e r X).port n.o)
  rw [Net.recast_at sole.out.symm]
  exact pre.result

theorem reprice (sub : X ⊆ n.U) (off : e ∉ X)
    (same : OnLevel σ.Dom (n.port q) (n.port e) (par n.v X)) (le : X.length + 1 ≤ r.length) :
    X.length + 1 = r.length ∧ ∃ m, Equality σ m a ∧ m.v = (n.recast e r X).v ∧
      RowGlue (n.recast e r X) m := by
  let k := n.recast e r X
  have run := h.runs sub off same
  have src : Sources σ.Dom (Input σ) k := by
    constructor
    intro i hi
    rw [show k.port i = n.port i from Net.recast_at (h.fit.run.lin.sep hi h.exit.aux)]
    exact h.opt.src.input _ hi
  have low := h.opt.low _ run src
  have pr := List.perm_cons_erase h.exit.row
  have ⟨len,fee⟩ : X.length + 1 = r.length ∧ k.price = n.price := by
    have := pr.flatten.length_eq
    have := pr.length_eq
    have := h.fit.run.price
    have := run.price
    simp only [k,Net.recast,List.length_cons,List.flatten_cons,List.length_append] at *
    omega
  have ho : Opt σ.Dom (target σ) (Input σ) k :=
    ⟨run,src,fun t ht hs => fee.symm ▸ h.opt.low _ ht hs⟩
  obtain ⟨m,hm,hb,pm,mv,_,gl⟩ :=
    ho.tidy_track (nonconstant h.inst (by have := h.big;omega)) run.holds
  refine ⟨len,m,⟨h.inst,h.large,by rw [pm,fee];exact h.price,hm,hb,?_,h.lowerIH,h.rankIH⟩,mv,gl⟩
  intro i hi
  have hx : i ∈ n.X := gl.inputs ▸ hi
  have val : m.port i = n.port i := by
    rw [show m.port i = k.port i by rw [Net.port,Net.port,mv]]
    exact Net.recast_at (h.fit.run.lin.sep hx h.exit.aux)
  rw [val]
  exact h.reads _ hx

theorem no_symmetry (eq : Equality σ m a) (hg : m.G = n.G)
    (agree : ∀ i ∈ n.U ++ ids n.G, i ≠ e → m.port i = n.port i)
    (same : OnLevel σ.Dom (n.port q) (n.port e) (m.port e)) : ¬Symmetry σ m a := by
  rintro ⟨z,hz,hn,w,hw,hi⟩
  have hx := base σ
  have hy := dom_translate hx hz
  have he := hw.diff eq.fit.run hx hy fun i hm => (eq.reads.delta hz hx i hm).trans (hi i hm).symm
  have steady (A) (ha : A ∈ n.G) (ca : A.conj = true) (i) (hi : A.reads i) :
      m.port i σ.x0 = m.port i (xorDir σ.x0 z) := by
    have hh : A ∈ m.G := hg.symm ▸ ha
    obtain ⟨ea,eb⟩ := (hw.gates _ hh).2 ca
    apply bxor_false145
    exact (he _ (eq.fit.run.chain.cover _ (hi.refs hh _))).trans
      (hi.elim (fun h => h.symm ▸ ea) (fun h => h.symm ▸ eb))
  have old (A) (ha : A ∈ n.G) (ca : A.conj = true) (i) (hi : A.reads i) :
      n.port i σ.x0 = n.port i (xorDir σ.x0 z) := by
    by_cases ne : i = e
    · subst i
      have hq := steady g h.gate.gate h.gate.conj _ h.left
      rw [agree _ (h.fit.run.chain.cover _ (h.left.refs h.gate.gate _)) h.ne] at hq
      have hh := steady g h.gate.gate h.gate.conj _ h.right
      apply bxor_false145
      rw [same hx hy hq,hh,Bool.xor_self]
    rw [← agree _ (h.fit.run.chain.cover _ (hi.refs ha _)) ne];exact steady _ ha ca i hi
  exact h.asymmetric ⟨z,hz,hn,_,h.fit.run.labels hx hy (fun A ha ca =>
    ⟨old A ha ca _ (.inl rfl),old A ha ca _ (.inr rfl)⟩),h.reads.delta hz hx⟩

theorem recast (sub : X ⊆ n.R.flatten) (off : e ∉ X)
    (same : OnLevel σ.Dom (n.port q) (n.port e) (par n.v X)) (le : X.length + 1 ≤ r.length) :
    X.length + 1 = r.length ∧ ∃ m, MainCase σ m a ∧ RowGlue (n.recast e r X) m := by
  obtain ⟨len,m,eq,mv,gl⟩ := h.reprice (sub.trans (fun _ => h.fit.run.lin.rows _)) off same le
  have inp : m.X = n.X := gl.inputs
  have hg : m.G = n.G := gl.gates
  have agree (i) (hi : i ≠ e) : m.port i = n.port i := by
    rw [show m.port i = (n.recast e r X).port i by rw [Net.port,Net.port,mv]]
    exact Net.recast_at hi
  refine ⟨len,m,⟨eq,h.below,h.big,h.index,h.free,?_,?_⟩,gl⟩
  · apply h.no_symmetry eq hg (fun i _ => agree i)
    rw [show m.port e = (n.recast e r X).port e by rw [Net.port,Net.port,mv],Net.recast_self]
    exact same
  intro hb A ha ca i hi ai
  have ix : i ∈ n.X := inp ▸ hi
  have ag : A ∈ n.G := hg ▸ ha
  obtain ⟨di,alone⟩ := h.ports hb _ ag ca i ix ai
  refine ⟨?_,fun j hj aj => alone j (inp ▸ hj) aj⟩
  have none := (Net.private_reader ix di ag ai).1
  have em : i ∉ (n.recast e r X).R.flatten := by
    simp only [Net.recast,List.flatten_cons,List.mem_append,List.mem_cons]
    rintro ((ne|hi)|hi)
    · exact h.fit.run.lin.sep ix h.exit.aux ne
    · exact none (sub hi)
    obtain ⟨s,hs,sx⟩ := List.mem_flatten.mp hi
    exact none (List.mem_flatten.mpr ⟨_,List.mem_of_mem_erase hs,sx⟩)
  rw [gl.degree (List.mem_append_left _ hi),(n.recast e r X).degree
    (List.mem_append_left _ ix),List.count_eq_zero.mpr em]
  rw [n.degree (List.mem_append_left _ ix),List.count_eq_zero.mpr none] at di
  exact di

end PrivateGate

/-! ## Degree obstructions to an active-side rewrite -/

theorem RowGlue.private_image (gl : RowGlue n m)
    (nd : n.U.Nodup) (hn : Chain n.U n.G n.o) (hm : Chain m.U m.G m.o)
    (pe : PrivateEnd n e r) (hr : i ∈ r) (hi : i ∈ m.U) :
    ∃ s, PrivateEnd m e s ∧ i ∈ s := by
  obtain ⟨hem,hc⟩ := gl.port hn hm (e := e) (List.count_pos_iff.mp (by rw [pe.port];decide))
  have ee := (mem_ports.mp hem).2
  have ey : e ∈ m.Y := (List.mem_append.mp ee).resolve_left
    (fun hx => (List.nodup_append.mp nd).2.2 _ (gl.inputs ▸ hx) _ pe.aux rfl)
  obtain ⟨s,hs,hh⟩ := gl.image _ pe.row
  exact ⟨s,⟨ey,hs,hh e pe.mem ee,(gl.count _ ee).trans pe.single,hc.trans pe.port⟩,hh i hr hi⟩

namespace PrivateGate
variable (h : PrivateGate σ n a q g e r)
include h

theorem higher (gl : RowGlue (n.recast e r X) m) (hm : i ∈ m.U) (hi : i ∈ X)
    (nr : i ∉ r) : n.d i < m.d i := by
  have ne : e ≠ i := fun t => nr (t ▸ h.exit.mem)
  rw [gl.degree hm,Net.d,Net.d,Net.L,Net.L,List.count_append,List.count_append,
    (List.perm_cons_erase h.exit.row).flatten.count_eq,List.flatten_cons,List.count_append,
    List.count_eq_zero.mpr nr]
  have := List.count_pos_iff.mpr hi
  simp only [Net.recast,Net.P,Net.U,List.flatten_cons,List.count_append,List.count_cons,beq_iff_eq,
    ne,ite_false]
  omega

theorem third (sub : X ⊆ n.R.flatten) (off : e ∉ X)
    (same : OnLevel σ.Dom (n.port q) (n.port e) (par n.v X)) (le : X.length + 1 ≤ r.length)
    (hi : i ∈ X) (nr : i ∉ r) (hx : i ∈ n.X) (hd : n.d i = 2) : False := by
  obtain ⟨_,m,hm,gl⟩ := h.recast sub off same le
  have im : i ∈ m.X := gl.inputs.symm ▸ hx
  have := h.higher gl (List.mem_append_left _ im) hi nr
  have := hm.degrees im
  omega

theorem two_exits (pack : Packed n) (pq : PrivateEnd n q r₂) (sub : X ⊆ n.R.flatten)
    (off : e ∉ X) (qn : q ∉ X) (same : OnLevel σ.Dom (n.port q) (n.port e) (par n.v X))
    (le : X.length + 1 ≤ r.length) (hi : i ∈ X) (nr : i ∉ r)
    (hy : i ∈ n.Y) (ir : i ∈ r₂) (ne : q ≠ i) : False := by
  obtain ⟨_,m,hm,gl⟩ := h.recast sub off same le
  let k := n.recast e r X
  have run := h.runs (sub.trans (fun _ => h.fit.run.lin.rows _)) off same
  have pa : Packed m := fun C hc ha hb => pack _ (gl.gates ▸ hc) (gl.sub ha) (gl.sub hb)
  have old := pq.branch h.toMainCase hy ne ir
  have high : n.d i < (n.recast e r X).d i := h.higher (RowGlue.refl k) (List.mem_append_right _ hy) hi nr
  have im := gl.keep i hy (by omega)
  have iu := List.mem_append_right m.X im
  have pe : PrivateEnd k e (e::X) := by
    refine ⟨h.exit.aux,List.mem_cons_self,List.mem_cons_self,?_,h.exit.port⟩
    simp [k,Net.recast,List.count_eq_zero.mpr h.exit.outside,List.count_eq_zero.mpr off]
  have qr := h.private_partner h.exit h.gate.gate h.gate.conj h.left h.right h.ne
  have diff : r₂ ≠ r := fun f => qr (f ▸ pq.mem)
  have pq' : PrivateEnd k q r₂ := by
    refine ⟨pq.aux,List.mem_cons_of_mem _ ((List.mem_erase_of_ne diff).mpr pq.row),pq.mem,?_,pq.port⟩
    have old := pq.single
    rw [(List.perm_cons_erase h.exit.row).flatten.count_eq,List.flatten_cons,List.count_append,
      List.count_eq_zero.mpr qr] at old
    simp [k,Net.recast,h.ne.symm,List.count_eq_zero.mpr qn]
    omega
  obtain ⟨s,ps,hs⟩ := gl.private_image run.lin.names run.chain hm.fit.run.chain pq' ir iu
  obtain ⟨t,pt,ht⟩ := gl.private_image run.lin.names run.chain hm.fit.run.chain pe (List.mem_cons_of_mem _ hi) iu
  have := hm.double_exit pa im ps pt h.ne hs ht
  rw [gl.degree iu] at this
  omega

end PrivateGate

end KnuthNet
