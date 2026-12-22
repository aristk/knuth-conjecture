import KnuthConjecture.Network.CubeLabels

set_option autoImplicit false

/-! # The common gate of a triangle of potential fourteen or eighteen

Fix one of its two primary signs to the transmitting phase. The
remaining signs are independent and every inequality in the price
bound is tight. The smaller network has an LA labeling. Therefore
the other primary cannot enter any surviving AND. And some AND must
be lost, since otherwise the smaller symmetry would lift to a
period fixing the first sign.
-/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality KnuthMenu

variable {σ τ : State145} {a : Nat → Nat} {n m : Net} {u i j : Nat} {W : List Nat}
  {f : Wiring} {g : Box} {x y w : Bits}

/-- The sharp ordinary bound also applies before tidying the rows. -/
theorem Fit.cube_price (h : Fit σ n) (hi : Inst37 σ) (hd : σ.Re.length = σ.Fp.length)
    (lo : 3 ≤ σ.Fp.length) (up : σ.Fp.length ≤ 4) :
    phi11 σ ≤ (n.price : Int) + 6 ∧ ((n.price : Int) + 6 ≤ phi11 σ → Balanced σ) := by
  have hp : phi11 σ = 4 * (σ.Fp.length : Int) := by rw [phi11,hi.noAux,hd]; omega
  by_cases le : (n.price : Int) + 6 ≤ phi11 σ
  · obtain ⟨m, ho, hb, hv⟩ := h.best (nonconstant hi (by omega))
    obtain ⟨a, ha⟩ := ho.src.reads
    have := (ho.toOpt.fit h.inst).two_inputs hi (by omega)
    have := (ha.span ho.run hi (by omega) (.inl (by omega))).length
    have := ho.run.surplus hb
    have hk : KLower σ.Fp.length := by
      by_cases e : σ.Fp.length = 3
      · exact e.symm ▸ kLower_three
      exact (show 4 = σ.Fp.length by omega) ▸ kLower_four
    have hh := ho.toOpt.cube_bound hb hi (by omega) hd (by omega) hk
    change m.gates + m.X.length ≤ n.price at hv
    exact ⟨by omega,fun _ => hh.2 (by omega)⟩
  exact ⟨by omega,fun e => (le e).elim⟩

theorem InputTrace.unchanged (pr : InputTrace τ.Dom (target τ) n m [i] f)
    (hc : Chain n.U n.G n.o) (hd : ∀ g ∈ n.G, g.a ≠ g.b) (hz : bonus f n.G n.o = 0)
    (hx : τ.Dom x) (hy : τ.Dom y) (lab : Labels m w)
    (inp : ∀ t ∈ m.X, xor (m.v x t) (m.v y t) = w t)
    (hg : g ∈ n.G) (hand : g.conj = true) (hn : ¬g.reads i) :
    n.v x g.a = n.v y g.a ∧ n.v x g.b = n.v y g.b := by
  obtain ⟨s,t,ea,eb,hm⟩ := pr.image hc hd hz hg hn
  obtain ⟨ha,hb⟩ := (lab.gates _ hm).2 hand
  obtain ⟨ra,rb⟩ := box_refs hm m.o
  have eq (p q) (hp : p ∈ refs n.G n.o) (he : f p = some q)
      (hq : q ∈ refs m.G m.o) (hw : w q = false) : n.v x p = n.v y p := by
    have hh := bxor_false145 ((lab.diff pr.run hx hy inp _ (pr.run.chain.cover _ hq)).trans hw)
    rw [pr.val] at hh
    have hf := pr.faithful p (hc.cover _ hp)
    rw [he] at hf
    exact hf.agree hx hy hh
  exact ⟨eq _ _ (box_refs hg n.o).1 ea ra ha,eq _ _ (box_refs hg n.o).2 eb rb hb⟩

theorem triangle_port (hi : Inst37 σ) (lo : 4 ≤ σ.Fp.length) (up : σ.Fp.length ≤ 5)
    (len : σ.Re.length = σ.Fp.length + 1)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a)
    (fee : (n.price : Int) + 6 ≤ phi11 σ) (hi' : i ∈ n.X) (hj : j ∈ n.X)
    (hd : Direct σ u (a i) (a j)) (hu : u ∉ n.X.map a) :
    AndInput n i ∧ ∀ g ∈ n.G, g.conj = true → g.reads j → g.reads i := by
  have hp : 12 < phi11 σ := by rw [phi11,hi.noAux,len]; omega
  obtain ⟨W,hw⟩ := hd.rel.remainder
  obtain ⟨τ,hs⟩ := hd.slice hi hp hw (triple σ u (a i) (a j))
  obtain ⟨m,f,proj,read⟩ := trace_triangle hi hp ho hb ha hi' hd hu hw hs
  have rank := hs.rank
  have dim : τ.Re.length = τ.Fp.length := by
    have := hw.length_eq
    simp only [List.length_cons] at this
    rw [hs.real,List.length_cons]
    omega
  have fit := read.fit (inst11_of_inst37 hs.clean) proj.run
  have price := proj.price
  simp at price
  have := hs.price
  have : 0 < n.d i := List.count_pos_iff.mpr (hb.used _ hi')
  obtain ⟨low,sharp⟩ := fit.cube_price hs.clean dim (by omega) (by omega)
  have zero : bonus f n.G n.o = 0 := by omega
  have bal := sharp (by omega)
  have om := fit.opt_of_low (nonconstant hs.clean (by omega)) (fun t ht => by
    have := (ht.cube_price hs.clean dim (by omega) (by omega)).1
    omega)
  obtain ⟨w,lab,all,out⟩ := om.cube_labels hs.clean read dim bal (by omega) (by omega) (by omega)
  have diff := ho.different (nonconstant hi (by omega))
  constructor
  · apply Classical.byContradiction
    intro hn
    obtain ⟨z,hz,flip⟩ := balanced_flip fit.inst bal
    have hx := base τ
    have hy := dom_translate hx hz
    have hx' := hs.view.sub _ hx
    have hy' := hs.view.sub _ hy
    have ht : Shift σ z := by
      have he : xorDir τ.x0 (xorDir τ.x0 z) = z := by funext l; simp [xorDir]
      exact he ▸ difference_direction hx' hy'
    have ne : z ≠ fun _ => false := by
      have := flip (a j) (by rw [hs.real]; simp)
      intro e
      rw [e] at this
      contradiction
    have inp (t) (e : t ∈ m.X) : xor (m.v τ.x0 t) (m.v (xorDir τ.x0 z) t) = w t :=
      (read.delta hz hx t e).trans ((flip _ (real_of_mem hs.clean (read _ e).1)).trans (all _ e).symm)
    have lab' := ho.run.labels hx' hy' (fun g hg hc =>
      proj.unchanged ho.run.chain diff zero hx hy lab inp hg hc (fun e => hn ⟨_,hg,hc,e⟩))
    have no : xorDir (n.v τ.x0) (n.v (xorDir τ.x0 z)) n.o = false := by
      have eq := ho.run.result.diff hx' hy'
      rw [← hs.answer hi hd.rel hw hx,← hs.answer hi hd.rel hw hy] at eq
      exact eq.symm.trans ((lab.result proj.run hx hy inp).trans out)
    have period (v) (hv : σ.Dom v) : target σ v = target σ (xorDir v z) :=
      bxor_false145 ((lab'.result ho.run hv (dom_translate hv ht)
        (fun t e => (ha.delta ht hv t e).trans (ha.delta ht hx' t e).symm)).trans no)
    have ei := (period_all hi (by omega) ht ne period).2 _ (ha i hi').1
    have eq := (signBit_eq σ (a i)).mp
      (((hs.dom _).mp hx).2.trans ((hs.dom _).mp hy).2.symm)
    simp [xorDir,ei] at eq
  intro g hg hc hr
  apply Classical.byContradiction
  intro hn
  have ne : j ≠ i := fun e => hn (e ▸ hr)
  have mem : j ∈ m.X := by rw [proj.inputs,mem_omit];simp [ne,hj]
  obtain ⟨k,hk,hc',r,_⟩ := proj.keep_box ho.run.chain diff zero mem hg hr hn
  obtain ⟨l,r'⟩ := (lab.gates _ hk).2 (hc'.trans hc)
  have : w j = false := r.elim (fun e => e.symm ▸ l) (fun e => e.symm ▸ r')
  rw [all _ mem] at this
  contradiction

theorem triangle_pair (hi : Inst37 σ) (lo : 4 ≤ σ.Fp.length) (up : σ.Fp.length ≤ 5)
    (len : σ.Re.length = σ.Fp.length + 1)
    (ho : Opt σ.Dom (target σ) (Input σ) n) (hb : Basic n) (ha : Reads σ n a)
    (fee : (n.price : Int) + 6 ≤ phi11 σ) (hi' : i ∈ n.X) (hj : j ∈ n.X)
    (hd : Direct σ u (a i) (a j)) (hu : u ∉ n.X.map a) :
    ∃ g ∈ n.G, g.conj = true ∧ g.reads i ∧ g.reads j := by
  obtain ⟨g,hg,hc,hr⟩ := (triangle_port hi lo up len ho hb ha fee hi' hj hd hu).1
  have force := (triangle_port hi lo up len ho hb ha fee hj hi' hd.swap hu).2
  exact ⟨g,hg,hc,hr,force _ hg hc hr⟩

#print axioms triangle_pair

end KnuthNet
