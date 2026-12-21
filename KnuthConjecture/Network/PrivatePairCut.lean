import KnuthConjecture.Network.RepeatedCut

set_option autoImplicit false

/-! # Exact restriction at a pair of private primary inputs -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n m k l : Net} {a : Nat → Nat} {q r p i j u : Nat}
  {g t : Box} {f : Wiring} {b : Bool}

structure PrivateAnd (σ τ : State145) (n : Net) (a : Nat → Nat) (q r : Nat)
    (g : Box) (p : Nat) (b : Bool) : Prop extends MainCase σ n a where
  prim : Primary σ n q (a q) p
  other : r ∈ n.X
  ne : r ≠ q
  first : n.d q = 1
  second : n.d r = 1
  gate : g ∈ n.G
  conj : g.conj = true
  arg : g.reads q
  partner : g.reads r
  chart : τ = cut11 σ (input11 (a q)) p b
  fixed : Fixed τ.Dom (n.port g.dst)

namespace PrivateAnd

variable (h : PrivateAnd σ τ n a q r g p b)
include h

theorem cut : IsolatedCut σ τ (a q) (xor (σ.sign (a q)) b) := by
  rw [h.chart]
  exact (isolated_of_free h.free h.prim.real).primary h.inst h.prim.real
    (by have := h.big; omega) h.prim.pivot h.prim.odd b

theorem face : Face σ τ (input11 (a q)) b := by
  have := h.cut.clean
  rw [h.chart] at this ⊢
  exact Face.cut h.inst h.free (coordinateEvaluation_boolLinear _) h.prim.pivot h.prim.odd this

theorem project : ∃ m l k f, Runs σ.Dom (target σ) m ∧ Basic m ∧
    Joined n m g q r ∧ Projected τ m l k a g.dst f := by
  obtain ⟨m,run,basic,join⟩ := h.fit.run.join h.basic h.prim.input h.other h.ne.symm h.first h.second
    h.gate h.arg h.partner
  have mem : g.dst ∈ m.X := by simp [join.inputs]
  have pos : 0 < m.d g.dst := List.count_pos_iff.mpr (basic.used _ mem)
  have := h.big
  have := h.price
  have := join.price
  have := h.cut.price
  have := h.cut.rank
  have on := (run.restrict h.face.sub.dom).target (sub_target h.fit.inst h.face.sub)
  have other (i) (hi : i ∈ m.X) (ne : i ≠ g.dst) :
      a i ∈ τ.Re ∧ Same τ.Dom (m.port i) (coord (a i)) := by
    obtain ⟨hi,ne,_⟩ := join.old hi ne
    rw [Net.port,join.val]
    exact ⟨(h.cut.real _).mpr ⟨h.read_real (List.mem_map_of_mem hi),fun e => ne
      (h.reads.injective h.opt (nonconstant h.inst (by omega)) hi h.prim.input e)⟩,
      (h.reads _ hi).2.restrict h.face.sub.dom⟩
  obtain ⟨l,k,f,pr⟩ := h.lowerIH.project h.rankIH mem basic on h.cut.clean
    (by omega) (by omega) (by omega) (by rw [Net.port,join.val]; exact h.fixed) other
  exact ⟨_,_,_,_,run,basic,join,pr⟩

theorem exact : ExactBlock σ τ n a q p b := by
  obtain ⟨_,_,_,_,_,_,_,pr⟩ := h.project
  have hr := Nat.le_of_eq h.cut.rank
  exact ⟨h.toMainCase,h.prim,h.chart,fun hb =>
    h.ne ((h.ports hb _ h.gate h.conj _ h.prim.input h.arg).2 r h.other h.partner),
    h.below.balance _ h.cut.clean hr _ _ pr.eq,(h.below.ports _ h.cut.clean hr _ _ pr.eq).direct h.cut.clean⟩

theorem missing (join : Joined n m g q r) (pr : Projected τ m l k a g.dst f) :
    a r ∉ k.X.map a := by
  rintro mem
  obtain ⟨t,ht,et⟩ := List.mem_map.mp mem
  obtain ⟨ht,ne⟩ := pr.primary ht
  obtain ⟨ht,_,nt⟩ := join.old ht ne.symm
  exact nt (h.reads.injective h.opt (nonconstant h.inst (by have := h.big; omega)) ht h.other et)

theorem swap : ∃ η p' b', PrivateAnd σ η n a r q g p' b' := by
  obtain ⟨p',pr⟩ := h.reads.primary h.inst h.opt h.basic h.other
  obtain ⟨d,hf⟩ := pr.blocking_side h.gate h.conj h.partner
  exact ⟨_,_,_,h.toMainCase,pr,h.prim.input,h.ne.symm,h.second,h.first,h.gate,h.conj,
    h.partner,h.arg,rfl,hf⟩

theorem separate (hd : Direct τ u i j) : u ≠ a r := by
  rintro rfl
  obtain ⟨_,_,_,hh⟩ := h.swap
  have e := hd.turn
  have hn := h.exact.negative e h.other (.inr ⟨_,h.gate,h.arg,h.partner⟩)
  exact h.exact.no_flip e hn (h.exact.second e hh.exact)

theorem private_output (join : Joined n m g q r) (pr : Projected τ m l k a g.dst f) :
    m.d g.dst = 1 := by
  have ht := pr.trace.price
  simp at ht
  have := h.price
  have := h.cut.price
  have := join.price
  have := pr.eq.price
  have := (pr.opt.fit (inst11_of_inst37 h.cut.clean))
  have := h.lowerIH.large this (by have := h.big; omega) (Nat.le_of_eq h.cut.rank)
  have := h.big
  have low := h.basic.live _ h.gate
  rw [(refs_perm join.prog _).mem_iff,refs] at low
  have ne := h.fit.run.chain.no_self h.gate
  have pos := List.count_pos_iff.mpr ((List.mem_cons.mp ((List.mem_cons.mp low).resolve_left
    (not_or.mp ne).1)).resolve_left (not_or.mp ne).2)
  have mem : g.dst ∈ m.X := by simp [join.inputs]
  have deg := m.degree (List.mem_append_left _ mem)
  rw [join.out] at deg
  omega

theorem contact (run : Runs σ.Dom (target σ) m) (basic : Basic m)
    (join : Joined n m g q r) (pr : Projected τ m l k a g.dst f) (hm : Mounted τ k a u i j) :
    Contact m g.dst i := by
  apply Classical.byContradiction
  intro nc
  have hp := h.big
  have hv := h.cut.price
  have hk : τ.Re.length + 4 ≤ 2 * τ.Fp.length := by
    have := h.index
    have := h.cut.rank
    rw [phi11,phi11,h.inst.noAux,h.cut.clean.noAux] at hv
    omega
  have len : 4 < σ.Re.length := by
    have := h.six
    have := phi_le h.fit.inst
    rw [phi11,h.inst.noAux] at this
    omega
  have sign (l) (hl : l ∈ τ.Re) : τ.sign l = σ.sign l := by
    rw [h.chart] at hl ⊢
    exact primary_sign h.inst h.free h.prim.real h.prim.odd b hl
  obtain ⟨x,y,hx,hy,ek,neq,rest⟩ := h.cut.sensitive h.prim.real h.free hm.direct len sign
  obtain ⟨R,hh⟩ := hm.direct.rel.remainder
  have rd : DirectRead τ k a R u i j := ⟨pr.eq,by omega,hk,hm.left,hm.right,hm.direct,hh⟩
  have no := nonconstant h.inst (by omega)
  have hj := pr.primary hm.right
  have jx := join.old hj.1 hj.2.symm
  have ix := pr.primary hm.left
  have iX := join.old ix.1 ix.2.symm
  have hno : u ∉ n.X.map a := by
    intro mem
    obtain ⟨s,hs,es⟩ := List.mem_map.mp mem
    have ns : s ≠ q := fun e => h.face.outside (hm.direct.rel.real _ List.mem_cons_self)
      (es.symm.trans (congrArg a e))
    have nt : s ≠ r := fun e => h.separate hm.direct (es.symm.trans (congrArg a e))
    have nd : s ≠ g.dst := fun e => join.fresh (List.mem_append_left _ (e ▸ hs))
    exact hm.unread (List.mem_map.mpr ⟨s,by
      rw [pr.inputs,pr.trace.inputs]
      exact mem_omit.mpr ⟨join.kept hs ns nt,by simp [nd]⟩,es⟩)
  have same (l) (hl : l ∈ n.X) (he : l ≠ j) : n.v x l = n.v y l := by
    apply (h.reads _ hl).2.agree hx hy
    exact rest _ (h.read_real (List.mem_map_of_mem hl))
      (fun e => hno (List.mem_map.mpr ⟨_,hl,e⟩)) (fun e => he (h.reads.injective h.opt no hl jx.1 e))
  have out : m.v x g.dst = m.v y g.dst := by
    rw [join.val]
    obtain ⟨F,hF⟩ := Box.table (h.fit.run.sound _ h.gate)
    have a1 := same q h.prim.input jx.2.1.symm
    have b1 := same r h.other jx.2.2.symm
    apply hF.agree hx hy
    rcases join.pair with ⟨e,d⟩ | ⟨e,d⟩ <;> rw [← e,← d,a1,b1]
  obtain ⟨v,hv,hc,vi,vj⟩ := hm.shared
  have diff (t) (ht : t ∈ m.G) := h.opt.different no t (join.prog.mem_iff.mpr (List.mem_cons_of_mem _ ht))
  have hi' : i ∈ l.X := pr.inputs ▸ hm.left
  have hj' : j ∈ l.X := pr.inputs ▸ hm.right
  have di := (pr.degree i hm.left).symm.trans hm.first
  have dj := (pr.degree j hm.right).symm.trans hm.second
  have hv' : v ∈ l.G := pr.gates ▸ hv
  obtain ⟨t,ht,conj,ti,eq⟩ := pr.trace.original run.chain basic diff pr.zero hi' di hv' hc vi nc
  have ch := pr.trace.routed_change run diff pr.zero hj' dj hv' vj hx hy out (by
    intro l' hl hn
    rw [join.val]
    obtain ⟨hl,ne⟩ := mem_omit.mp (pr.trace.inputs ▸ hl)
    exact same _ (join.old hl (by simpa using ne)).1 hn) neq
  rw [← eq,join.val] at ch
  obtain ⟨d,hblock⟩ := Box.blocked_value (h.fit.run.sound _
    (join.prog.mem_iff.mpr (List.mem_cons_of_mem _ ht))) conj ti
  have ne : n.v x i ≠ d := by
    intro e
    exact ch (hblock.eq ⟨hx,e⟩ ⟨hy,(same _ iX.1 rd.ne).symm.trans e⟩)
  apply rd.transmits hv vi
  rw [Net.port,pr.value,pr.trace.val,join.val,← eq]
  apply hblock.restrict
  rintro z ⟨hz,ez⟩
  refine ⟨h.face.sub.dom _ hz,?_⟩
  have e : x (a i) ≠ z (a i) := by
    intro eh
    have hh := (signBit_eq σ (a i)).mpr eh
    rw [ek] at hh
    have ez' : signBit σ z (a i) = triple τ u (a i) (a j) := by
      simpa only [signBit,xorDir,sign _ hm.direct.rel.pair.left] using ez
    rw [ez'] at hh
    simp at hh
  have e' : n.v x i ≠ n.v z i := fun e' =>
    e ((h.reads _ iX.1).2.symm.agree hx (h.face.sub.dom _ hz) e')
  exact (Bool.eq_not_of_ne e'.symm).trans (Bool.eq_not_of_ne ne.symm).symm

theorem free_after : TriangleFree τ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨_,_,_,hr⟩ := exists_triple h.cut.clean hn
  obtain ⟨_,_,_,_,run,basic,join,pr⟩ := h.project
  have ports := h.below.ports _ h.cut.clean (Nat.le_of_eq h.cut.rank) _ _ pr.eq
  obtain ⟨_,i,j,hm,_⟩ := ports _ (hr.real _ List.mem_cons_self) hr.not_isolated
  obtain ⟨hi,ni⟩ := pr.primary hm.left
  obtain ⟨hj,nj⟩ := pr.primary hm.right
  have ij : i ≠ j := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)
  exact (h.contact run basic join pr hm).single run (by simp [join.inputs]) hi hj
    (by simp [ni,nj,ij]) (h.private_output join pr) (h.contact run basic join pr hm.swap)

#print axioms free_after

end PrivateAnd

#print axioms PrivateAnd.separate

end KnuthNet
