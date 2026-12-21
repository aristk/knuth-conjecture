import KnuthConjecture.Network.OppositeSign

set_option autoImplicit false

/-! # The two transmissions into a new triangle -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ τ : State145} {n m k : Net} {a : Nat → Nat} {q p i j u : Nat}
  {g t r : Box} {f : Wiring} {b : Bool}

def Meets (n : Net) (u i : Nat) : Prop := ∃ t ∈ n.G, t.reads u ∧ t.reads i

namespace RepeatedAnd

variable (h : RepeatedAnd σ τ n a q g p b)
include h

theorem signs (l) (hl : l ∈ τ.Re) : τ.sign l = σ.sign l := by
  rw [h.chart] at hl ⊢
  exact primary_sign h.inst h.free h.prim.real h.prim.odd b hl

theorem later : τ.Re.length + 4 ≤ 2 * τ.Fp.length := by
  have he := h.cut.rank
  have hc := h.cut.price
  rw [phi11,phi11,h.inst.noAux,h.cut.clean.noAux] at hc
  have := h.index
  omega

theorem no_direct (pr : BlockTrace τ n m k a q g f) (hm : Mounted τ k a u i j)
    (hr : r ∈ k.G) (hc : r.conj = true) (hi : r.reads i) (hj : r.reads j)
    (ht : t ∈ n.G) (img : t.image f = some r) : ¬t.reads i := by
  intro hit
  have hp := h.big
  have hv := h.cut.price
  have len : 4 < σ.Re.length := by
    have := h.six
    have := phi_le h.fit.inst
    rw [phi11,h.inst.noAux] at this
    omega
  obtain ⟨x,y,hx,hy,ek,neq,rest⟩ := h.cut.sensitive h.prim.real h.free hm.direct len h.signs
  have hno := h.unread pr hm
  obtain ⟨R,hh⟩ := hm.direct.rel.remainder
  have rd : DirectRead τ k a R u i j := ⟨pr.eq,by omega,h.later,hm.left,hm.right,hm.direct,hh⟩
  have unchanged (l) (hl : l ∈ n.X) (he : l ≠ j) : n.v x l = n.v y l := by
    apply (h.reads _ hl).2.agree hx hy
    exact rest _ (h.read_real (List.mem_map_of_mem hl))
      (fun e => hno (List.mem_map.mpr ⟨_,hl,e⟩)) (fun e => he
        (h.reads.injective h.opt (nonconstant h.inst (by omega)) hl (old pr hm.right).1 e))
  have ch := h.routed pr hm.swap hr hj hx hy unchanged neq
  obtain ⟨_,_,eq,conj⟩ := Box.of_image img
  rw [← eq] at ch
  obtain ⟨d,hblock⟩ := Box.blocked_value (h.fit.run.sound _ ht) (conj.trans hc) hit
  have ne : n.v x i ≠ d := by
    intro e
    exact ch (hblock.eq ⟨hx,e⟩ ⟨hy,(unchanged _ (old pr hm.left).1 rd.ne).symm.trans e⟩)
  apply rd.transmits hr hi
  rw [Net.port,pr.value,← eq]
  apply hblock.restrict
  rintro z ⟨hz,ez⟩
  refine ⟨h.face.sub.dom _ hz,?_⟩
  have e : x (a i) ≠ z (a i) := by
    intro eh
    have hh := (signBit_eq σ (a i)).mpr eh
    rw [ek] at hh
    have ez' : signBit σ z (a i) = triple τ u (a i) (a j) := by
      simpa only [signBit,xorDir,h.signs _ hm.direct.rel.pair.left] using ez
    rw [ez'] at hh
    simp at hh
  have e' : n.v x i ≠ n.v z i := fun e' =>
    e ((h.reads _ (old pr hm.left).1).2.symm.agree hx (h.face.sub.dom _ hz) e')
  exact (Bool.eq_not_of_ne e'.symm).trans (Bool.eq_not_of_ne ne.symm).symm

theorem relay (pr : BlockTrace τ n m k a q g f) (hm : Mounted τ k a u i j) :
    Contact n q i ∨ Meets n g.dst i := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨nc,ng⟩ := not_or.mp bad
  have hi : i ∈ m.X := pr.inputs ▸ hm.left
  have ht (l) (hl : l ∈ n.U) (he : f l = some i) : l = i := by
    rcases pr.trace.origin i hi l hl he with e | ⟨r,hr,h2,hri⟩
    · exact e
    obtain ⟨h3,hq⟩ := (single_width h.basic q _ hr).2 h2
    exact (nc (.inl ⟨_,hr,h3,hq,hri⟩)).elim
  have hc := h.opt.run.chain
  have keep := hc.preimage pr.trace.action ht (by
    intro t ht l hr hl hi _
    have := pr.marks _ (hc.cover _ (hr.refs ht n.o)) hl
    simp at this
    rcases this with rfl | rfl
    · exact nc (.inr ⟨_,ht,hr,hi⟩)
    exact ng ⟨_,ht,hr,hi⟩)
  obtain ⟨r,hr,hc',ri,rj⟩ := hm.shared
  have hr' : r ∈ rewrite f n.G := by rw [← pr.trace.prog,← pr.gates]; exact hr
  obtain ⟨t,ht,eq⟩ := List.mem_filterMap.mp hr'
  apply h.no_direct pr hm hr hc' ri rj ht eq
  obtain ⟨ea,eb,_⟩ := Box.of_image eq
  obtain ⟨h1,h2⟩ := box_refs ht n.o
  rcases ri with ri | ri
  · exact .inl (keep _ (hc.cover _ h1) (ri.symm ▸ ea)).symm
  exact .inr (keep _ (hc.cover _ h2) (ri.symm ▸ eb)).symm

theorem no_gate (hd : Direct τ u (a i) j) (hi : i ∈ n.X)
    (packed : Packed n) : ¬Meets n q i := by
  rintro ⟨r,hr,hq,hri⟩
  have ne : q ≠ i := fun e => h.face.outside hd.rel.pair.left (congrArg a e.symm)
  have hc : r.conj = true := by
    have hl := List.mem_append_left n.Y h.prim.input
    have hh := List.mem_append_left n.Y hi
    apply packed r hr <;> rcases Box.inputs hq hri ne with ⟨e,d⟩ | ⟨e,d⟩ <;> simp only [e,d] <;> assumption
  obtain ⟨_,_,_,h'⟩ := h.repeated h.prim.input h.twice hr hc hq
  have := h.once hd hi (.inr ⟨_,hr,hq,hri⟩) ⟨_,hr,hc,hri⟩
  have := h'.partner hi ne.symm hri
  omega

theorem route (pr : BlockTrace τ n m k a q g f) (hm : Mounted τ k a u i j)
    (hp : Packed n) : PairRow n q i ∨ Meets n g.dst i := by
  rcases h.relay pr hm with (row | gate) | meet
  · exact .inl row
  · exact (h.no_gate hm.direct (old pr hm.left).1 hp gate).elim
  exact .inr meet

theorem distinct_rows (row : PairRow n q i) (hi : i ∈ n.X) (hj : j ∈ n.X)
    (qi : q ≠ i) (qj : q ≠ j) (ij : i ≠ j) : ¬PairRow n q j := by
  rintro ⟨s,hs,ls,qs,js⟩
  obtain ⟨r,hr,lr,qr,ir⟩ := row
  have ne : s ≠ r := by
    rintro rfl
    obtain ⟨v,hv,vr,_⟩ := (h.opt.run.lin.square.perm (List.perm_cons_erase hs)).pick
    have nd : [q,i,j].Nodup := by simp [qi,qj,ij]
    have perm := perm_of_nodup_subset145 [q,i,j] s nd (by simp [qr,ir,js]) (by rw [ls]; simp)
    have mem : v ∈ n.X := by
      have := perm.mem_iff.mpr vr
      simp at this
      rcases this with rfl | rfl | rfl
      · exact h.prim.input
      · exact hi
      exact hj
    exact h.opt.run.lin.out hv mem
  have hp := (List.perm_cons_erase hr).trans
    ((List.perm_cons_erase ((List.mem_erase_of_ne ne).mpr hs)).cons r)
  have := List.count_pos_iff.mpr (h.arg.refs h.gate n.o)
  have := List.count_pos_iff.mpr qs
  have := List.count_pos_iff.mpr qr
  have hh := h.twice
  rw [n.degree (List.mem_append_left _ h.prim.input),hp.flatten.count_eq] at hh
  simp only [List.flatten_cons,List.count_append] at hh
  omega

theorem distinct_gates (hi : i ∈ n.X) (hj : j ∈ n.X) (ij : i ≠ j)
    (ht : Meets n g.dst i) : ¬Meets n g.dst j := by
  obtain ⟨r,hr,he,hri⟩ := ht
  rintro ⟨l,hl,hf,hlj⟩
  obtain rfl := (sole_of_count hr he h.single).only l hl hf
  have ni : g.dst ≠ i := fun e => h.fit.run.chain.sep (List.mem_append_left _ hi)
    (mem_ids.mpr ⟨_,h.gate,e⟩)
  have nj : g.dst ≠ j := fun e => h.fit.run.chain.sep (List.mem_append_left _ hj)
    (mem_ids.mpr ⟨_,h.gate,e⟩)
  rcases Box.inputs he hri ni with ⟨ea,eb⟩ | ⟨ea,eb⟩ <;> simp [Box.reads,ea,eb,nj.symm,ij.symm] at hlj

theorem ordered (pr : BlockTrace τ n m k a q g f) (hm : Mounted τ k a u i j)
    (hp : Packed n) : ∃ l r, Mounted τ k a u l r ∧ PairRow n q l ∧ Meets n g.dst r := by
  obtain ⟨hi,qi⟩ := old pr hm.left
  obtain ⟨hj,qj⟩ := old pr hm.right
  have ij : i ≠ j := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)
  rcases h.route pr hm hp with hl | hl
  · exact ⟨_,_,hm,hl,(h.route pr hm.swap hp).resolve_left (h.distinct_rows hl hi hj qi qj ij)⟩
  exact ⟨_,_,hm.swap,(h.route pr hm.swap hp).resolve_right (h.distinct_gates hi hj ij hl),hl⟩

theorem pair_cut (hd : Direct τ u (a i) j) (hi : i ∈ n.X) :
    ∃ ρ, Sub σ ρ ∧ ρ.Fp.length < σ.Fp.length ∧ phi11 σ ≤ phi11 ρ + 6 ∧
      (∀ l ∈ [q,i], Fixed ρ.Dom (n.port l)) ∧ Fixed ρ.Dom (n.port g.dst) := by
  have ht := h.cut
  have hx := ht.clean.normal.realSub _ hd.rel.pair.left
  obtain ⟨r,hr,he⟩ := ht.clean.normal.nonzero _ hx
  obtain ⟨d,hc⟩ := hd.side ht.clean hr he
  let ρ := cut11 τ (input11 (a i)) r d
  have hs : Sub τ ρ := X11.netCutSub h.face.sub.inst (coordinateEvaluation_boolLinear _) hr he _
  have rank : ρ.Fp.length + 1 = τ.Fp.length := cut_dim11 _ hr d
  change phi11 τ - phi11 ρ ≤ 2 at hc
  have := ht.price
  have := ht.rank
  refine ⟨ρ,sub_trans h.face.sub hs,by omega,by omega,?_,h.fixed.restrict hs.dom⟩
  intro l hl
  simp at hl
  rcases hl with e | e <;> subst l
  · have eq : Fixed τ.Dom (n.port q) := by rw [h.chart]; exact h.prim.fixed b
    exact eq.restrict hs.dom
  exact ((h.reads _ hi).2.restrict (sub_trans h.face.sub hs).dom).fixed
    ⟨d,fun _ e => ((cut_dom11 h.face.sub.inst (coordinateEvaluation_boolLinear _) hr he d _).mp e).2⟩

theorem private_second (pr : BlockTrace τ n m k a q g f) (hm : Mounted τ k a u i j)
    (hp : Packed n) (hl : PairRow n q i) : n.d j = 1 := by
  obtain ⟨hi,qi⟩ := old pr hm.left
  obtain ⟨hj,qj⟩ := old pr hm.right
  have ij : i ≠ j := fun e => hm.direct.mobile.distinct.2.2 (congrArg a e)
  have nc : ¬Contact n q j :=
    not_or.mpr ⟨h.distinct_rows hl hi hj qi qj ij,h.no_gate hm.swap.direct hj hp⟩
  obtain ⟨ρ,hs,hr,hc,fix,fg⟩ := h.pair_cut hm.swap.direct hj
  have := h.big
  have := h.price
  have := h.twice
  have := (h.degrees hj).1
  have run := h.fit.sub hs
  obtain ⟨l,d,tr⟩ := run.run.trace_inputs h.basic.live (varies_large hs.inst (by omega))
    (by simp [h.prim.input,hj]) (by simp [qj]) fix (double_width h.basic qj nc)
  have := h.lowerIH.large (tr.fit run) (by omega) hr
  have price := tr.price
  simp at price
  by_cases e : n.d j = 1
  · exact e
  exact (tr.no_fix h.opt.run.chain (Contact.apart nc
    (h.opt.different (nonconstant h.inst (by omega)))) (by omega)
    (List.mem_append_left _ h.prim.input) h.gate h.arg (by simp) fg).elim

#print axioms ordered
#print axioms private_second

end RepeatedAnd

#print axioms RepeatedAnd.route

end KnuthNet
