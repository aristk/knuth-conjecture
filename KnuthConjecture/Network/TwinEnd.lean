import KnuthConjecture.Network.MixedReach

set_option autoImplicit false

/-! # The only possible outside use of the comparison -/

namespace KnuthNet

open KnuthMatrix KnuthChart KnuthEquality

variable {σ : State145} {a : Nat → Nat} {n m k : Net} {x z : Bits} {r : Row} {q i j p : Nat}
    {b : Bool} {f : Wiring} {g A B : Box} {u e : Nat} {D : Domain} {s : Sig} {l : Net} {s₁ : Row}
    {α : Int}

theorem Runs.free_conj (h : Runs D s n) (hl : Live n.G n.o) (norm : Normal n.Y n.R n.P)
    (ho : ¬Fixed D s) (hq : q ∈ n.X) (hd : n.d q = 2)
    (hf : FreeAt D s n.v (n.X.erase q) q) (hg : g ∈ n.G) (hc : g.conj = true)
    (gq : g.reads q) (ne : g.a ≠ g.b) : Drops D s n q 3 := by
  obtain ⟨b,hb⟩ := Box.blocked_value (h.sound _ hg) hc gq
  let E x := D x ∧ n.v x q = b
  have rep : Represents D E s n.v (n.X.erase q) := hf.select b
  have apart : Apart [q] n.G := by
    intro A ha x y
    have ax := List.mem_singleton.mp x
    have ay := List.mem_singleton.mp y
    have diff : A ≠ g := by rintro rfl;exact ne (ax.trans ay.symm)
    have hm := (List.mem_erase_of_ne diff.symm).mpr hg
    have := List.count_pos_iff.mpr (gq.refs hm n.o)
    rw [n.degree (List.mem_append_left _ hq),(refs_perm (List.perm_cons_erase ha) _).count_eq,
      refs,ax,ay,List.count_cons_self,List.count_cons_self] at hd
    omega
  have width (r) (hr : r ∈ n.R) : 2 ≤ (omitNames [q] r).length := by
    have hn := norm.distinct _ hr
    have le := length_omit [q] r (by simp)
    have := norm.wide _ hr
    have : r.count q ≤ 1 := by
      by_cases he : q ∈ r
      · simp [count_once hn he]
      rw [List.count_eq_zero.mpr he];omega
    simp at le
    omega
  obtain ⟨m,f,tr⟩ := (h.restrict (E := E) (fun _ hx => hx.1)).trace_inputs hl
    (rep.varies ho) (M := [q]) (by simp [hq]) (by simp) (by
      simp only [List.mem_singleton];rintro _ rfl;exact ⟨b,fun _ e => e.2⟩) width
  have bonus' : bonus f n.G n.o ≠ 0 := by
    intro zero
    have used := h.chain.no_internal tr.action apart (fun _ e => (tr.marks _ e).mp) zero
    have fq := (tr.marks _ (List.mem_append_left _ hq)).mpr (by simp)
    apply used _ (mem_ids.mpr ⟨_,hg,rfl⟩)
    exact tr.force g hg (by rcases gq with rfl|rfl;exact .inl fq;exact .inr fq) hb
  have hx : m.X = n.X.erase q := by
    rw [tr.inputs,h.lin.inputs.erase_eq_filter]
    apply List.filter_congr
    intro i _;by_cases e : i = q <;> simp [e]
  obtain ⟨t,run,hx',hv,hg'⟩ := rep.lift tr.run hx tr.val
  refine ⟨t,run,hx',hv,?_⟩
  have fee := tr.price
  simp [Net.price,hx,List.length_erase_of_mem hq] at fee
  have := List.length_pos_of_mem hq
  omega

theorem Runs.free_two (h : Runs D s n) (hl : Live n.G n.o) (norm : Normal n.Y n.R n.P)
    (ho : ¬Fixed D s) (hq : q ∈ n.X) (hd : n.d q = 2)
    (hf : FreeAt D s n.v (n.X.erase q) q) (hit : ReachesAnd D n.v n.X n.G q)
    (ne : ∀ g ∈ n.G, g.conj = true → g.a = q → g.b ≠ q) :
    Drops D s n q 3 := by
  by_cases ha : AndInput n q
  · obtain ⟨g,hg,hc,gq⟩ := ha
    apply h.free_conj hl norm ho hq hd hf hg hc gq
    intro eq
    rcases gq with hq|hq
    · exact ne _ hg hc hq.symm (eq.symm.trans hq.symm)
    exact ne _ hg hc (eq.trans hq.symm) hq.symm
  exact h.free_reach hl norm ho hq hd (fun g hg gq =>
    Bool.eq_false_iff.mpr fun e => ha ⟨g,hg,e,gq⟩) hf hit

/-! ## The only new input to a conjunction comes through the unique XOR reader -/

namespace MixedTrace
variable (h : MixedTrace σ n a q i j r p g e s₁ k D z m f l)
include h

theorem in_network (ha : A ∈ k.G) : A ∈ n.G :=
  List.mem_of_mem_erase (h.prog ▸ ha)

theorem relay (ha : A ∈ k.G) (hc : A.conj = true) (hu : A.reads u)
    (fu : f u = some i) : ∃ T ∈ k.G, T.dst = u ∧ T.reads g.dst ∧ T.reads i := by
  have he := h.mark.source h.leftM (h.run.chain.cover _ (hu.refs ha _)) fu
  rcases he with eq|⟨t,ht,perm⟩|he
  · exact (h.no_and ⟨A,h.in_network ha,hc,eq ▸ hu⟩).elim
  · exact (h.row_free ht (perm.mem_iff.mpr List.mem_cons_self)).elim
  exact he

theorem relay_pair (ha : A ∈ k.G) (hc : A.conj = true) (hu : A.reads u)
    (fu : f u = some i ∨ f u = some j) : ∃ T ∈ k.G, T.dst = u ∧ T.reads g.dst := by
  rcases fu with he|he
  · obtain ⟨_,hg,he,hr,_⟩ := h.relay ha hc hu he
    exact ⟨_,hg,he,hr⟩
  obtain ⟨_,hg,he,hr,_⟩ := h.swap.relay ha hc hu he
  exact ⟨_,hg,he,hr⟩

theorem no_double (hb : B ∈ l.G) (hc : B.conj = true)
    (ha : B.a = i ∨ B.a = j) (hh : B.b = i ∨ B.b = j) : False := by
  rw [h.program,h.mark.prog] at hb
  obtain ⟨A,hm,im⟩ := List.mem_filterMap.mp hb
  obtain ⟨fa,fb,_,ac⟩ := Box.of_image im
  obtain ⟨T,ht,ta,tg⟩ := h.relay_pair hm (ac.trans hc) (.inl rfl)
    (by rw [fa];simpa using ha)
  obtain ⟨C,hc',cb,cg⟩ := h.relay_pair hm (ac.trans hc) (.inr rfl)
    (by rw [fb];simpa using hh)
  obtain rfl := (Net.private_reader h.kg h.mark.once ht tg).2.only _ hc' cg
  exact h.opt.different (nonconstant h.inst (by have := h.big;omega)) _ (h.in_network hm)
    (ta.symm.trans cb)

theorem find_xor (ha : AndInput l i) :
    ∃ T ∈ k.G, T.conj = false ∧ T.reads g.dst ∧ T.reads i := by
  obtain ⟨B,hb,bc,bi⟩ := ha
  rw [h.program,h.mark.prog] at hb
  obtain ⟨A,hm,im⟩ := List.mem_filterMap.mp hb
  obtain ⟨u,hu,fu⟩ := Box.reads.preimage im bi
  obtain ⟨T,ht,_,tg,ti⟩ := h.relay hm ((Box.of_image im).2.2.2.trans bc) hu fu
  exact ⟨_,ht,Bool.eq_false_iff.mpr fun e => h.no_and ⟨T,h.in_network ht,e,ti⟩,tg,ti⟩

/-! ## The comparison can have only one outside use, through an XOR with the first AND -/

theorem reaches (hx : Opposite σ a i j x) :
    sees l.G l.v x (xorDir x z) ∧
    ∀ w ∈ l.X, w ≠ i → w ≠ j → l.v x w = l.v (xorDir x z) w := by
  refine ⟨h.half.detect h.runL h.old h.values hx,?_⟩
  rw [h.values]
  exact fun _ e wi wj => h.half.shift.other _ (h.old e) wi wj _ hx.1

theorem point : ∃ x, Opposite σ a i j x :=
  Classical.byContradiction fun e => h.opp_varies ⟨false,fun x hx => (e ⟨x,hx⟩).elim⟩

theorem single_leaf (hi : i ∈ l.X) : j ∉ l.X := by
  intro hj
  obtain ⟨di,dj⟩ := h.degree_pair hi hj
  have sep := h.half.separated h.runL h.old h.values hi hj h.ne di dj
  have same : Same (Opposite σ a i j) (l.port j) (l.port i) := by
    rw [Net.port,Net.port,h.values];exact h.clash_opp
  obtain ⟨t,run,id,_⟩ := h.runO.identify_full hi hj h.ne same h.opp_varies
  have ti : i ∈ t.X := id.inputs.symm ▸ (List.mem_erase_of_ne h.ne).mpr hi
  have tj : j ∉ t.X := by rw [id.inputs];exact h.runL.lin.inputs.not_mem_erase
  have sub : t.X ⊆ n.X := by rw [id.inputs];exact List.erase_sublist.subset.trans h.old
  have val := id.values.trans h.values
  have reach : ReachesAnd (Opposite σ a i j) t.v t.X t.G i := by
    obtain ⟨x,hx⟩ := h.point
    obtain ⟨seen,off⟩ := h.reaches hx
    refine ⟨_,_,hx,(h.half.shift.turns _ hx).1,?_,
      id.sees same hx (h.half.shift.turns _ hx).1 seen⟩
    rw [id.values,id.inputs]
    exact fun w hw wi => off _ (List.mem_of_mem_erase hw) wi
      (h.runL.lin.inputs.mem_erase_iff.mp hw).1
  have ne (A) (ha : A ∈ t.G) (hc : A.conj = true) (ai : A.a = i) (bi : A.b = i) : False := by
    rw [id.gates] at ha
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp ha
    change replaceName i j B.a = i at ai
    change replaceName i j B.b = i at bi
    apply h.no_double hb hc
    · unfold replaceName at ai;split at ai <;> simp_all only [true_or,or_true,eq_self]
    unfold replaceName at bi;split at bi <;> simp_all only [true_or,or_true,eq_self]
  have drop := run.free_two (id.live h.runL h.norm.live hj)
    (id.normal h.runL h.norm.normal hi hj sep) h.opp_varies ti
    (by rw [id.uses hi hj h.ne,di,dj]) (h.half.shift.free run.lin.inputs sub val tj) reach ne
  have := h.bound.drop sub val ti drop
  have := id.price
  have := h.feeL
  have := nodup_length_le145 _ _ h.runL.lin.inputs h.subset
  unfold Net.price at *
  omega

theorem exclusive (hi : i ∈ l.X) :
    k.d j = 0 ∧ ∃ T ∈ k.G, T.conj = false ∧ T.reads g.dst ∧ T.reads i := by
  have hj := h.single_leaf hi
  have fee : l.price + 5 ≤ n.price := by
    have := nodup_length_le145 _ _ (List.nodup_cons.mpr ⟨hj,h.runL.lin.inputs⟩)
      (List.cons_subset.mpr ⟨h.rightM,h.subset⟩)
    have := h.feeL
    simp only [Net.price,List.length_cons] at *
    omega
  have free := h.half.shift.free h.runL.lin.inputs h.old h.values hj
  have dl := h.runO.drop_repeated h.norm.live h.opp_varies hi
    (fun _ hr => (single_width h.norm _ _ hr).1) free
  have := h.bound.drop h.old h.values hi dl
  have pi : 0 < l.d i := List.count_pos_iff.mpr (h.norm.used _ hi)
  have no (hd : Drops (Opposite σ a i j) (target σ) l i 3) : False := by
    have := h.bound.drop h.old h.values hi hd
    omega
  by_cases di : l.d i = 2
  · obtain ⟨x,hx⟩ := h.point
    obtain ⟨seen,off⟩ := h.reaches hx
    exact (no (h.runO.free_two h.norm.live h.norm.normal h.opp_varies hi di free
      ⟨_,_,hx,(h.half.shift.turns _ hx).1,
        fun w hw wi => off _ hw wi (fun e => hj (e ▸ hw)),seen⟩
      (fun _ hg hc ga gb => h.no_double hg hc (.inl ga) (.inl gb)))).elim
  refine ⟨Nat.eq_zero_of_not_pos fun e => hj (h.keep _ h.rightM e),h.find_xor ?_⟩
  exact Classical.byContradiction fun hn => no (h.runO.free_linear h.norm h.opp_varies hi
    (by omega) (fun _ ha hr => Bool.eq_false_iff.mpr fun e => hn ⟨_,ha,e,hr⟩) free)

end MixedTrace

/-! ## The free common bit forces the exceptional opposite projection -/

namespace ClosePair
variable (h : ClosePair σ n a q i j r p g e s₁)
include h

theorem when_equal : Same (fun x => σ.Dom x ∧ signBit σ x (a i) = signBit σ x (a j))
    (n.port g.dst) (n.port e) := by
  obtain ⟨τ,b,_,cmp⟩ := h.comparison
  rcases cmp with cmp|cmp
  · apply (h.passage cmp).2.restrict
    rintro x ⟨hx,he⟩
    exact (cmp.dom x).mpr ⟨hx,Classical.byContradiction fun e => cmp.opp (Bool.eq_not_of_ne e) he⟩
  apply (h.reverse.passage cmp).2.restrict
  rintro x ⟨hx,he⟩
  exact (cmp.dom x).mpr ⟨hx,Classical.byContradiction fun e => cmp.opp (Bool.eq_not_of_ne e) he.symm⟩

end ClosePair

namespace MixedTrace
variable (h : MixedTrace σ n a q i j r p g e s₁ k D z m f l)
include h

theorem discard (hi : i ∈ l.X) : False := by
  obtain ⟨dj,T,ht,lin,tg,ti⟩ := h.exclusive hi
  have pi : 0 < k.d i := List.count_pos_iff.mpr (List.mem_append_right _
    (mem_ports.mpr ⟨ti.refs ht _,List.mem_append_left _ h.ki⟩))
  have di : n.d i = 2 := by have := h.left_degree;have := h.degrees h.left;omega
  have dj' : n.d j = 1 := by rw [← h.right_degree,dj]
  have hf := h.half.shift
  have steady := h.stationary h.bound hf
  obtain ⟨c,hc⟩ := h.when_equal.phase
  let pick : Bits → Bits := fun v =>
    if n.v v g.dst = xor c (n.v v e) then v else xorDir v z
  apply h.toRowPair.discard_switch di dj' h.first.gate h.other h.ie.symm h.je.symm
    (h.first.mem h.other) (h.head_price.symm.trans h.mark.once) (h.in_network ht) ti tg lin pick c
  · intro v hv
    unfold pick
    split
    · rename_i eq
      exact ⟨hv,rfl,fun _ _ _ _ => rfl,rfl,by rw [eq]⟩
    rename_i ne
    have opp : Opposite σ a i j v := ⟨hv,fun eq => ne (hc _ ⟨hv,eq⟩)⟩
    obtain ⟨ho,ans⟩ := hf.turns v opp
    have fixed : n.v (xorDir v z) g.dst = n.v v g.dst := h.shut.eq ho opp
    have same : n.v v q = n.v (xorDir v z) q := by
      apply h.value.agree hv ho.1
      simp [xor11,xorDir,hf.left,hf.right]
    refine ⟨ho.1,ans,fun t ht a b => hf.other _ ht a b _ hv,same,?_⟩
    rw [fixed,Bool.eq_not_of_ne ne,Bool.eq_not_of_ne (hf.moves _ hv).1.symm]
    simp
  intro v hv
  unfold pick
  split
  · rfl
  exact steady _ hv

end MixedTrace

theorem ClosePair.exceptional_price (h : ClosePair σ n a q i j r p g e s₁) :
    ¬ OppositePrice σ n a i j := by
  intro bound
  obtain ⟨k,tail⟩ := h.tail
  obtain ⟨D,z,m,f,l,mix⟩ := tail.mixed_trace bound
  exact (mix.half.present mix.runL mix.old mix.values).elim mix.discard mix.swap.discard

#print axioms ClosePair.exceptional_price

end KnuthNet
